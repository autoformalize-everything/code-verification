/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedUnlinkStep
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-! # `okay_to_free` Heuristic & Active-Ring Unlink Helpers (`NontrivialFreeNestedUnlinkRing`) -/

public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust ProofLib.V4 ProofLib.Arm64.V4

/-! ## 1. Link-Field Exposure & Singleton Ring Unlink (`blk 16..23`) -/

private def groupLinksRestSep (vg : VaGranularity) (gx : Pure.GroupDesc) : SepProp :=
  ptsToU64 (gx.metaAddr + 16#64) .full gx.groupAddr ∗
  ptsToU32 (gx.metaAddr + 24#64) .full gx.availMask ∗
  ptsToU32 (gx.metaAddr + 28#64) .full gx.freedMask ∗
  ptsToU64 (gx.metaAddr + 32#64) .full (Pure.packMetaFlags gx.lastIdx gx.freeable gx.sc gx.mapPages) ∗
  groupHdrOnlySep gx ∗ sepList (slotSep gx) gx.slots.zipIdx ∗ groupTailSepAt vg gx

private theorem groupSep_eq_links_nf {vg : VaGranularity} (gx : Pure.GroupDesc) :
    groupSepAt vg gx = (ptsToU64 gx.metaAddr .full gx.prevMeta ∗
      ptsToU64 (gx.metaAddr + 8#64) .full gx.nextMeta ∗ groupLinksRestSep vg gx) := by
  rw [groupSepAt_eq_parts gx]; unfold groupMetaOnlySep groupLinksRestSep; sep_perm

private theorem groupLinksRestSep_set_links {vg : VaGranularity} (gx : Pure.GroupDesc) (p n : BitVec 64) :
    groupLinksRestSep vg { gx with prevMeta := p, nextMeta := n } = groupLinksRestSep vg gx := rfl

attribute [irreducible] groupLinksRestSep

/-- V4 singleton ring zeroing (`blk 18 -> blk 26 -> blk 37 -> blk 27`). -/
theorem nf_v4_singleton_zero_blk18 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget : Nat} {F : SepProp}
    (hpl : MallocngPlacement pl) (henv : NfEnvOk pl envCtx)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hsc0_st : ∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsc48_stride_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31)
    (hmp_lim_raw : (st.groups[gPos]'hvac.1).mapPages * 4096 < 2 ^ 64)
    (hg_freeable : (st.groups[gPos]'hvac.1).freeable = true)
    (hn_self : (st.groups[gPos]'hvac.1).nextMeta = (st.groups[gPos]'hvac.1).metaAddr)
    (h_nested_blk49 : ∀ (stMid1 : Pure.MallocngState),
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      (groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups ∗ F) ⊢
        nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 49
          [.int .w64 (st.groups[gPos]'hvac.1).metaAddr]) :
    (allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups ∗ F) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 18
        [.int .w64 (st.groups[gPos]'hvac.1).metaAddr,
         .int .w64 (BitVec.ofNat 64 (st.groups[gPos]'hvac.1).sc),
         .int .w64 (st.groups[gPos]'hvac.1).metaAddr,
         .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)] := by
  let g := st.groups[gPos]'hvac.1
  change g.sc < 48 at hsc48
  obtain ⟨_, hc2, _⟩ := unlink_ring_cases (vg := vg) (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) hvac hsc48
  obtain ⟨_, ⟨hsc_lt, hr0, hget0, _⟩, _, hact_unl0, hnon_eq, hgrp_eq⟩ := hc2 hn_self
  let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos (some 0) st.usageByClass
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let ctxPage := pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64
  have hsym1 : envCtx.symAddr 1 = ctxAddr := by dsimp only [ctxAddr]; rw [← hmca]; exact henv.ctx_addr
  have hctx_eq : (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64) + (envCtx.symAddr 1 &&& 0xfff#64) = ctxAddr := by
    dsimp only [ctxAddr]; rw [hsym1, ← hmca]; exact bv64_hi52_add_lo12 _
  have hctx_st : allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full (activeHeadMetaAddr st g.sc) ∗
        mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
    rw [allocMetaStateSepAt_eq_active_split pl st hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48]
  have hctx_unl : allocMetaStateSepAt vg pl stUnl physBudget slotsBudget =
      (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full 0#64 ∗
        mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
    rw [allocMetaStateSepAt_eq_active_split pl stUnl hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48, hact_unl0, hnon_eq]
  rw [hctx_st, hgrp_eq, groupSep_eq_links_nf g]
  -- blk 18 (+0x120): ctx.active[sc] := 0 -> blk 26
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[0] rfl _ ?_
  nf_pure
  nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) _ _)
  refine ShallowHelpers.wpOps_store_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) (newV := 0#64)
    (by simp [envGet, hctx_eq, g]) rfl ?_
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (ErasedSteps.wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_)
  -- blk 26 (+0x1b8): [m] := 0, [m+8] := 0, x0 == x19 (true) -> blk 37
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[8] rfl _ ?_
  nf_pure
  nf_pull (ptsToU64 g.metaAddr _ _)
  refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr) (newV := 0#64) rfl rfl ?_
  nf_pure
  nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
  refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr + 8#64) (newV := 0#64) rfl rfl ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
    (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
    (by simp [envGet, Val.asBool]) (by simp [envGetList, envGet, g, ctxPage]) ?_)
  -- blk 37 (+0x264): load ctx.active[sc] (= 0) == 0 -> blk 27
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[1] rfl _ ?_
  nf_pure
  nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3)
    (by simp [envGet, hctx_eq, ctxPage]) ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
    (args' := [.int .w64 g.metaAddr, .int .w64 ctxPage])
    (by simp [envGet, Val.asBool]) rfl ?_)
  refine Entails.trans ?_
    (nf_v4_post_unlink_blk27 (vg := vg) (stAct := stUnl) (F := F) hpl henv hvac hall hsc48
      hsc0_st hlast0_st hsc48_stride_st hmp_lim_raw hg_freeable
      (optRIdx := some 0) ⟨hsc48, hsc_lt, hr0, hget0⟩ (Or.inl rfl) h_nested_blk49)
  rw [groupSep_eq_links_nf { g with prevMeta := 0#64, nextMeta := 0#64 },
      groupLinksRestSep_set_links g 0#64 0#64, hctx_unl]
  dsimp only [g]; sep_perm

/-- V4 singleton `okay_to_free` heuristic (`blk 16..23`): either unlinks (`blk 17 -> blk 18`)
    or retains `g` in `ctx.active[sc]` and jumps to `nf_v4_rec_llsc_blk75`. -/
theorem nf_v4_okay_to_free_blk16 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget fuel : Nat} {x3 x6 : BitVec 64}
    (hpl : MallocngPlacement pl) (henv : NfEnvOk pl envCtx)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hmp_pos : 0 < (st.groups[gPos]'hvac.1).mapPages)
    (hstride : Pure.sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (hsc0_st : ∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsc48_stride_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31)
    (hmp_lim_raw : (st.groups[gPos]'hvac.1).mapPages * 4096 < 2 ^ 64)
    (hg_freeable : (st.groups[gPos]'hvac.1).freeable = true)
    (hn_self : (st.groups[gPos]'hvac.1).nextMeta = (st.groups[gPos]'hvac.1).metaAddr)
    (h_nested_blk49 : ∀ (stMid1 : Pure.MallocngState),
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      (groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups ∗ exclFuel fuel) ⊢
        nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 49
          [.int .w64 (st.groups[gPos]'hvac.1).metaAddr]) :
    (exclFuel fuel ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 16
        [.int .w64 (BitVec.ofNat 64 (st.groups[gPos]'hvac.1).sc),
         .int .w64 ((1#32 <<< idx).zeroExtend 64),
         .int .w64 x3, .int .w64 x6,
         .int .w64 (BitVec.ofNat 64 (st.groups[gPos]'hvac.1).sc),
         .int .w64 (st.groups[gPos]'hvac.1).metaAddr] := by
  let g := st.groups[gPos]'hvac.1
  change g.sc < 48 at hsc48
  obtain ⟨_, hc2, _⟩ := unlink_ring_cases (vg := vg) (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) hvac hsc48
  obtain ⟨_, ⟨hsc_lt, _, _, hring_sing⟩, hact_st, _, _, _⟩ := hc2 hn_self
  have hin_ring : ∀ hsc : g.sc < st.activeRings.length, g.groupId ∈ st.activeRings[g.sc]'hsc := by
    intro hsc; rw [hring_sing]; exact List.mem_singleton_self _
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let ctxPage := pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64
  have hsym1 : envCtx.symAddr 1 = ctxAddr := by dsimp only [ctxAddr]; rw [← hmca]; exact henv.ctx_addr
  have hctx_eq : (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64) + (envCtx.symAddr 1 &&& 0xfff#64) = ctxAddr := by
    dsimp only [ctxAddr]; rw [hsym1, ← hmca]; exact bv64_hi52_add_lo12 _
  have hctx_st : allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full (activeHeadMetaAddr st g.sc) ∗
        mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
    rw [allocMetaStateSepAt_eq_active_split pl st hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48]
  -- Shared `blk 17 -> blk 18` path for `okay_to_free = true`:
  have h_blk17 :
      (exclFuel fuel ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
        nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st g physBudget slotsBudget) 17
          [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage] := by
    rw [hctx_st]
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[17] rfl _ ?_
    nf_pure
    nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) _ _)
    refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3)
      (by simp [envGet, hctx_eq, ctxPage]) ?_
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_br_eq
      (args' := [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
      (by simp [envGetList, envGet, hact_st, g]) ?_)
    refine Entails.trans ?_
      (nf_v4_singleton_zero_blk18 (vg := vg) (F := exclFuel fuel) hpl henv hvac hall hsc48
        hsc0_st hlast0_st hsc48_stride_st hmp_lim_raw hg_freeable hn_self h_nested_blk49)
    rw [hctx_st]; dsimp only [g]; sep_perm
  -- blk 16 (+0x104): check 7 ≤ sc < 39
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[16] rfl _ ?_
  nf_pure
  by_cases hmid : 7 ≤ g.sc ∧ g.sc < 39
  · have hsc_mid :
        (!((31#32).ule (BitVec.ofNat 32 g.sc - 7#32) && !((BitVec.ofNat 32 g.sc - 7#32 - 31#32) == 0#32))) = true ∧
        BitVec.signExtend 64 (BitVec.ofNat 32 g.sc - 7#32) + 0x370#64 = BitVec.ofNat 64 (0x370 + (g.sc - 7)) := by
      exact (show ∀ k : Fin 48, 7 ≤ k.val ∧ k.val < 39 →
        (!((31#32).ule (BitVec.ofNat 32 k.val - 7#32) && !((BitVec.ofNat 32 k.val - 7#32 - 31#32) == 0#32))) = true ∧
        BitVec.signExtend 64 (BitVec.ofNat 32 k.val - 7#32) + 0x370#64 = BitVec.ofNat 64 (0x370 + (k.val - 7)) by decide) ⟨g.sc, hsc48⟩ hmid
    have hb_idx : g.sc - 7 < 32 := by omega
    have hb_addr : (ctxAddr + BitVec.signExtend 64 (BitVec.ofNat 32 g.sc - 7#32)) + 0x370#64 =
        ctxAddr + BitVec.ofNat 64 (0x370 + (g.sc - 7)) := by
      rw [BitVec.add_assoc, hsc_mid.2]
    have hctx_bounces : allocMetaStateSepAt vg pl st physBudget slotsBudget =
        (ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + (g.sc - 7))) .full [st.bounces.getD (g.sc - 7) 0#8] ∗
          (mallocCtxBouncesRestSep ctxAddr st (g.sc - 7) ∗ mallocCtxHeadSep ctxAddr st ∗
           ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗ mallocCtxMidSep ctxAddr st ∗
           mallocCtxActiveSep ctxAddr st ∗ mallocCtxUsageSep ctxAddr st ∗ mallocCtxUnmapSep ctxAddr st ∗
           ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗ mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget)) := by
      rw [allocMetaStateSep_eq_slotFields]; dsimp only [ctxAddr]; rw [← hmca, mallocCtxBouncesSep_extract _ st hb_idx]; sep_perm
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
      (args' := [.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32)),
        .int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 x3, .int .w64 x6,
        .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
      (by simp [envGet, Val.asBool, hsc_mid.1, g])
      (by simp [envGetList, envGet, hsym1, ctxAddr, ctxPage, hmca, g]) ?_)
    -- blk 19 (+0x130): load bounces[sc - 7], compare ≤ 99
    let b := st.bounces.getD (g.sc - 7) 0#8
    rw [hctx_bounces]
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[1] rfl _ ?_
    nf_pure
    nf_pull (ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + (g.sc - 7))) _ _)
    refine ShallowHelpers.wpOps_load_u8_erased (addr := ctxAddr + BitVec.ofNat 64 (0x370 + (g.sc - 7)))
      (by simp [envGet, hctx_eq, ctxPage, Val.as64, show BitVec.setWidth 32 (BitVec.ofNat 64 g.sc) = BitVec.ofNat 32 g.sc by bv_omega, hb_addr]) ?_
    nf_pure
    have hb_eq : (match st.bounces[g.sc - 7]? with | some x => x | none => 0#8) = b := by
      dsimp only [b]; rw [List.getD_eq_getElem?_getD]; cases st.bounces[g.sc - 7]? <;> rfl
    by_cases hble : (!((99#32).ule (BitVec.setWidth 32 b) && !(BitVec.setWidth 32 b - 99#32 == 0#32))) = true
    · refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
            change (!((99#32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) &&
              !(BitVec.truncate 32 (BitVec.zeroExtend 64 b) - 99#32 == 0#32))) = true
            rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.setWidth 32 b by bv_omega]; exact hble) rfl ?_)
      refine Entails.trans ?_ h_blk17
      rw [hctx_bounces]; dsimp only [List.getD, Option.getD]; sep_perm
    · have hble_f : (!((99#32).ule (BitVec.setWidth 32 b) && !(BitVec.setWidth 32 b - 99#32 == 0#32))) = false :=
        Bool.eq_false_iff.mpr hble
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
        (args' := [.int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 x3, .int .w64 ctxAddr,
          .int .w64 x6, .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
            change (!((99#32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) &&
              !(BitVec.truncate 32 (BitVec.zeroExtend 64 b) - 99#32 == 0#32))) = false
            rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.setWidth 32 b by bv_omega]; exact hble_f)
        (by simp [envGetList, envGet, hctx_eq, ctxPage]) ?_)
      -- Re-expose usageByClass[g.sc] for blk 20
      have hu_addr : ctxAddr + (BitVec.ofNat 64 g.sc + 0x3a#64) <<< 3 = ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * g.sc) := by
        rw [(show ∀ k : Fin 48, (BitVec.ofNat 64 k.val + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * k.val) by decide) ⟨g.sc, hsc48⟩]
      have hctx_u : allocMetaStateSepAt vg pl st physBudget slotsBudget =
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 0x3a#64) <<< 3) .full (st.usageByClass.getD g.sc 0#64) ∗
            usageFrameSepAt vg pl st g.sc physBudget slotsBudget) := by
        rw [hu_addr]; dsimp only [ctxAddr]; rw [← hmca]
        exact allocMetaStateSep_eq_usage pl st hsc48 physBudget slotsBudget
      refine Entails.trans (Q := allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ exclFuel fuel ∗ sepList (groupSepAt vg) st.groups)
        (by rw [hctx_bounces]; dsimp only [List.getD, Option.getD]; sep_perm)
        (Entails.trans (by rw [hctx_u]; sep_perm : _ ⊢
          ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 0x3a#64) <<< 3) .full (st.usageByClass.getD g.sc 0#64) ∗
          usageFrameSepAt vg pl st g.sc physBudget slotsBudget ∗ exclFuel fuel ∗ sepList (groupSepAt vg) st.groups) ?_)
      -- Shared `blk 21 -> blk 75` retention path when `!okay_to_free`:
      have hbr_retain : (1#32 <<< idx) + (g.freedMask ||| g.availMask) ≠ Pure.fullSlotMask32 g.lastIdx ∨
          (0 < g.mapPages ∧ Pure.sizeClassStride g.sc ≤ g.stride ∧ 7 ≤ g.sc ∧ g.sc < 39 ∧
            st.activeRings[g.sc]? = some [g.groupId]) :=
        Or.inr ⟨hmp_pos, hstride, hmid.1, hmid.2,
          (List.getElem?_eq_getElem hsc_lt).trans (congrArg some hring_sing)⟩
      have h_blk21 :
          (exclFuel fuel ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
            nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st g physBudget slotsBudget) 21
              [.int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 x3, .int .w64 ctxAddr,
               .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr] := by
        refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[3] rfl _ ?_
        nf_pure
        by_cases hx3z : BitVec.setWidth 32 x3 = 0#32
        · refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
            (args' := [.int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 ctxAddr,
              .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
            (by simp [envGet, Val.asBool, hx3z]) rfl ?_)
          rw [hctx_st]
          refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[4] rfl _ ?_
          nf_pure
          nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) _ _)
          refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) rfl ?_
          nf_pure
          refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
            (args' := [.int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 g.metaAddr])
            (by simp [envGet, Val.asBool, hact_st, g]) rfl ?_)
          refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[5] rfl _ ?_
          refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (ErasedSteps.wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_)
          have hll := nf_v4_rec_llsc_blk75 (vg := vg) (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
            (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) (fuel := fuel)
            hvac hlast0_st ⟨hsc48, hstride, hin_ring⟩ hbr_retain
          rw [hctx_st] at hll; exact Entails.trans (by sep_perm) hll
        · refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
            (args' := [.int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 g.metaAddr])
            (by simp [envGet, Val.asBool, hx3z]) rfl ?_)
          exact nf_v4_rec_llsc_blk75 (vg := vg) (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
            (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) (fuel := fuel)
            hvac hlast0_st ⟨hsc48, hstride, hin_ring⟩ hbr_retain
      -- blk 20 (+0x144): load usage, compare, 4x select for `ccmp`
      refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[2] rfl _ ?_
      nf_pure
      refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 g.sc + 0x3a#64) <<< 3) rfl ?_
      refine wpOps_nfSkipPure _ _ ?_
      dsimp only [nfSkipPure, evalCorePureOp, envGetList, envGet, argAt, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool,
        evalBinOp, evalCmpPred, evalOvfPred, W.bits]
      simp only [Val.asInt_int]
      have wpSelectBool : ∀ {cVar aVar bVar ty rest env Q P} {b : Bool} {va vb : Val},
          envGet env cVar = .bool b →
          envGet env aVar = va → envGet env bVar = vb →
          va.ty = ty → vb.ty = ty →
          (b = false → P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (vb :: env) Q) →
          (b = true → P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (va :: env) Q) →
          P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
            (.pure (.select ty) [cVar, aVar, bVar] :: rest) env Q := by
        intro cVar aVar bVar ty rest env Q P b va vb hc ha hb htya htyb h0 h1
        cases b
        · exact wpOps_pure_select_false hc hb htyb (h0 rfl)
        · exact wpOps_pure_select_true hc ha htya (h1 rfl)
      refine wpSelectBool rfl rfl rfl rfl rfl (fun hcs_b => ?_) (fun hcs_b => ?_)
      · have hcs_b' : _ = Val.bool false := congrArg Val.bool hcs_b
        refine wpOps_pure_select_false (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; exact hcs_b') rfl rfl ?_
        refine wpOps_pure_select_false (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; exact hcs_b') rfl rfl ?_
        refine wpOps_pure_select_false (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; exact hcs_b') rfl rfl ?_
        nf_pure
        refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
          (args' := [.int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 x3, .int .w64 ctxAddr,
            .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
          (by simp [envGet, Val.asBool]) rfl ?_)
        refine Entails.trans ?_ h_blk21
        rw [hctx_u]; dsimp only [List.getD, Option.getD]; sep_perm
      · have hcs_b' : _ = Val.bool true := congrArg Val.bool hcs_b
        refine wpOps_pure_select_true (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; exact hcs_b') rfl rfl ?_
        refine wpOps_pure_select_true (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; exact hcs_b') rfl rfl ?_
        refine wpOps_pure_select_true (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; exact hcs_b') rfl rfl ?_
        nf_pure
        have wpCondBrSplit : ∀ {cVar lT argsT lF argsF env P} {b : Bool},
            envGet env cVar = .bool b →
            (b = false → P ⊢ nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st g physBudget slotsBudget) lF (envGetList env argsF)) →
            (b = true → P ⊢ nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st g physBudget slotsBudget) lT (envGetList env argsT)) →
            P ⊢ wpTerm arm64V4Arch .erased envCtx 20
              (wpBlockTerm arm64V4Arch .erased envCtx cfg V4.nontrivialFreeFn ab
                (nfV4RecPostAt vg pl st g physBudget slotsBudget)
                (nfV4RecPostAt vg pl st g physBudget slotsBudget) onExit)
              (nfV4RecPostAt vg pl st g physBudget slotsBudget)
              (nfV4RecPostAt vg pl st g physBudget slotsBudget)
              (.condBr cVar lT argsT lF argsF) env := by
          intro cVar lT argsT lF argsF env P b hc h0 h1
          cases b
          · exact wpTerm_condBr_false_eq (by rw [hc]) rfl (h0 rfl)
          · exact wpTerm_condBr_true_eq (by rw [hc]) rfl (h1 rfl)
        refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpCondBrSplit rfl (fun _ => ?_) (fun _ => ?_))
        · refine Entails.trans ?_ h_blk21
          rw [hctx_u]; dsimp only [List.getD, Option.getD]; sep_perm
        · refine Entails.trans ?_ h_blk17
          rw [hctx_u]; dsimp only [List.getD, Option.getD]; sep_perm
  · have hsc_out :
        (!((31#32).ule (BitVec.ofNat 32 g.sc - 7#32) && !((BitVec.ofNat 32 g.sc - 7#32 - 31#32) == 0#32))) = false :=
      (show ∀ k : Fin 48, ¬(7 ≤ k.val ∧ k.val < 39) →
        (!((31#32).ule (BitVec.ofNat 32 k.val - 7#32) && !((BitVec.ofNat 32 k.val - 7#32 - 31#32) == 0#32))) = false by decide) ⟨g.sc, hsc48⟩ hmid
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
      (by simp [envGet, Val.asBool, show (!((31#32).ule (BitVec.ofNat 32 (st.groups[gPos]'hvac.1).sc - 7#32) &&
            !((BitVec.ofNat 32 (st.groups[gPos]'hvac.1).sc - 7#32 - 31#32) == 0#32))) = false from hsc_out])
      (by simp [envGetList, envGet, hsym1, ctxAddr, ctxPage, hmca, g]) ?_)
    exact h_blk17

/-! ## 2. Multi-Element Ring Unlink (`blk 25 -> blk 36/26 -> blk 37/27`) -/

theorem nf_v4_ring_unlink_blk25 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget fuel : Nat} {F : SepProp}
    (hpl : MallocngPlacement pl) (henv : NfEnvOk pl envCtx)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hsc0_st : ∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsc48_stride_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31)
    (hmp_lim_raw : (st.groups[gPos]'hvac.1).mapPages * 4096 < 2 ^ 64)
    (hg_freeable : (st.groups[gPos]'hvac.1).freeable = true)
    (hne0 : (st.groups[gPos]'hvac.1).nextMeta ≠ 0#64)
    (hne_self : (st.groups[gPos]'hvac.1).nextMeta ≠ (st.groups[gPos]'hvac.1).metaAddr)
    (h_nested_blk49 : ∀ (stMid1 : Pure.MallocngState),
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      (groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups ∗ F) ⊢
        nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 49
          [.int .w64 (st.groups[gPos]'hvac.1).metaAddr]) :
    (exclFuel fuel ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups ∗ F) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 25
        [.int .w64 (activeHeadMetaAddr st (st.groups[gPos]'hvac.1).sc),
         .int .w64 (st.groups[gPos]'hvac.1).nextMeta,
         .int .w64 (BitVec.ofNat 64 (st.groups[gPos]'hvac.1).sc),
         .int .w64 (st.groups[gPos]'hvac.1).metaAddr,
         .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)] := by
  let g := st.groups[gPos]'hvac.1
  change g.sc < 48 at hsc48
  obtain ⟨_, _, hc3⟩ := unlink_ring_cases (vg := vg) (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) hvac hsc48
  obtain ⟨rIdx, ⟨hsc_lt, hrIdx, hget_r⟩, hnon_eq, hhead_cases, hn_cases⟩ := hc3 hne0 hne_self
  let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos (some rIdx) st.usageByClass
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let ctxPage := pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64
  have hsym1 : envCtx.symAddr 1 = ctxAddr := by dsimp only [ctxAddr]; rw [← hmca]; exact henv.ctx_addr
  have hctx_eq : (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64) + (envCtx.symAddr 1 &&& 0xfff#64) = ctxAddr := by
    dsimp only [ctxAddr]; rw [hsym1, ← hmca]; exact bv64_hi52_add_lo12 _
  have hctx_st : allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full (activeHeadMetaAddr st g.sc) ∗
        mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
    rw [allocMetaStateSepAt_eq_active_split pl st hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48]
  -- Shared continuation from `ops[12..]` of `blk 25` (after neighbor links are updated):
  have h_after_neighbors :
      (exclFuel fuel ∗ groupSepAt vg g ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) stUnl.groups ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit
          [Op.pure (CorePureOp.const W.w64 3#64) [], Op.pure (CorePureOp.bin BinOp.shl W.w64) [4, 0],
           Op.pure (CorePureOp.bin BinOp.add W.w64) [7, 0], Op.load MemW.w64 0,
           Op.pure (CorePureOp.bin BinOp.sub W.w64) [15, 0], Op.pure (CorePureOp.const W.w64 0#64) [],
           Op.pure (CorePureOp.cmp CmpPred.slt W.w64) [1, 0], Op.pure (CorePureOp.cmp CmpPred.eq W.w64) [2, 1],
           Op.pure (CorePureOp.cmp CmpPred.uge W.w64) [19, 4], Op.pure (CorePureOp.ovf OvfPred.subS W.w64) [20, 5]]
          [.int .w64 g.prevMeta, .int .w64 (g.prevMeta + 8#64), .int .w64 8#64,
           .int .w64 (BitVec.ofNat 64 g.sc + 10#64), .int .w64 10#64, .int .w64 ctxAddr,
           .int .w64 (envCtx.symAddr 1 &&& 0xfff#64), .int .w64 0xfff#64, .int .w64 (envCtx.symAddr 1),
           .int .w64 g.prevMeta, .int .w64 ctxPage, .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 g.sc),
           .int .w64 g.nextMeta, .int .w64 (activeHeadMetaAddr st g.sc)]
          (fun env' => wpTerm arm64V4Arch .erased envCtx 25
            (wpBlockTerm arm64V4Arch .erased envCtx cfg V4.nontrivialFreeFn ab
              (nfV4RecPostAt vg pl st g physBudget slotsBudget) (nfV4RecPostAt vg pl st g physBudget slotsBudget) onExit)
            (nfV4RecPostAt vg pl st g physBudget slotsBudget) (nfV4RecPostAt vg pl st g physBudget slotsBudget)
            V4.nfFnBlocks1[7].term env') := by
    rw [hctx_st, groupSep_eq_links_nf g]
    nf_pure
    nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) _ _)
    refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) rfl ?_
    nf_pure
    rcases hhead_cases with ⟨_, hact_st, hact_unl, hPos, hhPos, hact_hg, hav0_h, hna_h, hm_ne_h, hm_al_h, hm_lim_h, _, gid_h, rest_h, hring_h, hgid_h, hsc_h, hact_le_h⟩ | ⟨_, hact_ne, hact_same⟩
    · -- `rIdx = 0` (`g` is ring head): `blk 25 -> blk 36 -> blk 26 -> blk 37 -> blk 27`
      have hctx_unl : allocMetaStateSepAt vg pl stUnl physBudget slotsBudget =
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full g.nextMeta ∗
            mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
        rw [allocMetaStateSepAt_eq_active_split pl stUnl hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48, hact_unl, hnon_eq]
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
        (args' := [.int .w64 g.metaAddr, .int .w64 ctxAddr, .int .w64 (BitVec.ofNat 64 g.sc + 10#64),
          .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
        (by simp [envGet, Val.asBool, hact_st, g]) (by simp [envGetList, envGet, hact_st, g]) ?_)
      -- blk 36 (+0x258): load [m+8], store to ctx.active[sc] -> blk 26
      refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[0] rfl _ ?_
      nf_pure
      nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
      refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 8#64) rfl ?_
      nf_pure
      nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) (newV := g.nextMeta) rfl rfl ?_
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (ErasedSteps.wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_)
      -- blk 26 (+0x1b8): [m] := 0, [m+8] := 0, x0 == x19 (true) -> blk 37
      refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[8] rfl _ ?_
      nf_pure
      nf_pull (ptsToU64 g.metaAddr _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr) (newV := 0#64) rfl rfl ?_
      nf_pure
      nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr + 8#64) (newV := 0#64) rfl rfl ?_
      nf_pure
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
        (by simp [envGet, Val.asBool]) rfl ?_)
      refine Entails.trans (by
          rw [groupSep_eq_links_nf { g with prevMeta := 0#64, nextMeta := 0#64 },
              groupLinksRestSep_set_links g 0#64 0#64, hctx_unl]; sep_perm :
          _ ⊢ exclFuel fuel ∗ allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗
            sepList (groupSepAt vg) stUnl.groups ∗ (groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗ F)) ?_
      exact nf_v4_activate_blk37 (vg := vg) (stUnl := stUnl) (F := groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗ F)
        henv hsc48 hhPos hact_hg hav0_h hna_h hm_ne_h hm_al_h hm_lim_h
        (Entails.trans (by dsimp only [g]; sep_perm)
          (nf_v4_post_unlink_blk27 (vg := vg) (F := F) hpl henv hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
            hmp_lim_raw hg_freeable (optRIdx := some rIdx) ⟨hsc48, hsc_lt, hrIdx, hget_r⟩
            (Or.inr ⟨hPos, hhPos, gid_h, rest_h, hring_h, hgid_h, hsc_h, hav0_h, hact_le_h, rfl⟩) h_nested_blk49))
    · -- `0 < rIdx` (`g` is non-head): `blk 25 -> blk 26 -> blk 27`
      have hctx_unl : allocMetaStateSepAt vg pl stUnl physBudget slotsBudget = allocMetaStateSepAt vg pl st physBudget slotsBudget := by
        rw [allocMetaStateSepAt_eq_active_split pl stUnl hsc48 physBudget slotsBudget,
            allocMetaStateSepAt_eq_active_split pl st hsc48 physBudget slotsBudget, hact_same, hnon_eq]
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
        (args' := [.int .w64 (activeHeadMetaAddr st g.sc), .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
        (by simp [envGet, Val.asBool]; dsimp only [g]; bv_omega) rfl ?_)
      -- blk 26 (+0x1b8): [m] := 0, [m+8] := 0, x0 == x19 (false) -> blk 27
      refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[8] rfl _ ?_
      nf_pure
      nf_pull (ptsToU64 g.metaAddr _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr) (newV := 0#64) rfl rfl ?_
      nf_pure
      nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr + 8#64) (newV := 0#64) rfl rfl ?_
      nf_pure
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
        (args' := [.int .w64 g.metaAddr, .int .w64 ctxPage])
        (by simp [envGet, Val.asBool]; dsimp only [g]; bv_omega) rfl ?_)
      refine Entails.trans (by
          rw [groupSep_eq_links_nf { g with prevMeta := 0#64, nextMeta := 0#64 },
              groupLinksRestSep_set_links g 0#64 0#64, hctx_unl, hctx_st]; sep_perm :
          _ ⊢ (groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
            allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗ sepList (groupSepAt vg) stUnl.groups ∗ F) ∗ exclFuel fuel) ?_
      refine Entails.trans (sepConj_elim_left _ (exclFuel fuel)) ?_
      exact nf_v4_post_unlink_blk27 (vg := vg) (stAct := stUnl) (F := F) hpl henv hvac hall hsc48
        hsc0_st hlast0_st hsc48_stride_st hmp_lim_raw hg_freeable
        (optRIdx := some rIdx) ⟨hsc48, hsc_lt, hrIdx, hget_r⟩ (Or.inl rfl) h_nested_blk49
  -- Step `blk 25` ops `[0..11]` across 2-element vs `≥ 3`-element ring shapes:
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[7] rfl _ ?_
  rcases hn_cases with ⟨gp, _, _, hgp_eq_p, hgn_eq_gp, _, _, hgrp_pre, hgrp_post⟩ |
      ⟨gp, _, gn, _, _, _, _, hgp_eq_p, hgn_eq_n, _, _, _, _, hgrp_pre, hgrp_post⟩
  · -- 2-element ring (`gp` is both `prev` and `next` of `g`):
    rw [hgrp_pre, groupSep_eq_links_nf g, groupSep_eq_links_nf gp, ← hgp_eq_p, hgn_eq_gp]
    nf_pull (ptsToU64 g.metaAddr _ _)
    refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr) rfl ?_
    nf_pure
    nf_pull (ptsToU64 (gp.metaAddr + 8#64) _ _)
    refine ShallowHelpers.wpOps_store_u64_erased (addr := gp.metaAddr + 8#64) (newV := gp.metaAddr) (by simp [envGet, hgp_eq_p]) rfl ?_
    nf_pull (ptsToU64 g.metaAddr _ _)
    refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr) rfl ?_
    nf_pull (ptsToU64 gp.metaAddr _ _)
    refine ShallowHelpers.wpOps_store_u64_erased (addr := gp.metaAddr) (newV := gp.metaAddr) rfl (by simp [envGet, hgp_eq_p]) ?_
    have henv_eq : ([Val.int W.w64 gp.metaAddr, Val.int W.w64 (gp.metaAddr + 8#64), Val.int W.w64 8#64,
        Val.int W.w64 (BitVec.ofNat 64 g.sc + 10#64), Val.int W.w64 10#64,
        Val.int W.w64 (ctxPage + ((envCtx.symAddr 1 + BitVec.ofInt 64 0) &&& 0xfff#64)),
        Val.int W.w64 ((envCtx.symAddr 1 + BitVec.ofInt 64 0) &&& 0xfff#64), Val.int W.w64 0xfff#64,
        Val.int W.w64 (envCtx.symAddr 1 + BitVec.ofInt 64 0), Val.int W.w64 gp.metaAddr,
        Val.int W.w64 ctxPage, Val.int W.w64 g.metaAddr, Val.int W.w64 (BitVec.ofNat 64 g.sc),
        Val.int W.w64 gp.metaAddr, Val.int W.w64 (activeHeadMetaAddr st g.sc)] : List Val) =
        [Val.int W.w64 g.prevMeta, Val.int W.w64 (g.prevMeta + 8#64), Val.int W.w64 8#64,
         Val.int W.w64 (BitVec.ofNat 64 g.sc + 10#64), Val.int W.w64 10#64, Val.int W.w64 ctxAddr,
         Val.int W.w64 (envCtx.symAddr 1 &&& 0xfff#64), Val.int W.w64 0xfff#64, Val.int W.w64 (envCtx.symAddr 1),
         Val.int W.w64 g.prevMeta, Val.int W.w64 ctxPage, Val.int W.w64 g.metaAddr, Val.int W.w64 (BitVec.ofNat 64 g.sc),
         Val.int W.w64 g.nextMeta, Val.int W.w64 (activeHeadMetaAddr st g.sc)] := by
      simp [hctx_eq, ctxPage, show gp.metaAddr = g.prevMeta from hgp_eq_p, show g.nextMeta = gp.metaAddr from hgn_eq_gp]
    change _ ⊢ wpOps _ _ _ _ _ _ _ [Val.int W.w64 gp.metaAddr, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _
    rw [henv_eq]
    refine Entails.trans ?_ h_after_neighbors
    rw [← hgrp_post, groupSep_eq_links_nf g, groupSep_eq_links_nf { gp with prevMeta := gp.metaAddr, nextMeta := gp.metaAddr },
        groupLinksRestSep_set_links gp gp.metaAddr gp.metaAddr, ← hgp_eq_p, hgn_eq_gp]; sep_perm
  · -- `≥ 3`-element ring (`gp ≠ gn`):
    rw [hgrp_pre, groupSep_eq_links_nf g, groupSep_eq_links_nf gp, groupSep_eq_links_nf gn, ← hgp_eq_p, ← hgn_eq_n]
    nf_pull (ptsToU64 g.metaAddr _ _)
    refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr) rfl ?_
    nf_pure
    nf_pull (ptsToU64 (gp.metaAddr + 8#64) _ _)
    refine ShallowHelpers.wpOps_store_u64_erased (addr := gp.metaAddr + 8#64) (newV := gn.metaAddr) (by simp [envGet, hgp_eq_p]) (by simp [envGet, hgn_eq_n]) ?_
    nf_pull (ptsToU64 g.metaAddr _ _)
    refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr) rfl ?_
    nf_pull (ptsToU64 gn.metaAddr _ _)
    refine ShallowHelpers.wpOps_store_u64_erased (addr := gn.metaAddr) (newV := gp.metaAddr) (by simp [envGet, hgn_eq_n]) (by simp [envGet, hgp_eq_p]) ?_
    have henv_eq : ([Val.int W.w64 gp.metaAddr, Val.int W.w64 (gp.metaAddr + 8#64), Val.int W.w64 8#64,
        Val.int W.w64 (BitVec.ofNat 64 g.sc + 10#64), Val.int W.w64 10#64,
        Val.int W.w64 (ctxPage + ((envCtx.symAddr 1 + BitVec.ofInt 64 0) &&& 0xfff#64)),
        Val.int W.w64 ((envCtx.symAddr 1 + BitVec.ofInt 64 0) &&& 0xfff#64), Val.int W.w64 0xfff#64,
        Val.int W.w64 (envCtx.symAddr 1 + BitVec.ofInt 64 0), Val.int W.w64 gp.metaAddr,
        Val.int W.w64 ctxPage, Val.int W.w64 g.metaAddr, Val.int W.w64 (BitVec.ofNat 64 g.sc),
        Val.int W.w64 gn.metaAddr, Val.int W.w64 (activeHeadMetaAddr st g.sc)] : List Val) =
        [Val.int W.w64 g.prevMeta, Val.int W.w64 (g.prevMeta + 8#64), Val.int W.w64 8#64,
         Val.int W.w64 (BitVec.ofNat 64 g.sc + 10#64), Val.int W.w64 10#64, Val.int W.w64 ctxAddr,
         Val.int W.w64 (envCtx.symAddr 1 &&& 0xfff#64), Val.int W.w64 0xfff#64, Val.int W.w64 (envCtx.symAddr 1),
         Val.int W.w64 g.prevMeta, Val.int W.w64 ctxPage, Val.int W.w64 g.metaAddr, Val.int W.w64 (BitVec.ofNat 64 g.sc),
         Val.int W.w64 g.nextMeta, Val.int W.w64 (activeHeadMetaAddr st g.sc)] := by
      simp [hctx_eq, ctxPage, show gp.metaAddr = g.prevMeta from hgp_eq_p, show gn.metaAddr = g.nextMeta from hgn_eq_n]
    change _ ⊢ wpOps _ _ _ _ _ _ _ [Val.int W.w64 gp.metaAddr, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _
    rw [henv_eq]
    refine Entails.trans ?_ h_after_neighbors
    rw [← hgrp_post, groupSep_eq_links_nf g, groupSep_eq_links_nf { gp with nextMeta := gn.metaAddr },
        groupSep_eq_links_nf { gn with prevMeta := gp.metaAddr },
        groupLinksRestSep_set_links gp gp.prevMeta gn.metaAddr,
        groupLinksRestSep_set_links gn gp.metaAddr gn.nextMeta, ← hgp_eq_p, ← hgn_eq_n]; sep_perm

end VerifiedLibraries.Mallocng
end

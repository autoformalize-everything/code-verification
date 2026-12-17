/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedUnlinkRing
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-! # All-Free Dispatch, `okay_to_free` Heuristic & Ring Unlink (`NontrivialFreeNestedUnlink`) -/

public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust ProofLib.V4 ProofLib.Arm64.V4

/-! ## Top-Level All-Free Dispatch (`nf_v4_allfree_blk4`) -/

/-- V4 cut-point `blk 4` (`+0x68`): all-free dispatch across `g.sc = Pure.MMAP_SC` (`63`) and
    `g.sc < 48` (Ring Cases 1, 2, 3), handing off nested collapse (`g.mapPages = 0`) at `blk 49`
    (`+0x304`) to `h_nested_blk49`. -/
theorem nf_v4_allfree_blk4 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget fuel : Nat} {x3 : BitVec 64}
    (hpl : MallocngPlacement pl) (henv : NfEnvOk pl envCtx)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hsc0_st : ∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsc48_stride_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31)
    (h_nested_blk49 : ∀ (stMid1 : Pure.MallocngState),
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 49
        [.int .w64 (st.groups[gPos]'hvac.1).metaAddr]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
    nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 4
      [.int .w64 (BitVec.ofNat 64 (st.groups[gPos]'hvac.1).sc),
       .int .w64 ((1#32 <<< idx).zeroExtend 64),
       .int .w64 x3,
       .int .w64 (BitVec.ofNat 64 (st.groups[gPos]'hvac.1).lastIdx),
       .int .w64 (st.groups[gPos]'hvac.1).metaAddr] := by
  have hva_eq : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  obtain ⟨gw, hinv_stw, hgw_id, _, _, _, _, hgw_sc, hnd_gid, _, _, _⟩ := vacated_stw_facts_pub hvac
  have ⟨hgPos, _, _, req_v, off_v, _, hinv_dw⟩ := hvac
  obtain ⟨_, _, _, _, _, _, _, hlast32, hg_s_len, _, _, _⟩ := Pure.VacatedSlotState.groupWf_wit hvac
  obtain ⟨hslots_free, _, _, _⟩ := Pure.vacated_all_slots_free hvac hall
  let g := st.groups[gPos]'hgPos
  change g.lastIdx < 32 at hlast32; change g.slots.length = g.lastIdx + 1 at hg_s_len
  let gw0 : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req_v off_v) }
  let stw0 : Pure.MallocngState := { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw0 }
  have hinv_stw0 : Pure.MallocngStateInv stw0 := by
    unfold Pure.withDummyUserAlloc at hinv_dw; rwa [List.getElem?_eq_getElem hgPos] at hinv_dw
  have hgw0_mem : gw0 ∈ stw0.groups := List.mem_of_getElem
    (i := gPos) (h := by dsimp only [stw0]; rw [List.length_set]; exact hgPos) (by dsimp only [stw0]; exact List.getElem_set_self _)
  have hgw_wf := hinv_stw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 gw0 hgw0_mem
  have hg_freeable : g.freeable = true := hgw_wf.2.2.2.2.2.2.2.1
  have hsc_cases : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := hgw_wf.2.2.2.2.2.2.2.2.1
  have hmp_lim : g.mapPages * 4096 ≤ USER_VA_LIMIT := by
    by_cases hmp0 : g.mapPages = 0
    · rw [hmp0]; exact Nat.zero_le _
    · have h := (hgw_wf.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.pos_of_ne_zero hmp0)).2.2.2.2
      dsimp only [gw0] at h; rw [hva_eq] at h; omega
  have hmp_lim_raw : g.mapPages * 4096 < 2 ^ 64 := by omega
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  obtain ⟨hfl8, _⟩ := ptsToU64_lo8_lo16_eq (g.metaAddr + 32#64) flags
  obtain ⟨hsp_g, _⟩ := sepList_pos_split (groupSepAt vg) st.groups hgPos g
  have hg_sep8 : groupSepAt vg g = (ptsTo (g.metaAddr + 32#64) .full [BitVec.truncate 8 flags] ∗
      ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
      (ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags).drop 1) ∗
       ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
       ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       groupHdrOnlySep g ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g)) := by
    rw [groupSepAt_eq_parts g]; unfold groupMetaOnlySep; dsimp only [g]
    change (ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ ptsToU64 (g.metaAddr + 32#64) .full flags) ∗ _ = _
    rw [hfl8]; sep_perm
  have hg_sep32 : groupSepAt vg g = (ptsToU64 (g.metaAddr + 32#64) .full flags ∗
      (ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
       ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep g ∗
       sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g)) := by
    rw [groupSepAt_eq_parts g]; unfold groupMetaOnlySep; dsimp only [g, flags]; sep_perm
  have hsc64 : g.sc < 64 := by
    rcases hsc_cases with h | h
    · omega
    · rw [h]; exact (by decide : Pure.MMAP_SC < 64)
  have hb5_and : (BitVec.zeroExtend 64 (BitVec.truncate 8 flags) &&& 0x20#64 == 0#64) = false := by
    have hb5 : (BitVec.zeroExtend 64 (BitVec.truncate 8 flags)).getLsbD 5 = true := by
      rw [(show ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).getLsbD 5 = b.getLsbD 5 by decide)]
      dsimp only [flags]; rw [hg_freeable]
      exact (packMetaFlags_lo8_bits (mapPages := g.mapPages) hlast32 hsc64).2
    have hne : BitVec.zeroExtend 64 (BitVec.truncate 8 flags) &&& 0x20#64 ≠ 0#64 := by
      intro heq
      have h5 := congrArg (fun v : BitVec 64 => v.getLsbD 5) heq
      rw [BitVec.getLsbD_and, hb5] at h5
      exact absurd h5 (by decide)
    exact beq_false_of_ne hne
  have h_nested_F : ∀ (F : SepProp) (stMid1 : Pure.MallocngState),
      NestedCollapseCtx st stMid1 g →
      (groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups ∗
        (RODataAtomLoaded malloc_size_classesAtom pl ∗ F)) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st g physBudget slotsBudget) 49
        [.int .w64 g.metaAddr] := fun F stMid1 hc =>
    Entails.trans (by sep_perm : _ ⊢ F ∗ _) (Entails.trans (sepConj_elim_right _ _) (h_nested_blk49 stMid1 hc))
  -- blk 4 (+0x68): load freeable byte, branch false -> blk 5
  rw [hsp_g, show st.groups[gPos]'hgPos = g from rfl, hg_sep8]
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[4] rfl _ ?_
  nf_pure
  nf_pull (ptsTo (g.metaAddr + 32#64) _ _)
  refine ShallowHelpers.wpOps_load_u8_erased (addr := g.metaAddr + 32#64) rfl ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
    (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64),
      .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 8 flags)), .int .w64 x3,
      .int .w64 (BitVec.ofNat 64 g.lastIdx), .int .w64 g.metaAddr])
    (by simp [envGet, Val.asBool, hb5_and]) rfl ?_)
  -- blk 5 (+0x70): compare w0 vs 47 (`b.gt`), load `g.nextMeta`
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[5] rfl _ ?_
  nf_pure
  nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 8#64) rfl ?_
  nf_pure
  rcases hsc_cases with hsc48 | hsc_mmap
  · -- Branch A: `g.sc < 48` (`b.gt 0x4a8` NOT taken -> blk 6)
    have hgt_false :
        (!((BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 0x2f#32) == 0#32) &&
          !((BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 0x2f#32).slt 0#32 !=
            decide ((BitVec.truncate 32 (BitVec.ofNat 64 g.sc)).toInt - (0x2f#32).toInt < -↑(2 ^ (32 - 1)) ∨
              ↑(2 ^ (32 - 1)) ≤ (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)).toInt - (0x2f#32).toInt))) = false := by
      exact (show ∀ k : Fin 48,
        (!((BitVec.truncate 32 (BitVec.ofNat 64 k.val) - 0x2f#32) == 0#32) &&
          !((BitVec.truncate 32 (BitVec.ofNat 64 k.val) - 0x2f#32).slt 0#32 !=
            decide ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toInt - (0x2f#32).toInt < -↑(2 ^ (32 - 1)) ∨
              ↑(2 ^ (32 - 1)) ≤ (BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toInt - (0x2f#32).toInt))) = false by decide) ⟨g.sc, hsc48⟩
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64),
        .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 8 flags)), .int .w64 x3,
        .int .w64 g.nextMeta, .int .w64 (BitVec.ofNat 64 g.lastIdx), .int .w64 g.metaAddr])
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]; exact hgt_false) rfl ?_)
    have hsc_sext : ((BitVec.ofNat 64 g.sc <<< 32).sshiftRight 32) = BitVec.ofNat 64 g.sc :=
      (show ∀ k : Fin 48, (BitVec.ofNat 64 k.val <<< 32).sshiftRight 32 = BitVec.ofNat 64 k.val by decide) ⟨g.sc, hsc48⟩
    have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64
    have hsym1 : envCtx.symAddr 1 = ctxAddr := by dsimp only [ctxAddr]; rw [← hmca]; exact henv.ctx_addr
    have hctx_eq : (envCtx.symAddr 1 &&& 0xfffffffffffff000#64) + (envCtx.symAddr 1 &&& 0xfff#64) = ctxAddr := by
      rw [bv64_hi52_add_lo12, hsym1]
    have hctx_page : envCtx.symAddr 1 &&& 0xfffffffffffff000#64 = ctxPage := by
      dsimp only [ctxPage]; rw [hsym1]; dsimp only [ctxAddr]; rw [← hmca]
    have hctx_st : allocMetaStateSepAt vg pl st physBudget slotsBudget =
        (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full (activeHeadMetaAddr st g.sc) ∗
          mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
      rw [allocMetaStateSepAt_eq_active_split pl st hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48]
    -- Shared cut-point `blk 10` (Ring Case 1: `g.nextMeta = 0#64`):
    have h_blk10_ring1 : g.nextMeta = 0#64 →
        (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
        nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st g physBudget slotsBudget) 10
          [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (BitVec.ofNat 64 g.lastIdx),
           .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr] := by
      intro hn0
      obtain ⟨hc1, _, _⟩ := unlink_ring_cases (vg := vg) (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) hvac hsc48
      obtain ⟨_, hnot_in, hctx_unl_eq, hgrp_unl_eq⟩ := hc1 hn0
      let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos none st.usageByClass
      obtain ⟨hul_unl, hmmap_post, hnested_post⟩ :=
        unlink_finalize_post hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
          (optRIdx := none) hnot_in (Or.inl rfl)
      refine Entails.trans (Q := allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗
          (groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗ sepList (groupSepAt vg) stUnl.groups ∗
            (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel)))
        (by rw [hctx_unl_eq, hgrp_unl_eq]; sep_perm) ?_
      exact nf_v4_usage_dec_blk10 henv hsc48 hlast32 hul_unl
        (Entails.trans (by sep_perm)
          (nf_v4_finish_blk28 hpl henv (List.getElem_mem hgPos) hsc48 hmp_lim_raw hmmap_post hnested_post (h_nested_F (exclFuel fuel))))
    -- Shared cut-point `blk 9` (`+0xb8`):
    have h_at_blk9 :
        (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
        nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st g physBudget slotsBudget) 9
          [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.nextMeta, .int .w64 (BitVec.ofNat 64 g.lastIdx),
           .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr] := by
      refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[9] rfl _ ?_
      nf_pure
      by_cases hn0 : g.nextMeta = 0#64
      · refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
          (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (BitVec.ofNat 64 g.lastIdx),
            .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
          (by simp [envGet, Val.asBool, hn0]) rfl ?_)
        exact h_blk10_ring1 hn0
      · refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
          (args' := [.int .w64 g.nextMeta, .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]; simp [hn0]) rfl ?_)
        -- blk 24 (+0x17c): load activeHeadMetaAddr, compare `g.nextMeta == g.metaAddr`
        rw [hctx_st]
        refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[6] rfl _ ?_
        nf_pure
        nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) _ _)
        refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3)
          (by simp [envGet, hctx_eq]) ?_
        by_cases hn_self : g.nextMeta = g.metaAddr
        · refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
            (args' := [.int .w64 (activeHeadMetaAddr st g.sc), .int .w64 (BitVec.ofNat 64 g.sc),
              .int .w64 g.metaAddr, .int .w64 ctxPage])
            (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]; rw [hn_self, BitVec.sub_self]; rfl)
            (by simp [envGetList, envGet, hctx_page]) ?_)
          obtain ⟨_, hc2, _⟩ := unlink_ring_cases (vg := vg) (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) hvac hsc48
          obtain ⟨_, _, hact_st, _, _, _⟩ := hc2 hn_self
          refine Entails.trans (Q := allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups ∗
              (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel))
            (by rw [hctx_st]; sep_perm) ?_
          rw [hact_st]
          exact nf_v4_singleton_zero_blk18 (vg := vg) (F := RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel)
            hpl henv hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st hmp_lim_raw hg_freeable hn_self
            (h_nested_F (exclFuel fuel))
        · have hne_sub : (g.metaAddr - g.nextMeta == 0#64) = false := by
            apply beq_false_of_ne; intro h0; exact hn_self (by bv_omega)
          refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
            (args' := [.int .w64 (activeHeadMetaAddr st g.sc), .int .w64 g.nextMeta,
              .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
            (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]; exact hne_sub)
            (by simp [envGetList, envGet, hctx_page]) ?_)
          refine Entails.trans ?_
            (nf_v4_ring_unlink_blk25 (fuel := fuel) (F := RODataAtomLoaded malloc_size_classesAtom pl ∗ emp)
              hpl henv hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st hmp_lim_raw hg_freeable hn0 hn_self (h_nested_F emp))
          rw [hctx_st]; sep_perm
    -- Shared cut-point `blk 13` (`+0xe4`, with `0 < g.mapPages` and `Pure.sizeClassStride g.sc ≤ g.stride`):
    have h_at_blk13 : 0 < g.mapPages → Pure.sizeClassStride g.sc ≤ g.stride →
        (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
        nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st g physBudget slotsBudget) 13
          [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 x3,
           .int .w64 g.nextMeta, .int .w64 (BitVec.ofNat 64 g.lastIdx), .int .w64 (BitVec.ofNat 64 g.sc),
           .int .w64 g.metaAddr] := by
      intro hmp_pos_13 hstride_le
      refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[13] rfl _ ?_
      nf_pure
      by_cases hn_self : g.nextMeta = g.metaAddr
      · refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
          (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 x3,
            .int .w64 (BitVec.ofNat 64 g.lastIdx), .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]; rw [hn_self, BitVec.sub_self]; rfl) rfl ?_)
        refine Entails.trans (sepConj_elim_right (RODataAtomLoaded malloc_size_classesAtom pl) _) ?_
        exact nf_v4_okay_to_free_blk16 hpl henv hvac hall hsc48 hmp_pos_13 hstride_le
          hsc0_st hlast0_st hsc48_stride_st hmp_lim_raw hg_freeable hn_self
          (fun _ hc => absurd hc.hmap0 (by dsimp only [g] at hmp_pos_13; omega))
      · have hne_sub : (g.metaAddr - g.nextMeta == 0#64) = false := by
          apply beq_false_of_ne; intro h0; exact hn_self (by bv_omega)
        refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
          (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.nextMeta, .int .w64 (BitVec.ofNat 64 g.lastIdx),
            .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]; exact hne_sub) rfl ?_)
        -- blk 14 (+0xec): check `g.nextMeta == 0#64`
        refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[14] rfl _ ?_
        nf_pure
        by_cases hn0 : g.nextMeta = 0#64
        · refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
            (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (BitVec.ofNat 64 g.lastIdx),
              .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
            (by simp [envGet, Val.asBool, hn0]) rfl ?_)
          exact h_blk10_ring1 hn0
        · have hne_b : (g.nextMeta == 0#64) = false := beq_false_of_ne hn0
          refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
            (args' := [.int .w64 g.nextMeta, .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
            (by simp [envGet, Val.asBool, hne_b]) rfl ?_)
          -- blk 15 (+0xf0): load `activeHeadMetaAddr st g.sc`, jump to `blk 25`
          rw [hctx_st]
          refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[15] rfl _ ?_
          nf_pure
          nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) _ _)
          refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3)
            (by simp [envGet, hctx_eq]) ?_
          refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_br_eq
            (args' := [.int .w64 (activeHeadMetaAddr st g.sc), .int .w64 g.nextMeta,
              .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
            (by simp [envGetList, envGet, hctx_page]) ?_)
          refine Entails.trans ?_
            (nf_v4_ring_unlink_blk25 (fuel := fuel) (F := RODataAtomLoaded malloc_size_classesAtom pl ∗ emp)
              hpl henv hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st hmp_lim_raw hg_freeable hn0 hn_self (h_nested_F emp))
          rw [hctx_st]; sep_perm
    -- Now step blk 6 (+0x7c):
    have hflags_hi : flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (g.mapPages * 4096) :=
      packMetaFlags_mask_hi52 g.lastIdx g.freeable g.sc g.mapPages hmp_lim_raw
    have hlast_and : (BitVec.zeroExtend 64 (BitVec.truncate 8 flags)) &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx := by
      dsimp only [flags]; rw [hg_freeable]; exact (packMetaFlags_lo8_bits hlast32 hsc64).1
    have hreasm32 :
        (ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗ ptsTo (g.metaAddr + 32#64) .full [BitVec.truncate 8 flags] ∗
          RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
          ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags).drop 1) ∗
          ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          groupHdrOnlySep g ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ⊢
        (ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          (ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
           ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
           ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep g ∗
           sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g) ∗
          RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) :=
      Entails.trans (Q := groupSepAt vg g ∗
          (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
            allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
            sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)))
        (by rw [hg_sep8]; sep_perm) (by rw [hg_sep32]; sep_perm)
    refine Entails.trans hreasm32 ?_
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[6] rfl _ ?_
    nf_pure
    refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 32#64) rfl ?_
    nf_pure
    by_cases hlast0 : g.lastIdx = 0
    · -- `lastIdx = 0` -> blk 7
      have hne_last_f : (!(BitVec.zeroExtend 64 (BitVec.truncate 8 flags) &&& 0x1f#64 == 0#64)) = false := by
        rw [hlast_and, hlast0]; rfl
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64),
          .int .w64 (BitVec.ofNat 64 (g.mapPages * 4096)), .int .w64 x3, .int .w64 g.nextMeta,
          .int .w64 flags, .int .w64 (BitVec.ofNat 64 g.lastIdx), .int .w64 g.metaAddr])
        (by simp [envGet, Val.asBool, hne_last_f])
        (by simp [envGetList, envGet, hflags_hi]) ?_)
      -- blk 7 (+0x8c): check `g.mapPages * 4096 == 0`
      refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[7] rfl _ ?_
      nf_pure
      by_cases hmp0 : g.mapPages = 0
      · refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
          (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.nextMeta,
            .int .w64 (BitVec.ofNat 64 g.lastIdx), .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
          (by simp [envGet, Val.asBool, hmp0])
          (by simp [envGetList, envGet, hsc_sext]) ?_)
        refine Entails.trans ?_ h_at_blk9
        rw [hsp_g, show st.groups[gPos]'hgPos = g from rfl, hg_sep32]; sep_perm
      · have hmp_pos : 0 < g.mapPages := Nat.pos_of_ne_zero hmp0
        have hnz_mp : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = false := by
          apply beq_false_of_ne; intro heq; have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp_lim_raw] at ht; change g.mapPages * 4096 = 0 at ht; omega
        refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
          (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64),
            .int .w64 x3, .int .w64 g.nextMeta, .int .w64 flags, .int .w64 (BitVec.ofNat 64 g.lastIdx),
            .int .w64 g.metaAddr])
          (by simp [envGet, Val.asBool, hnz_mp]) rfl ?_)
        have hstride_mp : g.stride = g.mapPages * 4096 - 16 := by
          change Pure.groupStride g.sc g.lastIdx g.mapPages = _; simp [Pure.groupStride, hsc48, hlast0, hmp_pos]
        refine Entails.trans (Q := RODataAtomLoaded malloc_size_classesAtom pl ∗
            (exclFuel fuel ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups))
          (by rw [hsp_g, show st.groups[gPos]'hgPos = g from rfl, hg_sep32]; sep_perm) ?_
        exact nf_v4_rodata_sc_blk8 henv hsc48 hmp_pos hmp_lim hflags_hi
          (fun hle => h_at_blk13 hmp_pos (hstride_mp ▸ hle))
          h_at_blk9
    · -- `lastIdx ≠ 0` -> blk 12
      have hne_last_t : (!(BitVec.zeroExtend 64 (BitVec.truncate 8 flags) &&& 0x1f#64 == 0#64)) = true := by
        rw [hlast_and]
        have hnz : BitVec.ofNat 64 g.lastIdx ≠ 0#64 := by
          intro h0; have ht := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hlast0 ht
        simp [beq_false_of_ne hnz]
      have hstride_eq : g.stride = Pure.sizeClassStride g.sc :=
        Pure.groupStride_multi_slot hsc48 (Or.inl hlast0)
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64),
          .int .w64 (BitVec.ofNat 64 (g.mapPages * 4096)), .int .w64 x3, .int .w64 g.nextMeta,
          .int .w64 (BitVec.ofNat 64 g.lastIdx), .int .w64 g.metaAddr])
        (by simp [envGet, Val.asBool, hne_last_t])
        (by simp [envGetList, envGet, hflags_hi]) ?_)
      -- blk 12 (+0xdc): check `g.mapPages * 4096 == 0`
      refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[12] rfl _ ?_
      nf_pure
      by_cases hmp0 : g.mapPages = 0
      · refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
          (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.nextMeta,
            .int .w64 (BitVec.ofNat 64 g.lastIdx), .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
          (by simp [envGet, Val.asBool, hmp0])
          (by simp [envGetList, envGet, hsc_sext]) ?_)
        refine Entails.trans ?_ h_at_blk9
        rw [hsp_g, show st.groups[gPos]'hgPos = g from rfl, hg_sep32]; sep_perm
      · have hmp_pos : 0 < g.mapPages := Nat.pos_of_ne_zero hmp0
        have hnz_mp : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = false := by
          apply beq_false_of_ne; intro heq; have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp_lim_raw] at ht; change g.mapPages * 4096 = 0 at ht; omega
        refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
          (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64),
            .int .w64 x3, .int .w64 g.nextMeta, .int .w64 (BitVec.ofNat 64 g.lastIdx),
            .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
          (by simp [envGet, Val.asBool, hnz_mp])
          (by simp [envGetList, envGet, hsc_sext]) ?_)
        refine Entails.trans ?_ (h_at_blk13 hmp_pos (by rw [hstride_eq]; exact Nat.le_refl _))
        rw [hsp_g, show st.groups[gPos]'hgPos = g from rfl, hg_sep32]; sep_perm
  · -- Branch B: `g.sc = Pure.MMAP_SC` (`63`, `blk 5 -> blk 80 -> blk 81 -> blk 28 -> blk 29`)
    have hgt_true :
        (!((BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 0x2f#32) == 0#32) &&
          !((BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 0x2f#32).slt 0#32 !=
            decide ((BitVec.truncate 32 (BitVec.ofNat 64 g.sc)).toInt - (0x2f#32).toInt < -↑(2 ^ (32 - 1)) ∨
              ↑(2 ^ (32 - 1)) ≤ (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)).toInt - (0x2f#32).toInt))) = true := by
      rw [hsc_mmap]; decide
    obtain ⟨hlast0_m, hmp_pos, _⟩ := hgw_wf.2.2.2.2.2.2.2.2.2.1 hsc_mmap
    dsimp only [gw0] at hlast0_m hmp_pos
    have hlinks0 := hinv_stw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 gw0 hgw0_mem
      (Or.inl (show gw0.sc ≥ 48 by change g.sc ≥ 48; rw [hsc_mmap]; decide))
    have hn0 : g.nextMeta = 0#64 := hlinks0.2.1
    have hul_st : st.usageByClass.length = 48 := hinv_stw.2.2.2.2.1
    let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos none st.usageByClass
    have hstUnl_eq : stUnl = { st with groups := Pure.eraseAt st.groups gPos } := by
      unfold stUnl Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgPos]
    obtain ⟨hinv_u, htbl_u, hma_u, _, hnot_fmr_u, hnot_grp_u, hma_wit_u, hm_ne_u, hphys_u⟩ :=
      Pure.unlinkAndEraseMmapGroup_inv (optRIdx := none) hvac hall hmp_pos (Or.inl hsc_mmap) hul_st
    have hlast0_u := unlinkAndEraseMmapGroupState_last0_sc (gPos := gPos) (optRIdx := none) (usage' := st.usageByClass) hlast0_st
    have hmp_props := hgw_wf.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos
    dsimp only [gw0] at hmp_props
    have hg_s4 : 4 ≤ g.stride := by
      change 4 ≤ Pure.groupStride g.sc g.lastIdx g.mapPages
      rw [hsc_mmap, Pure.groupStride_mmap]; omega
    have hrings_wf := hinv_stw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hact_all : ∀ i, activeHeadMetaAddr stUnl i = activeHeadMetaAddr st i := fun i => by
      unfold activeHeadMetaAddr; rw [hstUnl_eq]; dsimp only
      cases hh : (st.activeRings.getD i []).head? with
      | none => rfl
      | some gid =>
        have hmem_i : gid ∈ st.activeRings.getD i [] := List.mem_of_head? hh
        have hne_gid : gid ≠ g.groupId := by
          intro heq
          by_cases hi_lt : i < st.activeRings.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt] at hmem_i
            obtain ⟨gx, hgx_w, hgx_id, hgx_sc⟩ := (hrings_wf i hi_lt).2.1 gid hmem_i
            have hi48 : i < 48 := by have hl : st.activeRings.length = 48 := hinv_stw.2.2.2.2.2.2.2.1; omega
            obtain ⟨k, hk_w, rfl⟩ := List.mem_iff_getElem.mp hgx_w
            have hk : k < st.groups.length := by simpa using hk_w
            by_cases hkg : k = gPos
            · subst hkg; simp [hgw_sc] at hgx_sc; rw [hsc_mmap] at hgx_sc; change 63 = i at hgx_sc; omega
            · simp only [List.getElem_set_ne (Ne.symm hkg)] at hgx_id
              exact hkg (Pure.nodup_map_getElem_eq hnd_gid hk hgPos (hgx_id.trans heq))
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi_lt)] at hmem_i; cases hmem_i
        exact Pure.find_eraseAt_metaAddr st.groups gPos hgPos gid hne_gid
    have hctx_unl_eq : allocMetaStateSepAt vg pl stUnl physBudget slotsBudget = allocMetaStateSepAt vg pl st physBudget slotsBudget := by
      rw [allocMetaStateSepAt_eq_active_split pl stUnl (sc := 0) (by decide) physBudget slotsBudget,
          allocMetaStateSepAt_eq_active_split pl st (sc := 0) (by decide) physBudget slotsBudget, hact_all 0]
      congr 1
      exact mallocCtxNonActiveSepAt_congr_ring _ physBudget slotsBudget (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) fun i _ => hact_all i
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
      (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.nextMeta, .int .w64 g.metaAddr])
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]; exact hgt_true) rfl ?_)
    -- blk 80 (+0x4a8): check `g.nextMeta != 0#64` (false) -> blk 81
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks3[22] rfl _ ?_
    nf_pure
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
      (by simp [envGet, Val.asBool, hn0]) rfl ?_)
    -- blk 81 (+0x4ac): br blk 28
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks3[23] rfl _ ?_
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_br_eq
      (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr]) rfl ?_)
    -- blk 28 (+0x1d4): load flags, mask mapPages * 4096 != 0 -> blk 29
    have hreasm_mmap :
        (ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗ ptsTo (g.metaAddr + 32#64) .full [BitVec.truncate 8 flags] ∗
          RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
          ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags).drop 1) ∗
          ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          groupHdrOnlySep g ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ⊢
        (ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          (ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
           ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
           ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep g ∗
           sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g) ∗
          allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗ sepList (groupSepAt vg) stUnl.groups ∗
          exclFuel fuel) :=
      Entails.trans (Q := groupSepAt vg g ∗
          (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
            allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
            sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)))
        (by rw [hg_sep8]; sep_perm)
        (by rw [hg_sep32, hctx_unl_eq, hstUnl_eq]
            exact Entails.trans (by sep_perm : _ ⊢ RODataAtomLoaded malloc_size_classesAtom pl ∗ _) (sepConj_elim_right _ _))
    refine Entails.trans hreasm_mmap ?_
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[10] rfl _ ?_
    nf_pure
    refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 32#64) rfl ?_
    nf_pure
    have hflags_hi : flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (g.mapPages * 4096) :=
      packMetaFlags_mask_hi52 g.lastIdx g.freeable g.sc g.mapPages hmp_lim_raw
    have hnz_mp : (flags &&& 0xfffffffffffff000#64 == 0#64) = false := by
      rw [hflags_hi]; apply beq_false_of_ne; intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp_lim_raw] at ht; change g.mapPages * 4096 = 0 at ht; omega
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
      (by simp [envGet, Val.asBool, hnz_mp]) rfl ?_)
    have ⟨ma0, hma0_m, _⟩ := hma_wit_u
    have hua0_g : g.userAllocCount = 0 := userAllocCount_eq_zero_of_all_free hslots_free
    have hpool_u : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight stUnl (k + 1) := fun k hpk =>
      (Pure.PoolStructInvWithInFlight_eraseMmapGroup hpk hnd_gid hgPos hua0_g (optRIdx := none) trivial (Or.inr ⟨hsc_mmap, rfl⟩)).1
    have huac_u : UserAllocCountsEq stUnl st :=
      UserAllocCountsEq_unlinkAndEraseMmapGroup none st.usageByClass hgPos hua0_g
    have hsub_u : GroupsSubPreserved stUnl.groups st.groups :=
      GroupsSubPreserved_unlinkAndEraseMmapGroup st gPos none st.usageByClass
    have hnot_gid_u : ∀ g' ∈ stUnl.groups, g'.groupId ≠ g.groupId :=
      unlinkAndEraseMmapGroup_not_mem_groupId hnd_gid hgPos none st.usageByClass
    have her_len : stUnl.groups.length + 1 = st.groups.length := by
      rw [hstUnl_eq]; simp only [Pure.eraseAt, List.length_append, List.length_take, List.length_drop]; omega
    have hfmr_u : stUnl.freeMetaRing = st.freeMetaRing := by rw [hstUnl_eq]
    have hngid_u : stUnl.nextGroupId = st.nextGroupId := by rw [hstUnl_eq]
    have hamc_u : stUnl.availMetaCount = st.availMetaCount := by rw [hstUnl_eq]
    refine Entails.trans (Q := groupSepAt vg g ∗ allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗
        sepList (groupSepAt vg) stUnl.groups ∗ exclFuel fuel)
      (by rw [hg_sep32]; sep_perm)
      (nf_v4_mmap_collapse_blk29 (g := g) (F := exclFuel fuel) hpl henv hinv_u
        (initDone_eq_one_of_metaArea hinv_u hma0_m) hm_ne_u hma_wit_u hnot_fmr_u hnot_grp_u
        hmp_pos hmp_props.2.2.2.1 hg_s4 hgw_wf.2.2.2.1 hmp_props.2.2.1 (hva_eq ▸ hmp_props.2.2.2.2)
        hg_s_len hslots_free (Or.inr hsc_mmap)
        fun stOut hinvOut htblOut hmaOut hgrpOut hfmrOut hngidOut hamcOut hpoolOut hphysOut =>
          nfV4RecPostAt_intro hinvOut
            (fun k hpk => hpoolOut k (hpool_u k hpk))
            (htblOut.trans htbl_u) (hmaOut.trans hma_u)
            (UserAllocCountsEq.trans (UserAllocCountsEq_of_groups_eq hgrpOut) huac_u)
            ⟨hngidOut.trans hngid_u, hamcOut.trans hamc_u,
              by rw [hgrpOut, hfmrOut, List.length_append, List.length_singleton, hfmr_u]; omega⟩
            (by rw [hgrpOut]; exact hlast0_u) (by rw [hgrpOut]; exact hsub_u)
            (by rw [hphysOut]; exact hphys_u)
            (fun _ => ⟨rfl, by rw [hgrpOut]; exact hnot_gid_u⟩) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨g, List.getElem_mem hgPos, hmp_pos, rfl, by rw [hgrpOut]; exact hnot_gid_u⟩))

end VerifiedLibraries.Mallocng
end

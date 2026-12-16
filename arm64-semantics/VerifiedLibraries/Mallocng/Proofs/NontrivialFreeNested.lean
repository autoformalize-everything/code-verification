/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedBase
public import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-! # Recursive Nested-Group Collapse (`blk 59 .. blk 65 -> blk 34`, `NontrivialFreeNested`) -/

public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust ProofLib.V4 ProofLib.Arm64.V4
  VerifiedLibraries.Mallocng.CcTable

/-! ## 1. Self-Recursive `V4CallSpec` & Signed Comparison Helpers -/

/-- V4 call specification for a single recursive call `nontrivial_free(g.metaAddr, idx)`.
    Its precondition wraps the heap state in `|==>` so `blk 65` can apply the nested-group
    collapse `bupd` directly before calling without leaking `bupd` into `wpOps`. -/
@[expose] def nfSelfV4Spec (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (gPos idx : Nat) (hvac : Pure.VacatedSlotState st gPos idx)
    (physBudget slotsBudget : Nat) : V4CallSpec SepProp where
  cc := ccId2_2
  pre args :=
    ⌜args = [.int .w64 (st.groups[gPos]'hvac.1).metaAddr, .int .w64 (BitVec.ofNat 64 idx)]⌝ ∗
    |==> (allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
  post _args rets :=
    nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget rets

theorem bitvec32_sle_ofNat {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a).sle (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle_eq_decide]
  have hta : (BitVec.ofNat 32 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have htb : (BitVec.ofNat 32 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  rw [hta, htb]; exact decide_eq_decide.mpr ⟨by omega, by omega⟩

/-! ## 2. V4 `get_meta` Suffix (`blk 59 .. blk 64 -> blk 65`) -/

/-- V4 cut-point `blk 59` (`+0x390 .. +0x3fc` -> `blk 65`): verifies `meta_area.check == ctx.secret`,
    loads `.rodata` `malloc_size_classes[pg.sc]` (`pg.sc < 48`), verifies `pidx * u ≤ off16 < (pidx + 1) * u`,
    and verifies `off16 ≤ pg.mapPages * 256 - 1` when `pg.mapPages > 0`. -/
theorem nf_v4_nested_get_meta_blk59 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {pl : LinkPlacement} {st0 stMid : Pure.MallocngState} {g : Pure.GroupDesc}
    {physBudget slotsBudget : Nat}
    (henv : NfEnvOk pl envCtx) (hctx : NestedCollapseCtx st0 stMid g)
    (hcont :
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
        sepList (groupSepAt vg) stMid.groups ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 65
        [.int .w64 (stMid.groups[hctx.pPosMid]'hctx.hpMid).metaAddr,
         .int .w64 (BitVec.ofNat 64 hctx.pidx),
         .int .w64 g.groupAddr,
         .int .w64 g.metaAddr,
         .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
      sepList (groupSepAt vg) stMid.groups ∗ F) ⊢
    nfBlk envCtx cfg ab onExit post 59
      [.int .w64 (stMid.groups[hctx.pPosMid]'hctx.hpMid).metaAddr,
       .int .w64 (BitVec.ofNat 64 hctx.pidx),
       .int .w64 g.groupAddr,
       .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16
         (hctx.pidx * ((stMid.groups[hctx.pPosMid]'hctx.hpMid).stride / 16) + hctx.poff))),
       .int .w64 g.metaAddr] := by
  have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  let pg := stMid.groups[hctx.pPosMid]'hctx.hpMid
  let pidx := hctx.pidx
  let poff := hctx.poff
  let baseOff := pidx * (pg.stride / 16)
  let off16 := baseOff + poff
  let u := Pure.sizeClassUnits pg.sc
  have hpg_sc48 : pg.sc < 48 := hctx.hpg_sc48
  obtain ⟨_, hu_max⟩ := sizeClassUnits_le8191 hpg_sc48
  change u ≤ 8191 at hu_max
  obtain ⟨_, hpidx32, _, _, _, hoff16_lt, _, _, hu_lo, hu_hi, hu_20, hmp_fn⟩ := nested_parent_geom hctx
  change pidx < 32 at hpidx32; change off16 < 65536 at hoff16_lt
  change pidx * u ≤ off16 at hu_lo; change off16 < (pidx + 1) * u at hu_hi; change (pidx + 1) * u < 2 ^ 20 at hu_20
  obtain ⟨ma_pg, hma_pg_mem, k_pg, hk_pg, hpgm_eq, _, hma_pg_al, hma_pg_lim, hma_pg_ns⟩ := hctx.hma_pg
  have hns101 : ma_pg.carvedSlots ≤ 101 := hma_pg_ns
  obtain ⟨maIdx, hmaIdx, hma_get⟩ := List.mem_iff_getElem.mp hma_pg_mem
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
  let scAddr := pl.atomAddr malloc_size_classesAtom.id
  have hsym1 : envCtx.symAddr 1 = ctxAddr := henv.ctx_addr
  have hsym2 : envCtx.symAddr 2 = scAddr := henv.sc_addr
  have hctx_eq : (envCtx.symAddr 1 &&& 0xfffffffffffff000#64) + (envCtx.symAddr 1 &&& 0xfff#64) = ctxAddr := by
    rw [bv64_hi52_add_lo12, hsym1]
  have hctx_page : envCtx.symAddr 1 &&& 0xfffffffffffff000#64 = ctxPage := by
    dsimp only [ctxPage]; rw [hsym1]
  have hpg_page : pg.metaAddr &&& 0xfffffffffffff000#64 = ma_pg.base := by
    change (stMid.groups[hctx.pPosMid]'hctx.hpMid).metaAddr &&& _ = _
    rw [hpgm_eq]; exact page_mask_metaArea_nf hma_pg_al hma_pg_lim (by omega)
  -- Duplicate `.rodata` entry for `sizeClassUnits pg.sc`:
  have hdup :
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
        sepList (groupSepAt vg) stMid.groups ∗ F) ⊢
      (ptsToU16 (scAddr + BitVec.ofNat 64 (2 * pg.sc)) .discarded (BitVec.ofNat 16 u) ∗
        (RODataAtomLoaded malloc_size_classesAtom pl ∗
          allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
          sepList (groupSepAt vg) stMid.groups ∗ F)) :=
    extract_pers (Entails.trans (sepConj_elim_left _ _) (roData_sizeClass_u16 hpg_sc48))
  refine Entails.trans hdup ?_
  -- Expose `pgFlags` at `pg.metaAddr + 32` and `secret` from `allocMetaStateSepAt`:
  let pgFlags := Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages
  obtain ⟨hsp_pg, _⟩ := sepList_pos_split (groupSepAt vg) stMid.groups hctx.hpMid pg
  obtain ⟨PgRest, hpg_fl_sep⟩ : ∃ PgRest : SepProp, groupSepAt vg pg =
      (ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗ PgRest) := by
    obtain ⟨MetaRest, hmeta_sep⟩ : ∃ R : SepProp, groupMetaOnlySep pg =
        (ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗ R) :=
      ⟨ptsToU64 pg.metaAddr .full pg.prevMeta ∗ ptsToU64 (pg.metaAddr + 8#64) .full pg.nextMeta ∗
        ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
        ptsToU32 (pg.metaAddr + 24#64) .full pg.availMask ∗ ptsToU32 (pg.metaAddr + 28#64) .full pg.freedMask,
        by unfold groupMetaOnlySep; dsimp only [pgFlags]; ac_rfl⟩
    refine ⟨MetaRest ∗ groupHdrOnlySep pg ∗ sepList (slotSep pg) pg.slots.zipIdx ∗ groupTailSepAt vg pg, ?_⟩
    rw [groupSepAt_eq_parts pg, hmeta_sep]; ac_rfl
  obtain ⟨AmRest, ham_sp⟩ := allocMetaStateSep_secret_area_split (vg := vg) pl stMid hmaIdx physBudget slotsBudget
  rw [hma_get] at ham_sp
  obtain ⟨_, hpg_fl16⟩ := ptsToU64_lo8_lo16_eq (pg.metaAddr + 32#64) pgFlags
  dsimp only [pgFlags] at hpg_fl16
  rw [hsp_pg, show stMid.groups[hctx.pPosMid]'hctx.hpMid = pg from rfl, hpg_fl_sep, ham_sp, hpg_fl16]
  -- blk 59 (+0x390): verify `meta_area.check == ctx.secret`
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks3[1] rfl _ ?_
  nf_pure
  nf_pull (ptsToU64 ctxAddr _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr) (by simp [envGet, hctx_eq]) ?_
  nf_pull (ptsToU64 ma_pg.base _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := ma_pg.base) (by simp [envGet, hpg_page]) ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
    (args' := [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx), .int .w64 g.groupAddr,
      .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)), .int .w64 g.metaAddr, .int .w64 ctxPage])
    (by simp [envGet, Val.asBool])
    (by dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hctx_page]) ?_)
  -- blk 60 (+0x3a8): load `pg.sc` (16-bit), check `sc ≤ 47`
  have hsc64 : pg.sc < 64 := by omega
  have hsc_ubfx : ((BitVec.zeroExtend 64 (BitVec.truncate 16 pgFlags)) >>> ((6#64).toNat % 64)) &&& 0x3f#64 = BitVec.ofNat 64 pg.sc :=
    packMetaFlags_lo16_ubfx6_nf pg.lastIdx pg.freeable pg.mapPages hsc64
  have hsc_gt47_f :
      ((0x2f#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 pg.sc)) &&
        !(BitVec.truncate 32 (BitVec.ofNat 64 pg.sc) - 0x2f#32 == 0#32)) = false :=
    (by decide : ∀ k : Fin 48,
      ((0x2f#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) &&
        !(BitVec.truncate 32 (BitVec.ofNat 64 k.val) - 0x2f#32 == 0#32)) = false) ⟨pg.sc, hpg_sc48⟩
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks3[2] rfl _ ?_
  nf_pure
  nf_pull (ptsToU16 (pg.metaAddr + 32#64) _ _)
  refine ShallowHelpers.wpOps_load_u16_erased (addr := pg.metaAddr + 32#64) rfl ?_
  refine wpOps_nfSkipPure _ _ ?_
  dsimp only [nfSkipPure, evalCorePureOp, envGetList, envGet, argAt, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool,
    evalBinOp, evalCmpPred, evalOvfPred, W.bits]
  simp only [Val.asInt_int]
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
    (args' := [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx), .int .w64 g.groupAddr,
      .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)), .int .w64 (BitVec.ofNat 64 pg.sc),
      .int .w64 g.metaAddr, .int .w64 ctxPage])
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
        rw [hsc_ubfx]; exact hsc_gt47_f)
    (by dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        rw [hsc_ubfx]) ?_)
  -- blk 61 (+0x3b8): load `u = size_classes[pg.sc]`, verify `pidx * u ≤ off16`
  have haddr_sc : BitVec.signExtend 64 (BitVec.ofNat 32 pg.sc) <<< 1 = BitVec.ofNat 64 (2 * pg.sc) :=
    (by decide : ∀ k : Fin 48,
      BitVec.signExtend 64 (BitVec.ofNat 32 k.val) <<< 1 = BitVec.ofNat 64 (2 * k.val)) ⟨pg.sc, hpg_sc48⟩
  have hw4_t32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)) = BitVec.ofNat 32 off16 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend, Nat.mod_eq_of_lt hoff16_lt, Nat.mod_eq_of_lt (show off16 < 2 ^ 32 by omega)]
  have hu_t32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 u)) = BitVec.ofNat 32 u := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend, Nat.mod_eq_of_lt (show u < 2 ^ 16 by omega), Nat.mod_eq_of_lt (show u < 2 ^ 32 by omega)]
  have hpidx_t32 : BitVec.truncate 32 (BitVec.ofNat 64 pidx) = BitVec.ofNat 32 pidx := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, Nat.mod_eq_of_lt (show pidx < 2 ^ 32 by omega)]
  have hw5_mul : 0#32 + BitVec.truncate 32 (BitVec.ofNat 64 pidx) *
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 u)) = BitVec.ofNat 32 (pidx * u) := by
    rw [BitVec.zero_add, hpidx_t32, hu_t32]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (show pidx < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show u < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show pidx * u < 2 ^ 32 by omega)]
  have htz_mul : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (pidx * u))) = BitVec.ofNat 32 (pidx * u) := by
    apply BitVec.eq_of_toNat_eq; simp
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks3[3] rfl _ ?_
  nf_pure
  nf_pull (ptsToU16 (scAddr + BitVec.ofNat 64 (2 * pg.sc)) _ _)
  refine ShallowHelpers.wpOps_load_u16_erased (addr := scAddr + BitVec.ofNat 64 (2 * pg.sc))
    (by simp [envGet, hsym2, haddr_sc]) ?_
  refine wpOps_nfSkipPure _ _ ?_
  dsimp only [nfSkipPure, evalCorePureOp, envGetList, envGet, argAt, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool,
    evalBinOp, evalCmpPred, evalOvfPred, W.bits]
  simp only [Val.asInt_int]
  have hlt1_f :
      ((BitVec.ofNat 32 off16 - BitVec.ofNat 32 (pidx * u)).slt 0#32 !=
        decide ((BitVec.ofNat 32 off16).toInt - (BitVec.ofNat 32 (pidx * u)).toInt < -↑(2 ^ (32 - 1)) ∨
          ↑(2 ^ (32 - 1)) ≤ (BitVec.ofNat 32 off16).toInt - (BitVec.ofNat 32 (pidx * u)).toInt)) = false := by
    rw [sub32_signed_lt_iff (by omega) (by omega)]; exact decide_eq_false (by omega)
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
    (args' := [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx),
      .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 u)), .int .w64 g.groupAddr,
      .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)),
      .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (pidx * u))),
      .int .w64 g.metaAddr, .int .w64 ctxPage])
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
        rw [hw4_t32, hw5_mul, htz_mul]; exact hlt1_f)
    (by dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        rw [hw5_mul]) ?_)
  -- blk 62 (+0x3d0): verify `off16 < (pidx + 1) * u`
  have hw2_add : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 u)) +
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (pidx * u))) =
      BitVec.ofNat 32 ((pidx + 1) * u) := by
    rw [hu_t32, htz_mul]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, Nat.add_one_mul, Nat.add_comm (pidx * u) u]
    simp [Nat.mod_eq_of_lt (show u < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show pidx * u < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show u + pidx * u < 2 ^ 32 by omega)]
  have htz_add : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((pidx + 1) * u))) =
      BitVec.ofNat 32 ((pidx + 1) * u) := by
    apply BitVec.eq_of_toNat_eq; simp
  have hge2_f :
      (!((BitVec.ofNat 32 off16 - BitVec.ofNat 32 ((pidx + 1) * u)).slt 0#32 !=
        decide ((BitVec.ofNat 32 off16).toInt - (BitVec.ofNat 32 ((pidx + 1) * u)).toInt < -↑(2 ^ (32 - 1)) ∨
          ↑(2 ^ (32 - 1)) ≤ (BitVec.ofNat 32 off16).toInt - (BitVec.ofNat 32 ((pidx + 1) * u)).toInt))) = false := by
    rw [sub32_signed_lt_iff (by omega) (by omega), decide_eq_true (by omega)]; rfl
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks3[4] rfl _ ?_
  refine wpOps_nfSkipPure _ _ ?_
  simp only [V4.nfFnBlocks3, V4.nontrivialFreeFn, List.getElem_drop, Nat.reduceAdd,
    List.getElem_cons_zero, List.getElem_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  dsimp only [nfSkipPure, evalCorePureOp, envGetList, envGet, argAt, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool,
    evalBinOp, evalCmpPred, evalOvfPred, W.bits]
  simp only [Val.asInt_int]
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
    (args' := [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx), .int .w64 g.groupAddr,
      .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)), .int .w64 g.metaAddr, .int .w64 ctxPage])
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
        rw [hw4_t32, hw2_add, htz_add]; exact hge2_f) rfl ?_)
  -- Recombine `ptsToU64 (pg.metaAddr + 32#64) .full pgFlags` and drop `.rodata` duplicate:
  have hreasm_63 :
      (ptsToU16 (scAddr + BitVec.ofNat 64 (2 * pg.sc)) .discarded (BitVec.ofNat 16 u) ∗
        ptsToU16 (pg.metaAddr + 32#64) .full (BitVec.truncate 16 pgFlags) ∗
        ptsToU64 ma_pg.base .full stMid.secret ∗ ptsToU64 ctxAddr .full stMid.secret ∗
        RODataAtomLoaded malloc_size_classesAtom pl ∗ AmRest ∗
        ptsTo ((pg.metaAddr + 32#64) + 2#64) .full ((leBytes64 pgFlags).drop 2) ∗ PgRest ∗
        sepList (groupSepAt vg) (Pure.eraseAt stMid.groups hctx.pPosMid) ∗ F) ⊢
      (ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗
        (RODataAtomLoaded malloc_size_classesAtom pl ∗
          allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
          PgRest ∗ sepList (groupSepAt vg) (Pure.eraseAt stMid.groups hctx.pPosMid) ∗ F)) := by
    refine Entails.trans (Q := ptsToU16 (scAddr + BitVec.ofNat 64 (2 * pg.sc)) .discarded (BitVec.ofNat 16 u) ∗
        (ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗
          (RODataAtomLoaded malloc_size_classesAtom pl ∗
            allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
            PgRest ∗ sepList (groupSepAt vg) (Pure.eraseAt stMid.groups hctx.pPosMid) ∗ F)))
      ?_ (sepConj_elim_right _ _)
    rw [hpg_fl16, ham_sp]; sep_perm
  refine Entails.trans hreasm_63 ?_
  -- blk 63 (+0x3dc): load `pgFlags`, check `mapPages == 0`
  have hmp_lim_pg : pg.mapPages * 4096 < 2 ^ 64 := by
    by_cases hmp0 : pg.mapPages = 0
    · rw [hmp0]; decide
    · have hlim_mp : pg.mapPages * 4096 ≤ USER_VA_LIMIT := (hmp_fn (Nat.pos_of_ne_zero hmp0)).2
      omega
  have hpg_hi52 : pgFlags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (pg.mapPages * 4096) :=
    packMetaFlags_mask_hi52 pg.lastIdx pg.freeable pg.sc pg.mapPages hmp_lim_pg
  have hfinish_65 :
      (ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗
        (RODataAtomLoaded malloc_size_classesAtom pl ∗
          allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
          PgRest ∗ sepList (groupSepAt vg) (Pure.eraseAt stMid.groups hctx.pPosMid) ∗ F)) ⊢
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
        sepList (groupSepAt vg) stMid.groups ∗ F) := by
    rw [hsp_pg, show stMid.groups[hctx.pPosMid]'hctx.hpMid = pg from rfl, hpg_fl_sep]; sep_perm
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks3[5] rfl _ ?_
  nf_pure
  refine ShallowHelpers.wpOps_load_u64_erased (addr := pg.metaAddr + 32#64) rfl ?_
  nf_pure
  by_cases hmp0 : pg.mapPages = 0
  · refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
      (args' := [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx), .int .w64 g.groupAddr,
        .int .w64 g.metaAddr, .int .w64 ctxPage])
      (by simp [envGet, Val.asBool, hpg_hi52, hmp0]) rfl ?_)
    exact Entails.trans hfinish_65 hcont
  · have hmp_pos : 0 < pg.mapPages := Nat.pos_of_ne_zero hmp0
    have hnz_mp : (pgFlags &&& 0xfffffffffffff000#64 == 0#64) = false := by
      rw [hpg_hi52]; apply beq_false_of_ne; intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp_lim_pg] at ht; change pg.mapPages * 4096 = 0 at ht; omega
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx), .int .w64 pgFlags,
        .int .w64 g.groupAddr, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)),
        .int .w64 g.metaAddr, .int .w64 ctxPage])
      (by simp [envGet, Val.asBool, hnz_mp]) rfl ?_)
    -- blk 64 (+0x3e8): verify `off16 ≤ pg.mapPages * 256 - 1`
    obtain ⟨hoff_le_mp, hmp_lim_u⟩ := hmp_fn hmp_pos
    change off16 ≤ pg.mapPages * 256 - 1 at hoff_le_mp
    change pg.mapPages * 4096 ≤ USER_VA_LIMIT at hmp_lim_u
    have hx2_mp : ((pgFlags &&& 0xfffffffffffff000#64) >>> 4) - 1#64 =
        BitVec.ofNat 64 (pg.mapPages * 256 - 1) := by
      rw [hpg_hi52]; apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.ofNat 64 (pg.mapPages * 4096) >>> 4).toNat = pg.mapPages * 256 := by
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : pg.mapPages * 4096 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
        omega
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; simp; omega), h1]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pg.mapPages * 256 - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
    have hoff_sx : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16))) =
        BitVec.ofNat 64 off16 := by
      rw [hw4_t32]
      have hb31 : (BitVec.ofNat 32 off16).msb = false := by
        rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show off16 < 2 ^ 32 by omega)]
        omega
      rw [BitVec.signExtend_eq_setWidth_of_msb_false hb31]
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (show off16 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show off16 < 2 ^ 64 by omega)]
    have huge_t : (BitVec.ofNat 64 off16).ule (BitVec.ofNat 64 (pg.mapPages * 256 - 1)) = true := by
      rw [BitVec.ule_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pg.mapPages * 256 - 1 < 2 ^ 64)]
      exact decide_eq_true hoff_le_mp
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks3[6] rfl _ ?_
    refine wpOps_nfSkipPure _ _ ?_
    simp only [V4.nfFnBlocks3, V4.nontrivialFreeFn, List.getElem_drop, Nat.reduceAdd,
      List.getElem_cons_zero, List.getElem_cons_succ,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    dsimp only [nfSkipPure, evalCorePureOp, envGetList, envGet, argAt, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool,
      evalBinOp, evalCmpPred, evalOvfPred, W.bits]
    simp only [Val.asInt_int]
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx), .int .w64 g.groupAddr,
        .int .w64 g.metaAddr, .int .w64 ctxPage])
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
          rw [show ((pgFlags &&& 0xfffffffffffff000#64) >>> ((4#64).toNat % 64)) - 1#64 =
            BitVec.ofNat 64 (pg.mapPages * 256 - 1) from hx2_mp, hoff_sx, huge_t]; rfl) rfl ?_)
    exact Entails.trans hfinish_65 hcont

/-! ## 3. Spatial Collapse, Self-Recursive Call & `free_meta` Push (`nf_v4_nested_blk49`) -/

/-- V4 cut-point `blk 49` (`+0x304 -> blk 65 -> self-call -> blk 34 -> blk 78`):
    collapses an all-free nested child group back into its parent's slot, invokes the
    self-recursive `V4CallSpec` in `envCtx.calls V4.nfSelfSym ccId2_2`, and pushes `g.metaAddr`
    onto `freeMetaRing`. -/
theorem nf_v4_nested_blk49 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st0 stMid : Pure.MallocngState} {g : Pure.GroupDesc}
    {physBudget slotsBudget : Nat}
    (_hpl : MallocngPlacement pl) (henv : NfEnvOk pl envCtx)
    (hctx : NestedCollapseCtx st0 stMid g)
    (hself : ∀ (stRec : Pure.MallocngState) (pPos pidx : Nat) (hvacRec : Pure.VacatedSlotState stRec pPos pidx),
      g.sc < (stRec.groups[pPos]'hvacRec.1).sc →
      (stRec.groups[pPos]'hvacRec.1).sc < 48 →
      envCtx.calls V4.nfSelfSym ccId2_2
        (nfSelfV4Spec vg pl stRec pPos pidx hvacRec physBudget slotsBudget)) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
      allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
      sepList (groupSepAt vg) stMid.groups) ⊢
    nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st0 g physBudget slotsBudget) 49
      [.int .w64 g.metaAddr] := by
  let gZero : Pure.GroupDesc := { g with prevMeta := 0#64, nextMeta := 0#64 }
  let pg := stMid.groups[hctx.pPosMid]'hctx.hpMid
  let pidx := hctx.pidx
  let poff := hctx.poff
  let baseOff := pidx * (pg.stride / 16)
  let phdr3 := nestedVacatedHdr3 pidx baseOff poff
  let pg' : Pure.GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
  let stNext : Pure.MallocngState := { stMid with groups := stMid.groups.set hctx.pPosMid pg' }
  obtain ⟨hvacNext, ⟨hpNext, hmeta_next, hsc_next⟩,
    hpool_next, huac_next, hngid_next, hamc_next, hglen_next, hfmr_next, hsub_next,
    htbl_next, hma_next, hphys_next, _, _, _⟩ := hctx.hcollapse phdr3
  obtain ⟨ma_g, hma_g0, k_g, hk_g, hgm_eq⟩ := hctx.hma_g
  -- Step `blk 49 .. blk 59 .. blk 65`:
  refine Entails.trans (Q := groupSepAt vg gZero ∗ sepList (groupSepAt vg) stMid.groups ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ allocMetaStateSepAt vg pl stMid physBudget slotsBudget))
    (by sep_perm) ?_
  refine nf_v4_nested_get_meta_blk49 hctx ?_
  refine Entails.trans (Q := RODataAtomLoaded malloc_size_classesAtom pl ∗
      allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
      sepList (groupSepAt vg) stMid.groups ∗ groupSepAt vg gZero)
    (by sep_perm) ?_
  refine nf_v4_nested_get_meta_blk59 henv hctx ?_
  -- Drop `RODataAtomLoaded`, split `groupSepAt vg gZero` at `g.groupAddr`:
  have hgZero_hdr : groupSepAt vg gZero =
      (ptsToU64 g.groupAddr .full g.metaAddr ∗
       (groupMetaOnlySep gZero ∗
        (∃ₛ activeByte : BitVec 8,
          ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
        ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g)) := by
    rw [groupSepAt_eq_parts gZero]; unfold groupHdrOnlySep; dsimp only [gZero]
    have hsl_eq : sepList (slotSep gZero) gZero.slots.zipIdx = sepList (slotSep g) g.slots.zipIdx := rfl
    have htl_eq : groupTailSepAt vg gZero = groupTailSepAt vg g := rfl
    rw [hsl_eq, htl_eq]; sep_perm
  refine Entails.trans (sepConj_elim_right (RODataAtomLoaded malloc_size_classesAtom pl) _) ?_
  rw [hgZero_hdr]
  -- blk 65 (+0x3fc): zero `[g.groupAddr]`, collapse nested group via `|==>`, call self -> blk 34
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks3[7] rfl _ ?_
  nf_pure
  nf_pull (ptsToU64 g.groupAddr _ _)
  refine ShallowHelpers.wpOps_store_u64_erased (addr := g.groupAddr) (newV := 0#64) rfl rfl ?_
  -- Prepare `collapseAllFreeNestedGroup_sep` for `nfSelfV4Spec.pre`:
  obtain ⟨hsp_pg, hset_pg⟩ := sepList_pos_split (groupSepAt vg) stMid.groups hctx.hpMid pg'
  have hpg_64 : pg.stride ≤ 2 ^ 64 := by
    have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hlim_pg : pg.groupAddr.toNat + 12 + (pg.lastIdx + 1) * pg.stride ≤ USER_VA_LIMIT := hctx.hpg_g_lim
    have : pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hcollapse_sep :
      (ptsToU64 g.groupAddr .full 0#64 ∗
       ((∃ₛ activeByte : BitVec 8,
          ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
        ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g) ∗
       sepList (groupSepAt vg) stMid.groups) ⊢
      |==> sepList (groupSepAt vg) stNext.groups := by
    rw [hsp_pg, show stMid.groups[hctx.pPosMid]'hctx.hpMid = pg from rfl,
        groupSepAt_extract_slot pg pidx hctx.hpidx, hctx.hpg_slot]
    rw [show slotSep pg (.nestedGroup g.groupId g.nestedBytes poff, pidx) =
          (nestedSlotPrefixSep (pg.slotAddr pidx) pidx baseOff poff ∗
           activeSlotSuffixSep (pg.slotAddr pidx + BitVec.ofNat 64 (16 * poff + g.nestedBytes))
             (pg.slotEndAddr pidx) ((pg.stride - 4) - (16 * poff + g.nestedBytes))) from rfl,
        nestedSlotPrefixSep_expose_hdr (pg.slotAddr pidx) pidx baseOff poff, ← hctx.hcaddr]
    have hupd := collapseAllFreeNestedGroup_sep (vg := vg) g pg 0#64 pidx poff hctx.hmap0
      hctx.hnb_fit hctx.hg_s4 hctx.hg_s_len hctx.hg_free hctx.hpfit hpg_64 hctx.hcaddr
    refine Entails.trans (by sep_perm : _ ⊢ _ ∗
      (groupMetaOnlySep pg ∗ groupHdrOnlySep pg ∗
       sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pidx) ∗ groupTailSepAt vg pg ∗
       sepList (groupSepAt vg) (Pure.eraseAt stMid.groups hctx.pPosMid)))
      (Entails.trans (bupd_left_u hupd) (bupd_mono ?_))
    have hrep := groupSepAt_replace_slot (vg := vg) pg pidx hctx.hpidx (.free (some phdr3))
    dsimp only [stNext, pg'] at hset_pg ⊢
    rw [← hset_pg, ← hrep]
    sep_perm
  have ham_next : allocMetaStateSepAt vg pl stMid physBudget slotsBudget =
      allocMetaStateSepAt vg pl stNext physBudget slotsBudget :=
    allocMetaStateSepAt_set_group pl stMid hctx.pPosMid pg' hctx.hpMid rfl rfl physBudget slotsBudget
  have hgNext_eq : stNext.groups[hctx.pPosMid]'hvacNext.1 = stNext.groups[hctx.pPosMid]'hpNext := rfl
  have hcall_self := hself stNext hctx.pPosMid pidx hvacNext
    (by rw [hgNext_eq, hsc_next]; exact hctx.hsc_lt_pg)
    (by rw [hgNext_eq, hsc_next]; exact hctx.hpg_sc48)
  -- Invoke `wpOps_call_erased_2` with `nfSelfV4Spec`:
  let gNext := stNext.groups[hctx.pPosMid]'hvacNext.1
  let postBody : BitVec 64 → BitVec 64 → SepProp := fun r0 r1 =>
    ∃ₛ (stOut : Pure.MallocngState) (unmapPages : Nat),
      ⌜Pure.MallocngStateInv stOut ∧
        (∀ k, Pure.PoolStructInvWithInFlight stNext k → Pure.PoolStructInvWithInFlight stOut k) ∧
        stOut.allocTable = stNext.allocTable ∧ stOut.metaAreas = stNext.metaAreas ∧
        Pure.slottedUserAllocCount stOut = Pure.slottedUserAllocCount stNext ∧
        Pure.mmap63UserAllocCount stOut = Pure.mmap63UserAllocCount stNext ∧
        (∀ gidLo, Pure.slottedUserAllocCountAfter stOut gidLo = Pure.slottedUserAllocCountAfter stNext gidLo) ∧
        stOut.nextGroupId = stNext.nextGroupId ∧ stOut.availMetaCount = stNext.availMetaCount ∧
        stOut.groups.length + stOut.freeMetaRing.length = stNext.groups.length + stNext.freeMetaRing.length ∧
        (∀ gx ∈ stOut.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
        GroupsSubPreserved stOut.groups stNext.groups ∧
        (stOut.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 = (stNext.groups.map Pure.GroupDesc.physBytes).sum ∧
        (0 < unmapPages → ∃ gx ∈ stNext.groups, 0 < gx.mapPages ∧ unmapPages = gx.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ gx.groupId)⌝ ∗
      nontrivialFreeUnmapPayloadAt vg unmapPages r0 r1 ∗
      allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗
      sepList (groupSepAt vg) stOut.groups
  refine Entails.trans ?_
    (ShallowHelpers.wpOps_cons_call_2_erased (P := groupMetaOnlySep gZero) (QPost := postBody) hcall_self ?_ ?_ ?_)
  · -- `hPre`: pack `nfSelfV4Spec.pre` + frame `groupMetaOnlySep gZero`
    unfold nfSelfV4Spec; dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    have hargs_eq : [Val.int W.w64 pg.metaAddr, Val.int W.w64 (BitVec.ofNat 64 pidx)] =
        [Val.int W.w64 (stNext.groups[hctx.pPosMid]'hvacNext.1).metaAddr, Val.int W.w64 (BitVec.ofNat 64 pidx)] := by
      rw [hgNext_eq, hmeta_next]
    refine Entails.trans (Q := (|==> (allocMetaStateSepAt vg pl stNext physBudget slotsBudget ∗
        sepList (groupSepAt vg) stNext.groups)) ∗ groupMetaOnlySep gZero) ?_ ?_
    · rw [ham_next]
      refine Entails.trans (Q := ((ptsToU64 g.groupAddr .full 0#64 ∗
          ((∃ₛ activeByte : BitVec 8,
             ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
             ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
           ptsToUninit (g.groupAddr + 9#64) 3 ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g) ∗
          sepList (groupSepAt vg) stMid.groups) ∗
          allocMetaStateSepAt vg pl stNext physBudget slotsBudget) ∗ groupMetaOnlySep gZero)
        (by sep_perm) ?_
      refine sepConj_mono ?_ (Entails.refl _)
      exact Entails.trans (bupd_left_u hcollapse_sep) (bupd_mono (by sep_perm))
    · exact sepConj_mono (pure_sepConj_intro_left hargs_eq (Entails.refl _)) (Entails.refl _)
  · -- `hPost`: extract `[.int .w64 r0, .int .w64 r1]` from `nfV4RecPostAt`
    intro r0 r1; unfold nfSelfV4Spec nfV4RecPostAt; dsimp only
    refine sepExists_elim fun x0 => sepExists_elim fun x1 => sepExists_elim fun stOut =>
      sepExists_elim fun unmapPages => pure_sepConj_elim_left fun hp => ?_
    obtain ⟨hrets, hinvO, hpoolO, htblO, hmaO, hslO, hm63O, hslaO, hngidO, hamcO, hlenO,
      hlast0O, hsubO, hphysO, _, _, _, heraseO⟩ := hp
    have ⟨hx0, hx1⟩ : x0 = r0 ∧ x1 = r1 := by cases hrets; exact ⟨rfl, rfl⟩
    subst hx0; subst hx1
    dsimp only [postBody]
    refine Entails.trans ?_ (sepExists_intro _ stOut)
    refine Entails.trans ?_ (sepExists_intro _ unmapPages)
    exact pure_sepConj_intro_left
      ⟨hinvO, hpoolO, htblO, hmaO, hslO, hm63O, hslaO, hngidO, hamcO, hlenO, hlast0O, hsubO, hphysO, heraseO⟩
      (Entails.refl _)
  · -- `hPostOther`: contradiction if `rets` is not 2 `w64` ints
    intro rets hne; unfold nfSelfV4Spec nfV4RecPostAt; dsimp only
    refine sepExists_elim fun x0 => sepExists_elim fun x1 => sepExists_elim fun _ =>
      sepExists_elim fun _ => pure_sepConj_elim_left fun hp => ?_
    exact absurd hp.1 (hne x0 x1)
  · -- Continuation after recursive call: `br 34 [r0, r1, g.metaAddr, ctxPage]` -> `nf_v4_push_meta_blk34`
    intro r0 r1
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_br_eq
      (args' := [.int .w64 r0, .int .w64 r1, .int .w64 g.metaAddr,
        .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)]) rfl ?_)
    dsimp only [postBody]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun stOut => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun unmapPages => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hinvOut, hpoolOut, htblOut, hmaOut,
      hslOut, hm63Out, hslaOut, hngidOut, hamcOut, hlenOut, hlast0Out, hsubOut, hphysOut, heraseOut⟩ => ?_
    have hnot_free_ent :
        (nontrivialFreeUnmapPayloadAt vg unmapPages r0 r1 ∗
          allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗
          sepList (groupSepAt vg) stOut.groups ∗ groupMetaOnlySep gZero) ⊢
        ⌜gZero.metaAddr ∉ stOut.freeMetaRing⌝ :=
      Entails.trans (by sep_perm : _ ⊢ (groupMetaOnlySep gZero ∗ allocMetaStateSepAt vg pl stOut physBudget slotsBudget) ∗ _)
        (Entails.trans (sepConj_elim_left _ _) (groupMetaOnlySep_not_mem_freeMetaRing gZero pl stOut physBudget slotsBudget))
    have hnot_grp_ent :
        (nontrivialFreeUnmapPayloadAt vg unmapPages r0 r1 ∗
          allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗
          sepList (groupSepAt vg) stOut.groups ∗ groupMetaOnlySep gZero) ⊢
        ⌜gZero.metaAddr ∉ stOut.groups.map Pure.GroupDesc.metaAddr⌝ :=
      Entails.trans (by sep_perm : _ ⊢ (groupMetaOnlySep gZero ∗ sepList (groupSepAt vg) stOut.groups) ∗ _)
        (Entails.trans (sepConj_elim_left _ _) (groupMetaOnlySep_not_mem_groups gZero stOut.groups))
    rw [sepConj_assoc, sepConj_assoc]
    refine Entails.trans (extract_pers hnot_free_ent) (pure_sepConj_elim_left fun hnot_free => ?_)
    refine Entails.trans (extract_pers hnot_grp_ent) (pure_sepConj_elim_left fun hnot_grp => ?_)
    have hma_stOut : stOut.metaAreas = st0.metaAreas := hmaOut.trans hma_next
    have hinitOut : stOut.initDone = 1 := initDone_eq_one_of_metaArea hinvOut (hma_stOut.symm ▸ hma_g0)
    have hma_gOut : ∃ ma ∈ stOut.metaAreas, ∃ k < ma.carvedSlots,
        gZero.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k) :=
      ⟨ma_g, hma_stOut.symm ▸ hma_g0, k_g, hk_g, hgm_eq⟩
    refine Entails.trans (Q := groupMetaOnlySep gZero ∗ allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗
        sepList (groupSepAt vg) stOut.groups ∗ nontrivialFreeUnmapPayloadAt vg unmapPages r0 r1)
      (by sep_perm) ?_
    refine nf_v4_push_meta_blk34 (vg := vg) (g := gZero)
      (F := nontrivialFreeUnmapPayloadAt vg unmapPages r0 r1)
      henv hinvOut hinitOut hctx.hm_ne hma_gOut hnot_free hnot_grp
      fun hinvEnd htblEnd hmaEnd hphysEnd => ?_
    let stEnd := Pure.pushFreeMetaState stOut gZero.metaAddr
    have hpoolEnd : ∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight stEnd k := fun k hp0 =>
      (Pure.PoolStructInvWithInFlight_returnFreeMeta gZero.metaAddr (hpoolOut (k + 1) (hpool_next k hp0))).1
    have huacEnd : UserAllocCountsEq stEnd st0 :=
      UserAllocCountsEq.trans (UserAllocCountsEq_of_groups_eq rfl)
        (UserAllocCountsEq.trans ⟨hslOut, hm63Out, hslaOut⟩ huac_next)
    have hmetaCntEnd : stEnd.nextGroupId = st0.nextGroupId ∧ stEnd.availMetaCount = st0.availMetaCount ∧
        stEnd.groups.length + stEnd.freeMetaRing.length = st0.groups.length + st0.freeMetaRing.length :=
      ⟨hngidOut.trans hngid_next, hamcOut.trans hamc_next, by
        change stNext.groups.length + 1 = st0.groups.length at hglen_next
        change stNext.freeMetaRing = st0.freeMetaRing at hfmr_next
        have hfmr_len : stNext.freeMetaRing.length = st0.freeMetaRing.length := congrArg List.length hfmr_next
        dsimp only [stEnd, Pure.pushFreeMetaState]
        rw [List.length_append, List.length_singleton]; omega⟩
    have hsubEnd : GroupsSubPreserved stEnd.groups st0.groups :=
      GroupsSubPreserved.trans hsubOut hsub_next
    have heraseEnd : 0 < unmapPages → ∃ gx ∈ st0.groups, 0 < gx.mapPages ∧ unmapPages = gx.mapPages ∧
        ∀ g' ∈ stEnd.groups, g'.groupId ≠ gx.groupId := fun hup => by
      obtain ⟨gx, hgx_m, hgx_mp, hup_eq, hnot_out⟩ := heraseOut hup
      obtain ⟨gOrig, hgOrig_m, hp⟩ := hsub_next gx hgx_m
      exact ⟨gOrig, hgOrig_m, hp.2.2.2.1 ▸ hgx_mp, hup_eq.trans hp.2.2.2.1,
        fun g' hg' => hp.1 ▸ hnot_out g' hg'⟩
    refine Entails.trans (Q := nontrivialFreeUnmapPayloadAt vg unmapPages r0 r1 ∗
        allocMetaStateSepAt vg pl stEnd physBudget slotsBudget ∗ sepList (groupSepAt vg) stEnd.groups ∗ emp)
      (by dsimp only [stEnd, Pure.pushFreeMetaState]; sep_perm) ?_
    exact nfV4RecPostAt_intro hinvEnd hpoolEnd ((htblEnd.trans htblOut).trans htbl_next) (hmaEnd.trans hma_stOut)
      huacEnd hmetaCntEnd (pushFreeMetaState_last0_sc hlast0Out) hsubEnd
      (by rw [hphysEnd, hphysOut]; exact hphys_next)
      (fun hm => absurd hm (by have := hctx.hsc48; unfold Pure.MMAP_SC; omega))
      (fun h => absurd h.2.2.1 (by rw [hctx.hmap0]; omega))
      (fun _ h => absurd h.2.2.1 (by rw [hctx.hmap0]; omega))
      heraseEnd

end VerifiedLibraries.Mallocng

end

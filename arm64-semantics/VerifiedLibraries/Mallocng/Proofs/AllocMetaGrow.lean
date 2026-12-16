/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMetaMmap

import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Slow-Path `SYS_brk` Growth & Dispatcher (`AllocMetaGrow`)

Verifies the upper slow-path V4 blocks of `allocMetaV4L2` (`__malloc_alloc_meta`):
1. Blocks 20, 21 (`0x1a8`, `0x1dc`): queries `SYS_brk(0)`, aligns up to `4096`, grows `brk`
   by `8192`, converts the lower `4096`B page into a `PROT_NONE` guard page via `MAP_FIXED`
   `__mmap`, and chains into Block 22 (or Block 17 on `SYS_brk` collision).
2. Block 16 (`0x118`): extends `brk` by `4096`B via `SYS_brk` and chains into Block 22 (or
   Block 17 on collision).
3. Blocks 13, 14, 15 (`0xe4`, `0x108`, `0x114`): reads `__libc.page_size = 4096` and dispatches
   across `avail_meta_areas != 0` (Block 32), `ctx.brk == -1` (Block 18), `ctx.brk == 0`
   (Block 20), or `ctx.brk > 0` (Block 16).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4

local macro "v4_pures" : tactic =>
  `(tactic| (wp_erased_pure; try v4_eval))

local macro "v4_condBr" : tactic =>
  `(tactic| (apply Tactics.wpOps_nil_erased (A := arm64V4Arch); apply wpTerm_condBr_erased (A := arm64V4Arch); v4_eval))

/-! ## 1. Alignment Helpers -/

private theorem pageAlignUp_of_aligned {a : Nat} (ha : a % 4096 = 0) :
    Arm64.pageAlignUp a = a := by
  unfold Arm64.pageAlignUp
  change ((a + 4095) / 4096) * 4096 = a
  omega

private theorem pageAlignUp_add_aligned {a b : Nat} (ha : a % 4096 = 0) (hb : b % 4096 = 0) :
    Arm64.pageAlignUp (a + b) = a + b :=
  pageAlignUp_of_aligned (by omega)

private theorem ult_false_of_le {a b : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    a.ult b = false := by
  unfold BitVec.ult; exact decide_eq_false (by omega)

/-! ## 2. V4 Blocks 20, 21 (`0x1a8`, `0x1dc`): Initial `SYS_brk` + Guard `mmap` -/

/-- Block 20 (`0x1a8`) & Block 21 (`0x1dc`): initial `SYS_brk(0)` query, `4096`-byte alignment,
    `SYS_brk(+8192)`, and `MAP_FIXED` `PROT_NONE` guard page `__mmap`. -/
theorem allocMetaV4_blk20
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hctx0 : st.ctxBrk = 0#64)
    (hphys_ge : 16384 ≤ physBudget)
    (hslots_ge : 4 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget false ab
    (effErased ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
      allocMetaSlowFrameSep ctxAddr st ∗
      allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
        st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk 0#64 ∗
      brkOwn st.brkStart st.brkCur ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      physMem physBudget ∗
      vaSlotsAt vg slotsBudget ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 20
        [.int .w64 ctxAddr, .int .w64 0#64, .int .w64 0x1000#64, .int .w64 ctxPage, .int .w64 0x1000#64] := by
  intro ctxAddr ctxPage post
  have hbrk_min : Pure.PURE_MMAP_MIN_ADDR ≤ st.brkStart.toNat := hinv.2.2.2.2.2.2.2.2.2.2.2.1
  have hbrk_lim40 : st.brkStart.toNat + 2 ^ 40 ≤ Pure.PURE_USER_VA_LIMIT :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hareas_nil, hav0, hcur_eq_start⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hctx0
  have hpow40 : (12288 : Nat) ≤ 2 ^ 40 := by decide
  have hpow64 : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
  obtain ⟨hal_bv, hal_pg, hal_ge, hal_le⟩ := Pure.brk_alignUp4096_bv (x0 := st.brkStart) (by omega)
  let aligned := Arm64.pageAlignUp st.brkStart.toNat
  have hal_pg' : aligned % 4096 = 0 := hal_pg
  have hal_ge' : st.brkStart.toNat ≤ aligned := hal_ge
  have hal_le' : aligned ≤ st.brkStart.toNat + 4095 := hal_le
  let alBv := BitVec.ofNat 64 aligned
  let newBrk := alBv + 8192#64
  have hal_nat : alBv.toNat = aligned := by
    dsimp only [alBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnew_nat : newBrk.toNat = aligned + 8192 := by
    dsimp only [newBrk]; rw [BitVec.toNat_add, hal_nat]
    change (aligned + 8192) % 2 ^ 64 = aligned + 8192; exact Nat.mod_eq_of_lt (by omega)
  have hnew_pg : Arm64.pageAlignUp newBrk.toNat = aligned + 8192 := by
    rw [hnew_nat]; exact pageAlignUp_add_aligned hal_pg (by decide)
  have hgrow_eq : Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkStart.toNat = 8192 := by
    rw [hnew_pg]; change (aligned + 8192) - aligned = 8192; omega
  have hphys_split :
      physMem physBudget =
        (physMem (Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkStart.toNat) ∗
          physMem (physBudget - 8192)) := by
    rw [hgrow_eq]
    have heq : physBudget = 8192 + (physBudget - 8192) := by omega
    conv => lhs; rw [heq]
    exact physMem_add 8192 (physBudget - 8192)
  have hslots_split : vaSlotsAt vg slotsBudget = (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget - 2)) := by
    have heq : slotsBudget = 2 + (slotsBudget - 2) := by omega
    conv => lhs; rw [heq]
    exact vaSlotsAt_add vg 2 (slotsBudget - 2)
  rw [hcur_eq_start, allocMetaSlowCtxMutSep_def, hphys_split, hslots_split]
  wp_erased_enter
  -- ops 0..1: nr=0xd6, x0=0
  v4_pures
  -- op 2: SYS_BRK(0) query
  refine Entails.trans (Q := effErased ∗ brkOwn st.brkStart st.brkStart ∗ _) (by sep_perm) ?_
  refine wpOps_syscall_brk_query (reqBrk := 0#64) (brkStart := st.brkStart) (curBrk := st.brkStart)
    rfl rfl (Or.inl rfl) ?_
  -- ops 3..10: align brkStart up to 4096 -> alBv, ctxAddr + 0x398
  v4_pures
  have h4095 : (0x1000#64 : BitVec 64) - 1#64 = 4095#64 := rfl
  have hal_rw : ((0#64 - st.brkStart &&& 4095#64) + st.brkStart) = alBv := by
    rw [BitVec.zero_sub]; exact hal_bv
  try rw [h4095]
  rw [hal_rw]
  -- op 11: store alBv to [ctxAddr + 0x398]
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x398#64) .full 0#64 ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x398#64) (newV := alBv) rfl rfl ?_
  -- ops 12..14: alBv + (0x1000 <<< 1) = newBrk
  v4_pures
  have hshl1 : (0x1000#64 : BitVec 64) <<< 1 = 8192#64 := rfl
  try rw [hshl1]
  have hnew_ne0 : newBrk ≠ 0#64 := by
    intro hz
    have hzn : newBrk.toNat = 0 := by rw [hz]; rfl
    omega
  have hnew_ult : newBrk.ult st.brkStart = false := ult_false_of_le (by omega)
  have hnosh : Arm64.pageAlignUp st.brkStart.toNat ≤ Arm64.pageAlignUp newBrk.toNat := by
    rw [hnew_pg]; change aligned ≤ aligned + 8192; omega
  have hgrow_slot : Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkStart.toNat ≤ vg.slotBytes := by
    rw [hgrow_eq]; cases vg <;> decide
  -- op 15: SYS_BRK(newBrk)
  refine Entails.trans
    (Q := effErased ∗ brkOwn st.brkStart st.brkStart ∗
      physMem (Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkStart.toNat) ∗
      vaSlotsAt vg 2 ∗ _) (by sep_perm) ?_
  refine wpOps_syscall_brk_at vg (reqBrk := newBrk) (brkStart := st.brkStart) (curBrk := st.brkStart)
    rfl rfl hnew_ne0 hnew_ult hnosh hgrow_slot ?_ ?_
  · -- `SYS_brk` SUCCEEDED (`ret = newBrk`) -> Block 21 -> Block 22
    dsimp only; rw [hgrow_eq]
    v4_pures; v4_condBr
    change _ ⊢ if (newBrk != newBrk) = true then _ else _
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 21 (`0x1dc`)
    wp_erased_enter
    v4_pures
    refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x398#64) .full alBv ∗ _) (by sep_perm) ?_
    refine wpOps_load_u64_erased (addr := ctxAddr + 0x398#64) rfl ?_
    v4_pures; try rw [BitVec.zero_or]
    let p := alBv + 0x1000#64
    have hp_sub : newBrk - 0x1000#64 = p := by
      have hge4096 : 4096 ≤ newBrk.toNat := by omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4096 ≤ newBrk.toNat; exact hge4096)), hnew_nat]
      dsimp only [p]; rw [BitVec.toNat_add, hal_nat]
      change aligned + 8192 - 4096 = (aligned + 4096) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hp_sub]
    have huninit_split : ptsToUninit alBv 8192 = (ptsToUninit alBv 4096 ∗ ptsToUninit p 4096) := by
      have h8192 : (8192 : Nat) = 4096 + 4096 := rfl
      rw [h8192, ptsToUninit_add (by decide)]
    change (_ ∗ _ ∗ _ ∗ ptsToUninit alBv 8192 ∗ anonRange alBv 8192 ∗ _) ⊢ _
    rw [huninit_split]
    have hCallMmap2 : (allocMetaEnvCtx vg pl).calls 1 ccId6_1
        (ofAbiSpec1 ccId6_1 cc6_1 (mmapFixedProtNoneSpec (ptsToUninit alBv 4096) 4096)) :=
      Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨ptsToUninit alBv 4096, 4096, rfl⟩)⟩)
    have hpg4096 : Arm64.pageAlignUp (0x1000#64 : BitVec 64).toNat = 4096 := rfl
    refine Entails.trans ?_
      (wpOps_cons_call_1_erased
        (P := ptsToU64 (ctxAddr + 0x398#64) .full alBv ∗
          effErased ∗ brkOwn st.brkStart newBrk ∗ ptsToUninit p 4096 ∗ anonRange alBv 8192 ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
          allocMetaSlowFrameSep ctxAddr st ∗
          ptsToU64 ctxAddr .full st.secret ∗
          ptsTo (ctxAddr + 0x28#64) .full
            (leBytes64 (BitVec.ofNat 64 0) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
          ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
          ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
          ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          physMem (physBudget - 8192) ∗ vaSlotsAt vg (slotsBudget - 2) ∗ A)
        (QPost := fun _ => protNoneRange alBv 4096 ∗ anonRange alBv 4096 ∗ physMem 4096)
        hCallMmap2 ?_ ofAbiSpec1_postOther ?_)
    · v4_eval; unfold ofAbiSpec1; dsimp only
      rw [writeCallConvLocs_cc6_1]; unfold mmapFixedProtNoneSpec; dsimp only
      rw [hpg4096]
      have hm : Pure.PURE_MMAP_MIN_ADDR = MMAP_MIN_ADDR := rfl
      have hu : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
      have hcond : alBv.toNat % PAGE_SIZE = 0 ∧ MMAP_MIN_ADDR ≤ alBv.toNat ∧
          0 < (0x1000#64 : BitVec 64).toNat ∧ alBv.toNat + 4096 ≤ USER_VA_LIMIT ∧
          BitVec.truncate 32 0#64 = 0#32 ∧ BitVec.truncate 32 0x32#64 = 0x32#32 ∧
          BitVec.truncate 32 0xffffffff#64 = 0xffffffff#32 ∧ (0#64 : BitVec 64) = 0#64 ∧
          MunmapRegion (ptsToUninit alBv 4096) alBv 4096 4096 :=
        ⟨by rw [hal_nat]; exact hal_pg, by rw [← hm, hal_nat]; omega, by decide,
          by rw [← hu, hal_nat]; omega, rfl, rfl, rfl, rfl, MunmapRegion.uninit alBv 4096 (by decide)⟩
      have _ := hcond; sep_frame
    · intro rv; v4_eval; unfold ofAbiSpec1; dsimp only
      rw [writeCallConvLocs_cc6_1]; unfold mmapFixedProtNoneSpec; dsimp only
      rw [hpg4096]; sep_frame
    · intro _rv
      wp_erased_term
      have hp_nat : p.toNat = aligned + 4096 := by
        dsimp only [p]; rw [BitVec.toNat_add, hal_nat]
        change (aligned + 4096) % 2 ^ 64 = aligned + 4096; exact Nat.mod_eq_of_lt (by omega)
      have hp_pg : p.toNat % 4096 = 0 := by rw [hp_nat]; omega
      have hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat := by rw [hp_nat]; omega
      have hp_lim : p.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT := by rw [hp_nat]; omega
      have hnew_le : newBrk.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1) := by
        rw [hnew_nat, hareas_nil]; dsimp only [List.length]; omega
      have hphys_refund : (physMem 4096 ∗ physMem (physBudget - 8192)) = physMem (physBudget - 4096) := by
        have heq : physBudget - 4096 = 4096 + (physBudget - 8192) := by omega
        rw [← physMem_add 4096 (physBudget - 8192), ← heq]
      refine Entails.trans ?_
        (allocMetaV4_blk22 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
          (p := p) (oldCtxBrk := alBv) (newBrkCur := newBrk)
          (physBudget' := physBudget - 4096) (slotsBudget' := slotsBudget - 2)
          hA hinv hinit hring havc0 hav0 hp_pg hp_min hp_lim (by rw [hnew_nat]; omega) hnew_le
          (by rw [hnew_nat]; omega) hnew_ne0 (by omega) (Nat.le_refl _) (Nat.sub_le _ _) (by omega))
      rw [allocMetaSlowCtxMutSep_def, ← hphys_refund]
      sep_frame
  · -- `SYS_brk` FAILED (`ret = st.brkStart ≠ newBrk`) -> Block 17 (`brk_disable`)
    dsimp only; rw [hgrow_eq]
    v4_pures; v4_condBr
    have hne_start : newBrk ≠ st.brkStart := by
      intro heq
      have hn : newBrk.toNat = st.brkStart.toNat := by rw [heq]
      omega
    have hbne : (newBrk != st.brkStart) = true := by rw [bne, beq_false_of_ne hne_start]; rfl
    change _ ⊢ if (newBrk != st.brkStart) = true then _ else _
    rw [hbne]; simp only [↓reduceIte]
    have hphys_recomb : (physMem 8192 ∗ physMem (physBudget - 8192)) = physMem physBudget := by
      have heq : physBudget = 8192 + (physBudget - 8192) := by omega
      rw [← physMem_add 8192 (physBudget - 8192), ← heq]
    refine Entails.trans ?_
      (allocMetaV4_blk17 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
        (oldCtxBrk := alBv) hA hinv hinit hring havc0 hav0 (by omega) (by omega) hphys_cap hmguard)
    rw [hcur_eq_start, allocMetaSlowCtxMutSep_def, ← hphys_recomb, hslots_split]
    sep_frame

/-! ## 3. V4 Block 16 (`0x118`): `SYS_brk` 1-Page Extension -/

/-- Block 16 (`0x118`): extends `brk` by `4096` bytes via `SYS_brk(ctx.brk + 4096)` and
    branches to Block 22 on success or Block 17 (`brk_disable`) on VMA collision. -/
theorem allocMetaV4_blk16
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hav0 : st.availMetaAreas = 0)
    (hctx_nz : st.ctxBrk ≠ 0#64)
    (hctx_ne1 : st.ctxBrk ≠ -1#64)
    (hphys_ge : 4096 ≤ physBudget)
    (hslots_ge : 2 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget false ab
    (effErased ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
      allocMetaSlowFrameSep ctxAddr st ∗
      allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
        st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk st.ctxBrk ∗
      brkOwn st.brkStart st.brkCur ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      physMem physBudget ∗
      vaSlotsAt vg slotsBudget ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 16
        [.int .w64 ctxAddr, .int .w64 0#64, .int .w64 0x1000#64, .int .w64 ctxPage,
         .int .w64 st.ctxBrk, .int .w64 0x1000#64] := by
  intro ctxAddr ctxPage post
  have hbrk_min : Pure.PURE_MMAP_MIN_ADDR ≤ st.brkStart.toNat := hinv.2.2.2.2.2.2.2.2.2.2.2.1
  have hbrk_lim40 : st.brkStart.toNat + 2 ^ 40 ≤ Pure.PURE_USER_VA_LIMIT :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbrk_ge : st.brkStart.toNat ≤ st.brkCur.toNat := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbrk_le : st.brkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * st.metaAreas.length :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hctx_eq_cur, hctx_pg⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hctx_nz, hctx_ne1⟩
  have hphys_inv : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcur_pg : st.brkCur.toNat % 4096 = 0 := hctx_eq_cur ▸ hctx_pg
  have hcur_add_lt64 : st.brkCur.toNat + 4096 < 2 ^ 64 := hinv.brkCur_add_4096_lt_pow64
  let newBrk := st.brkCur + 0x1000#64
  have hnew_nat : newBrk.toNat = st.brkCur.toNat + 4096 := by
    dsimp only [newBrk]; rw [BitVec.toNat_add]
    change (st.brkCur.toNat + 4096) % 2 ^ 64 = st.brkCur.toNat + 4096
    exact Nat.mod_eq_of_lt hcur_add_lt64
  have hcur_align : Arm64.pageAlignUp st.brkCur.toNat = st.brkCur.toNat :=
    pageAlignUp_of_aligned hcur_pg
  have hnew_align : Arm64.pageAlignUp newBrk.toNat = st.brkCur.toNat + 4096 := by
    rw [hnew_nat]; exact pageAlignUp_add_aligned hcur_pg (by decide)
  have hgrow_eq : Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkCur.toNat = 4096 := by
    rw [hnew_align, hcur_align]; omega
  have hcur_ofNat : BitVec.ofNat 64 (Arm64.pageAlignUp st.brkCur.toNat) = st.brkCur := by
    rw [hcur_align]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt st.brkCur.isLt]
  have hphys_split :
      physMem physBudget =
        (physMem (Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkCur.toNat) ∗
          physMem (physBudget - 4096)) := by
    rw [hgrow_eq]
    have heq : physBudget = 4096 + (physBudget - 4096) := by omega
    conv => lhs; rw [heq]
    exact physMem_add 4096 (physBudget - 4096)
  have hslots_split : vaSlotsAt vg slotsBudget = (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget - 2)) := by
    have heq : slotsBudget = 2 + (slotsBudget - 2) := by omega
    conv => lhs; rw [heq]
    exact vaSlotsAt_add vg 2 (slotsBudget - 2)
  rw [hphys_split, hslots_split]
  wp_erased_enter
  v4_pures
  rw [hctx_eq_cur]
  have hnew_ne0 : newBrk ≠ 0#64 := by
    intro hz
    have hzn : newBrk.toNat = 0 := by rw [hz]; rfl
    omega
  have hnew_ult : newBrk.ult st.brkStart = false := ult_false_of_le (by omega)
  have hnosh : Arm64.pageAlignUp st.brkCur.toNat ≤ Arm64.pageAlignUp newBrk.toNat := by
    rw [hcur_align, hnew_align]; omega
  have hgrow_slot : Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkCur.toNat ≤ vg.slotBytes := by
    rw [hgrow_eq]; cases vg <;> decide
  refine Entails.trans
    (Q := effErased ∗ brkOwn st.brkStart st.brkCur ∗
      physMem (Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkCur.toNat) ∗
      vaSlotsAt vg 2 ∗ _) (by sep_perm) ?_
  refine wpOps_syscall_brk_at vg (reqBrk := newBrk) (brkStart := st.brkStart) (curBrk := st.brkCur)
    rfl rfl hnew_ne0 hnew_ult hnosh hgrow_slot ?_ ?_
  · -- `SYS_brk` SUCCEEDED (`ret = newBrk`) -> Block 22
    dsimp only; rw [hcur_ofNat, hgrow_eq]
    refine Entails.trans
      (Q := (⌜st.brkCur.toNat + 4096 ≤ USER_VA_LIMIT⌝ ∗ ptsToUninit st.brkCur 4096) ∗ _)
      (Entails.trans (by sep_perm)
        (sepConj_mono_left _ (assert_pure_left (ptsToUninit_va_bound (by decide : 0 < 4096))))) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hcur_lim => ?_
    v4_pures; v4_condBr
    change _ ⊢ if (newBrk == newBrk) = true then _ else _
    simp only [beq_self_eq_true, ↓reduceIte]
    have hcur_min : Pure.PURE_MMAP_MIN_ADDR ≤ st.brkCur.toNat := Nat.le_trans hbrk_min hbrk_ge
    refine Entails.trans ?_
      (allocMetaV4_blk22 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
        (p := st.brkCur) (oldCtxBrk := st.brkCur) (newBrkCur := newBrk)
        (physBudget' := physBudget - 4096) (slotsBudget' := slotsBudget - 2)
        hA hinv hinit hring havc0 hav0 hcur_pg hcur_min hcur_lim
        (by rw [hnew_nat]; omega) (by rw [hnew_nat]; omega) (by rw [hnew_nat]; omega)
        hnew_ne0 (by omega) (Nat.le_refl _) (Nat.sub_le _ _) (by omega))
    sep_frame
  · -- `SYS_brk` FAILED (`ret = st.brkCur ≠ newBrk`) -> Block 17
    dsimp only; rw [hgrow_eq]
    v4_pures; v4_condBr
    have hne_cur : newBrk ≠ st.brkCur := by
      intro heq
      have hn : newBrk.toNat = st.brkCur.toNat := by rw [heq]
      omega
    change _ ⊢ if (newBrk == st.brkCur) = true then _ else _
    rw [beq_false_of_ne hne_cur]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hphys_recomb : (physMem 4096 ∗ physMem (physBudget - 4096)) = physMem physBudget := by
      have heq : physBudget = 4096 + (physBudget - 4096) := by omega
      rw [← physMem_add 4096 (physBudget - 4096), ← heq]
    refine Entails.trans ?_
      (allocMetaV4_blk17 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
        (oldCtxBrk := st.brkCur) hA hinv hinit hring havc0 hav0 hphys_ge hslots_ge hphys_cap hmguard)
    rw [← hphys_recomb, hslots_split]
    sep_frame

/-! ## 4. V4 Blocks 13, 14, 15 (`0xe4`, `0x108`, `0x114`): Slow-Path Dispatcher -/

/-- Block 13 (`0xe4`) through Blocks 14, 15: reads `__libc.page_size = 4096` and dispatches
    across `avail_meta_areas != 0` (Block 32), `ctx.brk == -1` (Block 18), `ctx.brk == 0`
    (Block 20), or `ctx.brk > 0` (Block 16). -/
theorem allocMetaV4_blk13
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hphys_ge : 16384 ≤ physBudget)
    (hslots_ge : 4 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget false ab
    (effErased ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 13 [.int .w64 ctxAddr, .int .w64 ctxPage] := by
  intro ctxAddr ctxPage post
  have h30' : (0x28#64 : BitVec 64) + 8#64 = 0x30#64 := rfl
  have hlibc_pg : ((pl.symAddr "__libc" + 48#64) &&& 0xfffffffffffff000#64) +
      ((pl.symAddr "__libc" + 48#64) &&& 0x0000000000000fff#64) = pl.symAddr "__libc" + 0x30#64 :=
    bv64_page_add_lo12 (pl.symAddr "__libc" + 48#64)
  rw [allocMetaStateSep_eq_slowFrame, allocMetaSlowCtxMutSep_def, ptsTo_pair64_split_off (off := 0x28#64), h30']
  wp_erased_enter
  -- ops 0..7: libc + 48
  v4_pures; rw [hlibc_pg]
  -- op 8: load __libc.page_size (= 4096)
  refine Entails.trans (Q := ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := pl.symAddr "__libc" + 0x30#64) rfl ?_
  -- ops 9..10: ctxAddr + 0x28
  v4_pures
  -- op 11: load ctx.avail_meta_areas
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x28#64) .full (BitVec.ofNat 64 st.availMetaAreas) ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ctxAddr + 0x28#64) rfl ?_
  -- ops 12..15: csel(4096 >= 4096, 4096, 4096) = 4096, availMetaAreas != 0
  v4_pures
  have huge : (0x1000#64 : BitVec 64).ule 0x1000#64 = true := rfl
  try rw [huge]; try simp only [↓reduceIte]
  v4_condBr
  by_cases hav_pos : 0 < st.availMetaAreas
  · -- Branch `0 < st.availMetaAreas` -> Block 32 (`allocMetaV4_blk32`)
    have hnz : BitVec.ofNat 64 st.availMetaAreas ≠ 0#64 := by
      obtain ⟨_, _, hlim_av⟩ := hinv.2.2.2.2.2.2.2.2.2.2.1 hav_pos
      have hpow : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
      intro hz
      have hzn : (BitVec.ofNat 64 st.availMetaAreas).toNat = 0 := by rw [hz]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hzn; omega
    have hbne : (BitVec.ofNat 64 st.availMetaAreas != 0#64) = true := by
      rw [bne, beq_false_of_ne hnz]; rfl
    rw [hbne]; simp only [↓reduceIte]
    refine Entails.trans ?_
      (allocMetaV4_blk32 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
        hA hinv hinit hring havc0 hav_pos (by omega) (by omega) hphys_cap)
    rw [allocMetaStateSep_eq_slowFrame, allocMetaSlowCtxMutSep_def,
      ptsTo_pair64_split_off (off := 0x28#64), h30']
    sep_frame
  · -- Fallthrough `st.availMetaAreas = 0` -> Block 14 (`0x108`)
    have hav0 : st.availMetaAreas = 0 := by omega
    rw [hav0]
    have hbne0 : (BitVec.ofNat 64 0 != 0#64) = false := rfl
    rw [hbne0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hbv0 : (BitVec.ofNat 64 0 : BitVec 64) = 0#64 := rfl
    -- Block 14 (`0x108`): load ctx.brk, test ctx.brk + 1 == 0
    wp_erased_enter
    v4_pures
    refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk ∗ _) (by sep_perm) ?_
    refine wpOps_load_u64_erased (addr := ctxAddr + 0x398#64) rfl ?_
    v4_pures; v4_condBr
    by_cases hctx_m1 : st.ctxBrk = -1#64
    · -- `st.ctxBrk = -1#64` -> Block 18 (`allocMetaV4_blk18`)
      rw [hctx_m1]
      have hm1p1 : ((-1#64 : BitVec 64) + 1#64 == 0#64) = true := rfl
      rw [hm1p1]; simp only [↓reduceIte]
      refine Entails.trans ?_
        (allocMetaV4_blk18 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
          hA hinv hinit hring havc0 hav0 (by omega) (by omega) hphys_cap hmguard)
      rw [allocMetaSlowCtxMutSep_def, ptsTo_pair64_split_off (off := 0x28#64), h30', hbv0]
      sep_frame
    · -- `st.ctxBrk ≠ -1#64` -> Block 15 (`0x114`)
      have hadd_nz : st.ctxBrk + 1#64 ≠ 0#64 := by
        intro hz; apply hctx_m1; apply BitVec.eq_of_toNat_eq
        have hlt := st.ctxBrk.isLt
        have hzn : (st.ctxBrk + 1#64).toNat = 0 := by rw [hz]; rfl
        rw [BitVec.toNat_add] at hzn
        change (st.ctxBrk.toNat + 1) % 2 ^ 64 = 0 at hzn
        have hm1 : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
        omega
      rw [beq_false_of_ne hadd_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter
      v4_pures; v4_condBr
      by_cases hctx0 : st.ctxBrk = 0#64
      · -- `st.ctxBrk = 0#64` -> Block 20 (`allocMetaV4_blk20`)
        rw [hctx0]; simp only [beq_self_eq_true, ↓reduceIte]
        rw [hbv0]
        refine Entails.trans ?_
          (allocMetaV4_blk20 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
            hA hinv hinit hring havc0 hctx0 hphys_ge hslots_ge hphys_cap hmguard)
        rw [allocMetaSlowCtxMutSep_def, ptsTo_pair64_split_off (off := 0x28#64), h30', hbv0]
        sep_frame
      · -- `st.ctxBrk ≠ 0#64` & `≠ -1#64` -> Block 16 (`allocMetaV4_blk16`)
        rw [beq_false_of_ne hctx0]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hbv0]
        refine Entails.trans ?_
          (allocMetaV4_blk16 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
            hA hinv hinit hring havc0 hav0 hctx0 hctx_m1 (by omega) (by omega) hphys_cap hmguard)
        rw [allocMetaSlowCtxMutSep_def, ptsTo_pair64_split_off (off := 0x28#64), h30', hbv0]
        sep_frame

end VerifiedLibraries.Mallocng
end

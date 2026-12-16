/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapBase
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapMid
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapPrep
public import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Root `mmap` Group Allocation (`AllocSlotNewMmap`)

Verifies `alloc_slot+0x35c .. 0x4a4` (`blk 50..64, 70..85 -> blk 65`) in ProofLib V4 (chaining
into `allocSlot_group_init_v4` from `AllocSlotNewMmapBase` via helpers from
`AllocSlotNewMmapMid` and `AllocSlotNewMmapPrep`):
- `allocSlot_new_mmap_v4`: anonymous `PROT_READ | PROT_WRITE` `mmap` (`blk 63`), unreachable
  `MAP_FAILED` branch, `m->flags` upper-52-bit `maplen` uninit-load bitfield RMW (`blk 64`),
  `mmap_counter` increment, `active_idx` clamping, and pure `insertRootMmapGroup_inv` /
  `TrimmedRootMmapWitness` transition into `allocSlot_group_init_v4`.
- `allocSlot_new_root_v4`: composes `step_bounces_seq_v4`, `step_override_v4`, and
  `allocSlot_new_mmap_v4` to match `hcont_50` of `allocSlot_new_cnt_v4`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.MuslRust

/-! ## Root `mmap` V4 Helpers & Execution (`blk 63..64 -> blk 65`) -/

/-- V4 call specification for anonymous zeroed RW `__mmap` (`6` args in `x0..x5`, `1` return in `x0`). -/
@[expose] def mmapAnonRwZeroVmaV4Spec (vg : VaGranularity) : V4CallSpec SepProp where
  cc := ccId6_1
  pre args :=
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5] =>
      (VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpecAt vg).pre
        { x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5 }
    | _ => ⌜False⌝
  post args rets :=
    match args, rets with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5],
      [.int .w64 rv] =>
      (VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpecAt vg).post
        { x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5 }
        { x0 := rv }
    | _, _ => ⌜False⌝

/-- Absorb a basic update (`|==>`) on the left of any `.store` op in `.erased` V4 WP. -/
theorem wpOps_bupd_store {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P Q : SepProp}
    (hupd : P ⊢ |==> Q)
    (h : Q ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  change P ⊢ emp ∗ |==> _
  change Q ⊢ emp ∗ |==> _ at h
  rw [emp_sepConj] at h ⊢
  exact goal_bupd_trans _ _ _ hupd h

private theorem insertBits_mapPages_hi52 (w_raw : BitVec 64) {mapPages : Nat} :
    (bvInsertBits 12 52 w_raw (BitVec.ofNat 64 mapPages) &&& 0xfffffffffffff000#64) =
      BitVec.ofNat 64 mapPages <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, bvInsertBits_getLsbD 12 52 w_raw _ hi,
    mask52hi_getLsbD hi, hi, decide_true, Bool.true_and]
  by_cases h12 : i < 12
  · have hnot : ¬ (12 ≤ i) := by omega
    simp [h12, hnot]
  · have hin : 12 ≤ i ∧ i < 12 + 52 := by omega
    simp [h12, hin]

private theorem blk64_activeIdx_bv {sc cnt : Nat} (hsc : sc < 48) (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32) :
    let d := if ((BitVec.ofNat 64 (Pure.sizeClassStride sc)).toNat == 0) = true then 0#W.w64.bits
      else 4080#64 / BitVec.ofNat 64 (Pure.sizeClassStride sc)
    let dm1 := BitVec.truncate 32 d - 1#32
    let cnt32 := BitVec.truncate 32 (BitVec.ofNat 64 cnt)
    let cm1 := cnt32 - 1#32
    let cmp1 := (dm1 - cnt32).slt 0#32 != evalOvfPred OvfPred.subS W.w32 dm1 cnt32
    let a1 := if cmp1 = true then dm1 else cm1
    let cmp2 := !(a1.slt 0#32 != evalOvfPred OvfPred.subS W.w32 a1 0#32)
    let a2 := if cmp2 = true then a1 else 0#32
    BitVec.zeroExtend 64 a2 = BitVec.ofNat 64 (Nat.min (cnt - 1) (4080 / Pure.sizeClassStride sc - 1)) ∧
    BitVec.zeroExtend 64 cm1 = BitVec.ofNat 64 (cnt - 1) ∧
    BitVec.sshiftRight (BitVec.ofNat 64 cnt <<< 32) 32 =
      BitVec.ofNat 64 ((cnt - 1) + 1) := by
  refine (fun (s : Fin 48) (c : Fin 33) (hs : s.val = sc) (hc : c.val = cnt) => ?_)
    ⟨sc, hsc⟩ ⟨cnt, by omega⟩ rfl rfl
  have hc1' : 1 ≤ c.val := by rw [hc]; exact hcnt1
  rw [← hs, ← hc]; clear hs hc
  revert c s hc1'; decide

/-- Steps `alloc_slot+0x43c .. 0x4a4` (`blk 63..64 -> blk 65`: anonymous `mmap`, `m->flags` upper
    bits via `ShallowHelpers.wpOps_cons_load_uninit_w64_erased`, `mmap_counter`, and `active_idx`
    clamping) and chains into `allocSlot_group_init_v4`. -/
theorem allocSlot_new_mmap_v4 {vg : VaGranularity} {fastSmall : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {sc req cnt pgLen : Nat} {st0 st3 : Pure.MallocngState} {m : BitVec 64}
    {physBudget slotsBudget physBudget2 slotsBudget2 : Nat}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hMmapCall : envCtx.calls asSymMmap ccId6_1 (mmapAnonRwZeroVmaV4Spec vg))
    (hpre : RootMmapPre sc req cnt pgLen)
    (hreq_lt : req < Pure.MMAP_THRESHOLD) (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hinv3 : Pure.MallocngStateInv st3) (hcarved : CarvedMetaOk st3 m)
    (hring3 : st3.activeRings[sc]? = some [])
    (hring_lt3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (htbl3 : st3.allocTable = st0.allocTable)
    (hmono3 : Pure.AllocSlotMetaMono st0 st3)
    (hpg_le_b2 : pgLen ≤ physBudget2) (hsl2 : 2 ≤ slotsBudget2)
    (hphys_hi2 : physBudget2 ≤ physBudget) (hslots_hi2 : slotsBudget2 ≤ slotsBudget)
    (hextra_fn : ∀ grpAddr : BitVec 64,
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt - 1)
        (Nat.min (cnt - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      AllocSlotExtraPost fastSmall sc req st0 (Pure.insertRootMmapGroupState st5 sc newG)
        st3.groups.length physBudget slotsBudget (physBudget2 - pgLen) (slotsBudget2 - 2))
    (hphys_cap3 : 4096 * st3.metaAreas.length + (st3.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget2 ≤ maxHeapPhysInit vg) :
    (ctx ∗ allocaRes allocSlotFn.allocas ab ∗
      ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st3 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st3.groups ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab
        (allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab)
        (allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab)
        onExit 63
        [.int .w64 m, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 sc),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
          .int .w64 (BitVec.ofNat 64 pgLen)] := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hsymCtx : arm64V4Arch.symAddr envCtx 10 = ctxAddr := hSym.symCtx
  rcases hpre with ⟨hsc7, hsc, hcnt1, hcnt32, hbranch⟩
  have hpre_full : RootMmapPre sc req cnt pgLen := ⟨hsc7, hsc, hcnt1, hcnt32, hbranch⟩
  obtain ⟨hpg_mod, hmp_mul, hmp_pos, _, hmp52, hpg_pos, hpg_1m, hpg_id, _hphys_pg, hs16, hfit_pg⟩ :=
    rootMmap_page_props hpre_full hreq_lt
  let mapPages := pgLen / 4096
  have hphys_split : physMem physBudget2 = (physMem pgLen ∗ physMem (physBudget2 - pgLen)) := by
    conv => lhs; rw [show physBudget2 = pgLen + (physBudget2 - pgLen) by omega]
    exact physMem_add pgLen (physBudget2 - pgLen)
  have hslots_split : vaSlotsAt vg slotsBudget2 = (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget2 - 2)) := by
    conv => lhs; rw [show slotsBudget2 = 2 + (slotsBudget2 - 2) by omega]
    exact vaSlotsAt_add vg 2 (slotsBudget2 - 2)
  have hpg_toNat : (BitVec.ofNat 64 pgLen).toNat = pgLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pgLen < 2 ^ 64)]
  have hx1_pos : 0 < (BitVec.ofNat 64 pgLen).toNat := by rw [hpg_toNat]; exact hpg_pos
  have hx1_pg_slot : Arm64.pageAlignUp (BitVec.ofNat 64 pgLen).toNat ≤ vg.maxVmaBytes := by
    refine Nat.le_trans ?_ vg.slotBytes_le_maxVmaBytes
    rw [hpg_toNat, hpg_id]
    cases vg
    · have : VaGranularity.gib64.slotBytes = 68719476736 := rfl; omega
    · have : VaGranularity.gib2.slotBytes = 2147483648 := rfl; omega
    · have : VaGranularity.gib1.slotBytes = 1073741824 := rfl; omega
    · have : VaGranularity.mib512.slotBytes = 536870912 := rfl; omega
    · have : VaGranularity.mib256.slotBytes = 268435456 := rfl; omega
    · have : VaGranularity.mib64.slotBytes = 67108864 := rfl; omega
  have hpg_align_eq : Arm64.pageAlignUp (BitVec.ofNat 64 pgLen).toNat = pgLen := by
    rw [hpg_toNat, hpg_id]
  -- `blk 63`: call `__mmap(0, pgLen, 3, 0x22, -1, 0)`
  wp_erased_enter
  wp_erased_pure
  rw [BitVec.zero_or]
  rw [allocMetaStateSep_eq_mmap_split pl st3 physBudget2 slotsBudget2, hphys_split, hslots_split]
  refine Entails.trans ?_
    (ShallowHelpers.wpOps_cons_call_1_erased (spec := mmapAnonRwZeroVmaV4Spec vg)
      (QPost := fun grpAddr =>
        (VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpecAt vg).post
          { x0 := 0#64, x1 := BitVec.ofNat 64 pgLen, x2 := BitVec.zeroExtend 64 3#32,
            x3 := BitVec.zeroExtend 64 0x22#32, x4 := BitVec.zeroExtend 64 0xffffffff#32, x5 := 0#64 }
          { x0 := grpAddr })
      (P := ctx ∗ allocaRes allocSlotFn.allocas ab ∗
        ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
        ptsToU32 (pl.atomAddr malloc_contextAtom.id + 0x0c#64) .full (BitVec.ofNat 32 st3.mmapCounter) ∗
        physMem (physBudget2 - pgLen) ∗ vaSlotsAt vg (slotsBudget2 - 2) ∗ mallocCtxMmapFrameSep pl st3 ∗
        sepList (groupSepAt vg) st3.groups ∗ F)
      hMmapCall (fun _ => Entails.rfl)
      (fun rets hne => by
        dsimp only [mmapAnonRwZeroVmaV4Spec]
        cases rets with
        | nil => exact Entails.rfl
        | cons r rs =>
          cases r with
          | int w v =>
            cases w <;> cases rs <;> try exact Entails.rfl
            exfalso; exact hne v rfl
          | _ => exact Entails.rfl)
      fun grpAddr => ?_)
  · simp only [envGetList, envGet, List.map_cons, List.map_nil,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      mmapAnonRwZeroVmaV4Spec, VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpecAt]
    have hmmap_pre :
        (0#64 : BitVec 64) = 0#64 ∧
        0 < (BitVec.ofNat 64 pgLen).toNat ∧
        Arm64.pageAlignUp (BitVec.ofNat 64 pgLen).toNat ≤ vg.maxVmaBytes ∧
        BitVec.truncate 32 (BitVec.zeroExtend 64 3#32) = 3#32 ∧
        (BitVec.truncate 32 (BitVec.zeroExtend 64 0x22#32) = 34#32 ∨
          BitVec.truncate 32 (BitVec.zeroExtend 64 0x22#32) = 131106#32) ∧
        BitVec.truncate 32 (BitVec.zeroExtend 64 0xffffffff#32) = 4294967295#32 ∧
        (0#64 : BitVec 64) = 0#64 :=
      ⟨rfl, hx1_pos, hx1_pg_slot, rfl, Or.inl rfl, rfl, rfl⟩
    rw [hpg_align_eq]
    sep_frame
  · dsimp only [VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpecAt]
    rw [hpg_align_eq]
    refine Entails.trans (by sep_frame :
      ((⌜MMAP_MIN_ADDR ≤ grpAddr.toNat ∧ grpAddr.toNat % PAGE_SIZE = 0 ∧ grpAddr.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
        ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗ anonRange grpAddr pgLen ∗ vmaTokenAt vg grpAddr pgLen) ∗
        (ctx ∗ allocaRes allocSlotFn.allocas ab ∗
          ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
          ptsToU32 (pl.atomAddr malloc_contextAtom.id + 0x0c#64) .full (BitVec.ofNat 32 st3.mmapCounter) ∗
          physMem (physBudget2 - pgLen) ∗ vaSlotsAt vg (slotsBudget2 - 2) ∗ mallocCtxMmapFrameSep pl st3 ∗
          sepList (groupSepAt vg) st3.groups ∗ F)) ⊢
      ⌜MMAP_MIN_ADDR ≤ grpAddr.toNat ∧ grpAddr.toNat % PAGE_SIZE = 0 ∧ grpAddr.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      (ctx ∗ allocaRes allocSlotFn.allocas ab ∗
        ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
        ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗ anonRange grpAddr pgLen ∗ vmaTokenAt vg grpAddr pgLen ∗
        ptsToU32 (pl.atomAddr malloc_contextAtom.id + 0x0c#64) .full (BitVec.ofNat 32 st3.mmapCounter) ∗
        physMem (physBudget2 - pgLen) ∗ vaSlotsAt vg (slotsBudget2 - 2) ∗ mallocCtxMmapFrameSep pl st3 ∗
        sepList (groupSepAt vg) st3.groups ∗ F)) ?_
    refine pure_sepConj_elim_left ?_
    rintro ⟨hgrp_min, hgrp_pg, hgrp_va⟩
    wp_erased_pure
    wp_erased_term
    have hpow_va : USER_VA_LIMIT + 1 < 2 ^ 64 := by decide
    have hadd_ne : (grpAddr + 1#64 == 0#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun hz => ?_
      have hzn : (grpAddr + 1#64).toNat = 0 := by rw [hz]; rfl
      rw [BitVec.toNat_add] at hzn
      change (grpAddr.toNat + 1) % 2 ^ 64 = 0 at hzn
      rw [Nat.mod_eq_of_lt (by omega : grpAddr.toNat + 1 < 2 ^ 64)] at hzn
      omega
    simp only [hadd_ne, Bool.false_eq_true, ↓reduceIte]
    -- Split `ptsToUninit (m + 16#64) 24` to expose `m + 32#64` (8B) for uninit-load bitfield RMW
    have hm_split : ptsToUninit (m + 16#64) 24 =
        (ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗
          ptsToUninit (m + 28#64) 4 ∗ ptsToUninit (m + 32#64) 8) := by
      rw [show (24 : Nat) = 8 + (4 + (4 + 8)) from rfl,
          ptsToUninit_add (by decide), show (m + 16#64) + BitVec.ofNat 64 8 = m + 24#64 by bv_omega,
          ptsToUninit_add (by decide), show (m + 24#64) + BitVec.ofNat 64 4 = m + 28#64 by bv_omega,
          ptsToUninit_add (by decide), show (m + 28#64) + BitVec.ofNat 64 4 = m + 32#64 by bv_omega]
    have hlsr12 : (BitVec.ofNat 64 pgLen) >>> 12 = BitVec.ofNat 64 mapPages := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, hpg_toNat, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow, show (2 ^ 12 : Nat) = 4096 by decide]
      dsimp only [mapPages]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hm_split, hmca]
    -- `blk 64`: uninit-load `m + 32`, insert `mapPages` into upper 52 bits, increment `mmapCounter`, clamp `activeIdx`
    wp_erased_enter
    wp_erased_pure
    refine Entails.trans (by sep_frame; exact Entails.rfl)
      (ShallowHelpers.wpOps_cons_load_uninit_w64_erased (addr := m + 32#64) rfl fun w_raw => ?_)
    wp_erased_pure
    rw [hsymCtx, bv64_pageOf_add_lo12', hlsr12]
    wp_erased_store
    wp_erased_pure
    wp_erased_load
    wp_erased_pure
    -- Pure state construction + `zeroPage_to_newGroupSep` `|==>` absorbed right before `op[59]` store!
    let activeIdx := Nat.min (cnt - 1) (4080 / Pure.sizeClassStride sc - 1)
    let physBudget' := physBudget2 - pgLen
    let slotsBudget' := slotsBudget2 - 2
    let mc' := (st3.mmapCounter + 1) % 2 ^ 32
    let st4 : Pure.MallocngState := { st3 with mmapCounter := mc' }
    have hinv3_lens : st3.usageByClass.length = 48 ∧ st3.unmapSeq.length = 32 ∧ st3.bounces.length = 32 := by
      rcases hinv3 with ⟨_, _, _, _, hu, hun, hb, _⟩; exact ⟨hu, hun, hb⟩
    let st5 : Pure.MallocngState := { st4 with
      usageByClass := st4.usageByClass.set sc
        (st4.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
    have hinv5_pair : Pure.MallocngStateInv st5 ∧ st5.allocTable = st3.allocTable :=
      Pure.updateAuxCounters_inv hinv3
        (mmapCnt' := mc')
        (usage' := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt))
        (unmap' := st3.unmapSeq) (bounces' := st3.bounces) (seq' := st3.seq)
        (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))
        (by rw [List.length_set]; exact hinv3_lens.1) hinv3_lens.2.1 hinv3_lens.2.2
    obtain ⟨hinv5, htbl5⟩ := hinv5_pair
    let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt - 1) activeIdx mapPages none
    let st' := Pure.insertRootMmapGroupState st5 sc newG
    have hcnt_sub : (cnt - 1) + 1 = cnt := by omega
    have hact_clamp := clamp_active_bv hsc hcnt1 hcnt32
    have hgrp_nz : grpAddr ≠ 0#64 := by
      intro hz; rw [hz] at hgrp_min; simp [MMAP_MIN_ADDR] at hgrp_min
    have hmc_bv : BitVec.ofNat 32 st3.mmapCounter + 1#32 = BitVec.ofNat 32 mc' := by
      dsimp only [mc']; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp
    have hmax_le : maxHeapPhysInit vg ≤ Pure.MAX_HEAP_PHYS_INIT := by cases vg <;> decide
    have hok : Pure.AllocSlotPostOk sc req st' st3.groups.length := by
      by_cases hfull : Pure.sizeClassStride sc ≤ Pure.groupStride sc (cnt - 1) mapPages
      · have hoff_b : cnt * Pure.groupStride sc (cnt - 1) mapPages ≤ 0xfffff ∨ cnt - 1 = 0 := by
          by_cases hc1 : cnt = 1
          · exact Or.inr (by omega)
          · left
            rw [Pure.groupStride_multi_slot hsc (Or.inl (by omega))]
            rcases hbranch with ⟨hp, _, _⟩ | ⟨hc1', _, _⟩
            · exact hp
            · exact absurd hc1' hc1
        have hlast0_sc : cnt - 1 = 0 → 28 ≤ sc ∨ (sc = 27 ∧ mapPages = 1) := by
          intro hl0
          have hc1 : cnt = 1 := by omega
          rcases hbranch with ⟨_, hpg_eq, hc1_27⟩ | ⟨_, hsc28, _⟩
          · have h27 := hc1_27 hc1
            by_cases h28 : 28 ≤ sc
            · exact Or.inl h28
            · have hsc27 : sc = 27 := by omega
              right; refine ⟨hsc27, ?_⟩
              have hs27 : Pure.sizeClassStride 27 = 4080 := by decide
              dsimp only [mapPages]
              rw [hpg_eq, hc1, hsc27, hs27]
              unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
          · exact Or.inl hsc28
        obtain ⟨hinv', _, _⟩ := Pure.insertRootMmapGroup_inv hinv5 hcarved.init_eq hsc hring3
          hcarved.nz hcarved.carved hcarved.not_free hcarved.fresh
          hgrp_nz hgrp_min hgrp_pg (by rw [hmp_mul]; exact hgrp_va)
          hmp_pos (by omega) hact_clamp.2 (by rw [hcnt_sub, hmp_mul]; exact hfit_pg)
          (by rw [hcnt_sub]; exact hoff_b) hfull
          (by dsimp only [st5, st4]; rw [hmp_mul]; omega)
          (fun h0 => by omega) hlast0_sc (by omega) (hdr3 := none)
        have hgPos : st3.groups.length < st'.groups.length := by
          dsimp only [st', Pure.insertRootMmapGroupState, st5, st4]; simp
        have hg_at : st'.groups[st3.groups.length]'hgPos = newG :=
          (List.getElem_append_right (Nat.le_refl st3.groups.length)).trans (by simp)
        obtain ⟨_, hmask_ne, _⟩ := Pure.newGroupMask_props hact_clamp.2 (by omega : cnt - 1 < 32)
        refine Pure.AllocSlotPostOk.of_inv hinv' hgPos (by rw [hg_at]; rfl) (by rw [hg_at]; exact hmask_ne) ?_
        rw [hg_at]; change req + 4 ≤ Pure.groupStride sc (cnt - 1) mapPages; omega
      · rcases hbranch with ⟨_, hpg_eq, _⟩ | ⟨hc1, hsc28, hpg_eq⟩
        · exfalso; apply hfull
          unfold Pure.groupStride; simp only [hsc, ↓reduceIte]
          split
          · dsimp only [mapPages]; rw [hmp_mul, hpg_eq]
            have : cnt * Pure.sizeClassStride sc + 16 ≤
                Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16) := by
              unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
            have := Nat.mul_le_mul_right (Pure.sizeClassStride sc) hcnt1; omega
          · exact Nat.le_refl _
        · subst hc1
          have hact0 : activeIdx = 0 := by dsimp only [activeIdx]; omega
          refine Or.inr ⟨st5, m, grpAddr, mapPages, none, ?_, ?_, rfl⟩
          · refine ⟨by omega, hsc, hinv5, hcarved.init_eq, hring3, hcarved.nz, hcarved.carved,
              hcarved.not_free, hcarved.fresh, hgrp_nz, hgrp_min, hgrp_pg,
              by rw [hmp_mul]; exact hgrp_va, hmp_pos, ?_,
              by dsimp only [st5, st4]; rw [hmp_mul]; omega, by omega⟩
            unfold Pure.groupStride; dsimp only [mapPages]
            simp only [hsc, hmp_pos, decide_true, beq_self_eq_true, Bool.true_and, ↓reduceIte]
            rw [hmp_mul, hpg_eq]
            have : req + 20 ≤ Arm64.Process.pageAlignUp (req + 20) := by
              unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
            omega
          · dsimp only [st', newG]; rw [hact0]
    obtain ⟨hact_head, hact_other⟩ := activeHeadMetaAddr_insertRoot hinv5 hsc rfl (newG := newG)
    have hnon_act : mallocCtxNonActiveSepAt vg ctxAddr st' sc physBudget' slotsBudget' =
        mallocCtxNonActiveSepAt vg ctxAddr st5 sc physBudget' slotsBudget' :=
      mallocCtxNonActiveSepAt_congr_ring ctxAddr physBudget' slotsBudget'
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hact_other
    let w_flags0 : BitVec 64 := bvInsertBits 12 52 w_raw (BitVec.ofNat 64 mapPages)
    have hw_flags_hi : (w_flags0 &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 mapPages <<< 12 :=
      insertBits_mapPages_hi52 w_raw
    have hzero_bupd := zeroPage_to_newGroupSep (vg := vg) newG rfl hmp_pos hs16
      (by dsimp only [newG, Pure.mkRootMmapGroup, Pure.GroupDesc.stride]; rw [hcnt_sub, hmp_mul]; exact hfit_pg)
      (by dsimp only [newG, Pure.mkRootMmapGroup]; rw [hmp_mul]; exact hgrp_va)
    have hmp_pg_eq : newG.mapPages * 4096 = pgLen := by dsimp only [newG, Pure.mkRootMmapGroup]; exact hmp_mul
    rw [hmp_pg_eq] at hzero_bupd
    refine wpOps_bupd_store
      (Q := ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st3.mmapCounter) ∗
        (ctx ∗ allocaRes allocSlotFn.allocas ab ∗
          ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
          ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗ ptsToUninit (m + 28#64) 4 ∗
          ptsToU64 (m + 32#64) .full w_flags0 ∗
          ptsToUninit newG.groupAddr 8 ∗ ptsToUninit (newG.groupAddr + 8#64) 1 ∗
          ptsToUninit (newG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg newG ∗
          physMem physBudget' ∗ vaSlotsAt vg slotsBudget' ∗ mallocCtxMmapFrameSep pl st3 ∗
          sepList (groupSepAt vg) st3.groups ∗ F))
      (by
        have hng_ga : newG.groupAddr = grpAddr := rfl
        let F_bupd : SepProp :=
          ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st3.mmapCounter) ∗
          ctx ∗ allocaRes allocSlotFn.allocas ab ∗
          ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
          ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗ ptsToUninit (m + 28#64) 4 ∗
          ptsToU64 (m + 32#64) .full w_flags0 ∗
          physMem physBudget' ∗ vaSlotsAt vg slotsBudget' ∗ mallocCtxMmapFrameSep pl st3 ∗
          sepList (groupSepAt vg) st3.groups ∗ F
        refine Entails.trans (Q := (ptsTo newG.groupAddr .full (List.replicate pgLen 0#8) ∗
            anonRange newG.groupAddr pgLen ∗ vmaTokenAt vg newG.groupAddr pgLen) ∗ F_bupd)
          (by dsimp only [F_bupd, physBudget', slotsBudget', w_flags0]; rw [hng_ga]; sep_frame) ?_
        exact Entails.trans (sepConj_mono_left F_bupd hzero_bupd)
          (Entails.trans (bupd_frame_r _ F_bupd)
            (bupd_mono (by dsimp only [F_bupd]; sep_frame)))) ?_
    wp_erased_store
    wp_erased_pure
    wp_erased_term
    have htz : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x :=
      fun x => by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
    simp only [htz]
    obtain ⟨hact_bv, hcm1_bv, hcnt_bv⟩ := blk64_activeIdx_bv hsc hcnt1 hcnt32
    rw [BitVec.sub_zero, hact_bv, hcm1_bv, hcnt_bv]
    have htbl_st' : st'.allocTable = st0.allocTable := by
      have hhit_none : Pure.groupAllocHit newG = fun _ => none := by
        funext aid; unfold Pure.groupAllocHit; dsimp only [newG, Pure.mkRootMmapGroup]
        exact Pure.zipIdx_findSome_replicate_none _ _ 0 _ (fun _ => rfl)
      have htbl_eq5 : st'.allocTable = st5.allocTable := by
        funext aid; unfold Pure.MallocngState.allocTable; dsimp only [st', Pure.insertRootMmapGroupState]
        rw [List.findSome?_append, List.findSome?_cons, List.findSome?_nil,
            show Pure.groupAllocHit newG aid = none from congrFun hhit_none aid]
        cases st5.groups.findSome? (Pure.groupAllocHit · aid) <;> rfl
      exact htbl_eq5.trans (htbl5.trans htbl3)
    have hring'_sc : st'.activeRings[sc]? = some [newG.groupId] := by
      dsimp only [st', Pure.insertRootMmapGroupState, st5, st4]
      rw [List.getElem?_set_self (by have := (inv_activeRings_wf hinv3).1; omega)]
    have hring'_lt : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
      dsimp only [st', Pure.insertRootMmapGroupState, st5, st4]
      rw [List.getElem?_set_ne (by omega)]
      exact hring_lt3 k hk
    have hnon_act' : mallocCtxNonActiveSepAt vg ctxAddr st' sc physBudget' slotsBudget' =
        mallocCtxNonActiveSepAt vg ctxAddr
          { st4 with
            usageByClass := st4.usageByClass.set sc
              (st4.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (newG.lastIdx + 1)) }
          sc physBudget' slotsBudget' := by
      have heq5 : { st4 with
          usageByClass := st4.usageByClass.set sc
            (st4.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (newG.lastIdx + 1)) } = st5 := by
        dsimp only [st5, newG, Pure.mkRootMmapGroup]; rw [hcnt_sub]
      rw [heq5]; exact hnon_act
    have hphys_cap' : 4096 * st'.metaAreas.length +
        (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg := by
      dsimp only [st', Pure.insertRootMmapGroupState, st5, st4, newG, Pure.mkRootMmapGroup,
        physBudget', mapPages]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      dsimp only [Pure.GroupDesc.physBytes]
      rw [hmp_mul]
      exact (fun {m g p b2 lim : Nat} (hc : m + g + b2 ≤ lim) (hp : p ≤ b2) =>
        (by omega : m + (g + p) + (b2 - p) ≤ lim)) hphys_cap3 hpg_le_b2
    have hlast' : newG.lastIdx < 32 := by
      dsimp only [newG, Pure.mkRootMmapGroup]
      exact (fun {c : Nat} (h : c ≤ 32) => (by omega : c - 1 < 32)) hcnt32
    have hphys_hi' : physBudget' ≤ physBudget :=
      (fun {a b c : Nat} (h : b ≤ a) => (by omega : b - c ≤ a)) hphys_hi2
    have hslots_hi' : slotsBudget' ≤ slotsBudget :=
      (fun {a b : Nat} (h : b ≤ a) => (by omega : b - 2 ≤ a)) hslots_hi2
    have hx21_mask : BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 0x3f#32 = BitVec.ofNat 32 sc :=
      (by decide : ∀ s : Fin 48, BitVec.truncate 32 (BitVec.ofNat 64 s.val) &&& 0x3f#32 = BitVec.ofNat 32 s.val) ⟨sc, hsc⟩
    refine Entails.trans ?_
      (allocSlot_group_init_v4 (vg := vg) (fastSmall := fastSmall) (ctx := ctx)
        (st0 := st0) (st_in := st4) (st' := st') (prevGroups := st3.groups)
        (newG := newG) (w_flags0 := w_flags0) (x21 := BitVec.ofNat 64 sc)
        (physBudget := physBudget) (slotsBudget := slotsBudget)
        (physBudget' := physBudget') (slotsBudget' := slotsBudget') (F := F)
        hSym hsc rfl rfl rfl rfl hact_clamp.2 hlast' hmp52 rfl rfl hw_flags_hi hx21_mask
        hinv3_lens.1 hring3 rfl hok (allocSlotMetaMono_of_metaAreas_eq hmono3 rfl)
        hring'_sc hring'_lt htbl_st' hact_head hnon_act'
        (hextra_fn grpAddr) hphys_hi' hslots_hi' hphys_cap')
    rw [allocMetaStateSep_eq_mmap_split pl st4 physBudget' slotsBudget',
      mallocCtxMmapFrameSep_set_mc pl st3 mc', hmca, hmc_bv]
    sep_frame

private theorem allocSlot_root_mmap_extra {fastSmall : Bool}
    {sc req cnt cnt' pgLen physBudget slotsBudget physBudget2 slotsBudget2 : Nat}
    {st0 st1 st2 st3 : Pure.MallocngState} {m x5 : BitVec 64}
    (hinv0 : Pure.MallocngStateInv st0)
    (hrel1 : AllocSlotPreActRel st0 st1)
    (husg1 : st1.usageByClass = st0.usageByClass)
    (hmasks1 : ∀ (i : Nat) (h1 : i < st1.groups.length) (h0 : i < st0.groups.length),
      (st1.groups[i]'h1).availMask = (st0.groups[i]'h0).availMask ∧
      (st1.groups[i]'h1).freedMask = (st0.groups[i]'h0).freedMask)
    (hinv2 : Pure.MallocngStateInv st2)
    (ham2 : Pure.AllocMetaPostPure st1 st2 m)
    (hstep2 : AllocMetaCallStep fastSmall st1 st2 physBudget slotsBudget physBudget2 slotsBudget2)
    (hring2 : st2.activeRings[sc]? = some [])
    (hinv3 : Pure.MallocngStateInv st3)
    (hgrps3 : st3.groups = st2.groups) (hrings3 : st3.activeRings = st2.activeRings)
    (hmas3 : st3.metaAreas = st2.metaAreas) (hfmr3 : st3.freeMetaRing = st2.freeMetaRing)
    (husg3 : st3.usageByClass = st2.usageByClass) (havc3 : st3.availMetaCount = st2.availMetaCount)
    (hngid3 : st3.nextGroupId = st2.nextGroupId)
    (hpre : RootMmapPre sc req cnt' pgLen)
    (hreq_lt : req < Pure.MMAP_THRESHOLD) (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hrcnt : ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt)
    (hgt2048 : 2048 < cnt * Pure.sizeClassStride sc + 16)
    (h39_x5 : 39 ≤ sc → x5 = 0#64)
    (hchoice : RootMmapChoice sc req cnt cnt' pgLen x5)
    (higuard : RootCntInUseGuard sc req cnt cnt' pgLen (Pure.rootCntOverrideUsageBv st3 sc))
    (hmode_pre : if fastSmall then AllocSlotFastSmallPre sc req st0 physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget)
    (hphys_lo2 : physBudget - 4096 ≤ physBudget2) (hslots_lo2 : slotsBudget - 2 ≤ slotsBudget2) :
    pgLen ≤ physBudget2 ∧ 2 ≤ slotsBudget2 ∧
    (∀ grpAddr : BitVec 64,
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      AllocSlotExtraPost fastSmall sc req st0 (Pure.insertRootMmapGroupState st5 sc newG)
        st3.groups.length physBudget slotsBudget (physBudget2 - pgLen) (slotsBudget2 - 2)) := by
  rcases hpre with ⟨hsc7, hsc, hcnt1', hcnt32', hbranch⟩
  have hpre_full : RootMmapPre sc req cnt' pgLen := ⟨hsc7, hsc, hcnt1', hcnt32', hbranch⟩
  obtain ⟨hpg_mod, hmp_mul, hmp_pos, _, _, hpg_pos, _, _, hphys_pg, _, _⟩ :=
    rootMmap_page_props hpre_full hreq_lt
  have hgrps2 : st2.groups = st1.groups := ham2.2.2.1
  have husg2 : st2.usageByClass = st1.usageByClass := ham2.2.2.2.2.1
  have hngid2 : st2.nextGroupId = st1.nextGroupId := ham2.2.2.2.2.2.2.2.2.2.1
  have hall0_sc : ∀ g0 ∈ st0.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
    intro g0 hg0 hg0_sc
    obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
    have hi1 : i < st1.groups.length := hrel1.2.1.symm ▸ hi0
    have hi2 : i < st2.groups.length := hgrps2.symm ▸ hi1
    have h21 : st2.groups[i]'hi2 = st1.groups[i]'hi1 := by simp [hgrps2]
    have hc2 : (st2.groups[i]'hi2).sc = sc := by rw [h21, (hrel1.2.2.1 i hi1 hi0).2.1, hg0_sc]
    obtain ⟨hav2, hfm2, _⟩ := Pure.empty_ring_group_all_nonFree hinv2 hsc hring2 (List.getElem_mem hi2) hc2
    rw [h21, (hmasks1 i hi1 hi0).1] at hav2; rw [h21, (hmasks1 i hi1 hi0).2] at hfm2
    exact ⟨hav2, hfm2⟩
  have hextra10 := AllocSlotExtraPost_of_preActRel true sc req
    (gPos := 0) (physBudget := 0) (slotsBudget := 0) hrel1
  have hphys10 : (st1.groups.map Pure.GroupDesc.physBytes).sum = (st0.groups.map Pure.GroupDesc.physBytes).sum := by
    rcases hextra10.2.2.2.2.2.2.2.2 with ⟨_, hp, _, _⟩ | ⟨_, _, _, _, _, _, _, _, hs2, _⟩
    · exact hp
    · omega
  have hcnt_sub : (cnt' - 1) + 1 = cnt' := by omega
  have hng_dummy : ∀ grpAddr : BitVec 64,
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      newG.userAllocCount = 0 ∧ newG.physBytes = pgLen ∧ newG.groupId = st0.nextGroupId ∧
      (newG.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) = [] := by
    intro grpAddr st5 newG
    refine ⟨?_, hmp_mul, ?_, ?_⟩
    · unfold Pure.GroupDesc.userAllocCount Pure.slotUserAllocCount
      dsimp only [newG, Pure.mkRootMmapGroup]; simp
    · dsimp only [newG, Pure.mkRootMmapGroup, st5]
      rw [hngid3, hngid2, hrel1.2.2.2.2.2]
    · dsimp only [newG, Pure.mkRootMmapGroup]
      generalize (cnt' - 1) + 1 = len
      induction len with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
  have hpool_st' : ∀ grpAddr : BitVec 64, ∀ k, Pure.PoolStructInvWithInFlight st0 k →
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      Pure.PoolStructInvExceptAt (Pure.insertRootMmapGroupState st5 sc newG) st3.groups.length k := by
    intro grpAddr k hp0 st5 newG
    have hp2 := (hstep2.poolStructInvWithInFlight (hrel1.1 k hp0) ham2).1
    let st4 : Pure.MallocngState := { st3 with mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32 }
    have hinv4 : Pure.MallocngStateInv st4 :=
      (Pure.updateAuxCounters_inv hinv3 (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))
        hinv3.2.2.2.2.1 hinv3.2.2.2.2.2.1 hinv3.2.2.2.2.2.2.1).1
    have hp4 : Pure.PoolStructInvWithInFlight st4 (k + 1) :=
      ⟨fun s hs => by dsimp only [st4]; rw [husg3, hgrps3]; exact hp2.usage_sum s hs,
       fun g hg hf => by dsimp only [st4] at hg ⊢; rw [hgrps3] at hg ⊢; rw [hrings3]; exact hp2.all_free_ring g hg hf,
       fun g hg hm => by dsimp only [st4] at hg; rw [hgrps3] at hg; exact hp2.nested_sc_bound g hg hm,
       by dsimp only [st4]; rw [hmas3, hgrps3, hfmr3, havc3]; exact hp2.meta_supply,
       fun g hg pg hpg idx hp => by dsimp only [st4] at hg hpg; rw [hgrps3] at hg hpg; exact hp2.nested_gid_lt g hg pg hpg idx hp⟩
    have hins := (Pure.PoolStructInvExceptAt_insertRootMmapGroup (metaAddr := m) (groupAddr := grpAddr)
      (activeIdx := Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (hdr3 := none)
      hinv4 hp4 hsc (by dsimp only [st4]; rw [hrings3]; exact hring2) hmp_pos (by omega : cnt' - 1 < 32)).1
    have heq : Pure.insertRootMmapGroupState st5 sc newG =
        { Pure.insertRootMmapGroupState st4 sc
            (Pure.mkRootMmapGroup st4 m grpAddr sc (cnt' - 1)
              (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none) with
          usageByClass := st4.usageByClass.set sc
            (st4.usageByClass.getD sc 0#64 + BitVec.ofNat 64 ((cnt' - 1) + 1)) } := by
      dsimp only [st5, st4, newG, Pure.insertRootMmapGroupState, Pure.mkRootMmapGroup]
      rw [hcnt_sub]
    rw [heq]; exact hins
  have hbase_st' : ∀ grpAddr : BitVec 64,
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      let st' := Pure.insertRootMmapGroupState st5 sc newG
      Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st0 ∧
      Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st0 ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st0 gidLo) ∧
      st0.nextGroupId ≤ st'.nextGroupId ∧
      AllocSlotGroupsRel st0 st' := by
    intro grpAddr st5 newG st'
    obtain ⟨hua0, _, hgid_ng, hfilt0⟩ := hng_dummy grpAddr
    change newG.userAllocCount = 0 at hua0
    change newG.groupId = st0.nextGroupId at hgid_ng
    change (newG.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) = [] at hfilt0
    have hsl' : Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st0 := by
      unfold Pure.slottedUserAllocCount
      dsimp only [st', Pure.insertRootMmapGroupState, st5]
      rw [hgrps3, hgrps2, List.filter_append]
      have : (([newG].filter (·.sc < 48)).map Pure.GroupDesc.userAllocCount).sum = 0 := by
        unfold List.filter
        split
        · simp [hua0]
        · rfl
      rw [List.map_append, List.sum_append, this, Nat.add_zero]; exact hextra10.2.1
    have hmm' : Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st0 := by
      unfold Pure.mmap63UserAllocCount
      dsimp only [st', Pure.insertRootMmapGroupState, st5]
      rw [hgrps3, hgrps2, List.filter_append]
      have : (([newG].filter (·.sc == Pure.MMAP_SC)).map Pure.GroupDesc.userAllocCount).sum = 0 := by
        unfold List.filter
        split
        · simp [hua0]
        · rfl
      rw [List.map_append, List.sum_append, this, Nat.add_zero]; exact hextra10.2.2.1
    have hsla' : ∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo =
        Pure.slottedUserAllocCountAfter st0 gidLo := fun gidLo => by
      unfold Pure.slottedUserAllocCountAfter
      dsimp only [st', Pure.insertRootMmapGroupState, st5]
      rw [hgrps3, hgrps2, List.filter_append]
      have : (([newG].filter (fun g => decide (g.sc < 48 ∧ gidLo ≤ g.groupId))).map
          Pure.GroupDesc.userAllocCount).sum = 0 := by
        unfold List.filter
        split
        · simp [hua0]
        · rfl
      rw [List.map_append, List.sum_append, this, Nat.add_zero]; exact hextra10.2.2.2.1 gidLo
    refine ⟨hsl', hmm', hsla', ?_, ⟨?_, ?_⟩⟩
    · dsimp only [st', Pure.insertRootMmapGroupState, st5]
      rw [hngid3, hngid2, hrel1.2.2.2.2.2]; omega
    · intro g' hg'
      dsimp only [st', Pure.insertRootMmapGroupState, st5] at hg'
      rw [hgrps3, hgrps2, List.mem_append] at hg'
      rcases hg' with hg1 | hg_new
      · rcases hextra10.2.2.2.2.2.1.1 g' hg1 with h0 | hfresh
        · exact Or.inl h0
        · exact Or.inr hfresh
      · rw [List.mem_singleton] at hg_new; subst hg_new
        exact Or.inr ⟨by omega, hfilt0⟩
    · intro g0 hg0
      obtain ⟨g1, hg1, e1, e2, e3, e4, e5⟩ := hextra10.2.2.2.2.2.1.2 g0 hg0
      refine ⟨g1, ?_, e1, e2, e3, e4, e5⟩
      dsimp only [st', Pure.insertRootMmapGroupState, st5]
      rw [hgrps3, hgrps2, List.mem_append]
      exact Or.inl hg1
  cases fastSmall
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmode_pre
    have hneed4 : 4 ≤ Pure.allocSlotSlotsNeed sc := by
      unfold Pure.allocSlotSlotsNeed; omega
    have hpg_b2 : pgLen ≤ physBudget2 := by omega
    have hsl_b2 : 2 ≤ slotsBudget2 := by omega
    refine ⟨hpg_b2, hsl_b2, fun grpAddr => ?_⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := hbase_st' grpAddr
    refine ⟨hpool_st' grpAddr, c1, c2, c3, c4, c5, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, by omega, fun husg0 => ?_, ?_⟩
    · have hinUse2 : (st2.usageByClass.getD sc 0#64).toNat < 8 := by
        rw [husg2, husg1]; exact husg0 sc hsc hall0_sc
      obtain ⟨_, hbounds, _⟩ := root_branch_smallUsage_bounds hsc hinUse2 hrcnt hgt2048
      have hpg_max := root_smallUsage_pgLen_le_max hsc7 hsc hreq_sc hbounds hchoice
      refine root_smallUsage_cap_sub hphys_lo2 hpg_max fun h39_trim => ?_
      let gDummy := Pure.mkRootMmapGroup st3 m 0#64 sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      obtain ⟨hc_39_d, _, _⟩ :=
        allocSlot_root_fastSmall_cases (newG := gDummy) hsc7 hsc hreq_sc (fun _ _ _ => trivial)
          hbounds hgt2048 h39_x5 hchoice hpg_mod hpg_pos rfl rfl rfl
      obtain ⟨_, hpg_eq, _⟩ := hc_39_d h39_trim
      exact hpg_eq
    · let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      let st' := Pure.insertRootMmapGroupState st5 sc newG
      change Pure.AllocSlotOpenTrace sc req st0 st' physBudget slotsBudget
        (physBudget2 - pgLen) (slotsBudget2 - 2)
      have hgrel10 : Pure.GroupsSlotRel st0.groups st1.groups := ⟨hrel1.2.1, hrel1.2.2.1⟩
      have hpu10 : Pure.heapPhysUsed st1 = Pure.heapPhysUsed st0 := by
        unfold Pure.heapPhysUsed; rw [hrel1.2.2.2.1, hphys10]
      have hpu21 : Pure.heapPhysUsed st2 + physBudget2 = Pure.heapPhysUsed st1 + physBudget :=
        hstep2.heapPhysUsed_eq hgrps2
      have hpu'2 : Pure.heapPhysUsed st' = Pure.heapPhysUsed st2 + pgLen := by
        unfold Pure.heapPhysUsed; dsimp only [st', Pure.insertRootMmapGroupState, st5]
        rw [hmas3, hgrps3, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        change 4096 * st2.metaAreas.length + ((st2.groups.map Pure.GroupDesc.physBytes).sum + newG.physBytes) = _
        rw [show newG.physBytes = pgLen from hmp_mul]; omega
      have hmc10 : Pure.mappedGroupCount st1 = Pure.mappedGroupCount st0 :=
        hgrel10.filter_len_eq (fun g => decide (0 < g.mapPages)) (fun _ _ _ _ _ e4 _ _ => by rw [e4])
      have hsu10 : Pure.heapSlotsUsed st1 = Pure.heapSlotsUsed st0 := by
        unfold Pure.heapSlotsUsed; rw [hrel1.2.2.2.1, hmc10]
      have hsu21 : Pure.heapSlotsUsed st1 + slotsBudget ≤ Pure.heapSlotsUsed st2 + slotsBudget2 :=
        hstep2.heapSlotsUsed_le hgrps2
      have hsu'2 : Pure.heapSlotsUsed st' = Pure.heapSlotsUsed st2 + 2 := by
        unfold Pure.heapSlotsUsed Pure.mappedGroupCount
        dsimp only [st', Pure.insertRootMmapGroupState, st5]
        rw [hmas3, hgrps3, List.filter_append, List.length_append]
        have hng_f : ([newG].filter (fun g => decide (0 < g.mapPages))).length = 1 := by
          dsimp only [newG, Pure.mkRootMmapGroup]; simp [hmp_pos]
        rw [hng_f]; omega
      have hcnt_exact : cnt = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat := by
        unfold ReachableSlotCnt at hrcnt; rw [husg2, husg1] at hrcnt; exact hrcnt
      refine ⟨by omega, by omega,
        Pure.AllocSlotStepTrace.rootMmap (cnt' := cnt') (pgLen := pgLen)
          (prevGroups := st3.groups) (newG := newG)
          ⟨hsc7, hsc⟩ hreq_sc ⟨hcnt1', hcnt32'⟩ ⟨hmp_pos, hmp_mul⟩
          ⟨rfl, rfl, by dsimp only [newG, Pure.mkRootMmapGroup]; rw [hcnt_sub]⟩
          (hgrps3 ▸ hgrps2 ▸ hgrel10) rfl ⟨?_, ?_⟩ hall0_sc (hcnt_exact ▸ hgt2048) ?_⟩
      · rcases hstep2.metaSupplyStep with ⟨hma21, hcnt21⟩ | ⟨hf1, ha1, hma21, hf2, ha2⟩
        · exact Or.inl ⟨by dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [hmas3, hma21, hrel1.2.2.2.1],
            by dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [hfmr3, havc3, hcnt21, hrel1.2.2.2.2.1]⟩
        · have hzero0 : st0.freeMetaRing.length + st0.availMetaCount = 0 := by
            have h := hrel1.2.2.2.2.1; rw [hf1, ha1] at h; simpa using h.symm
          exact Or.inr ⟨List.eq_nil_of_length_eq_zero (by omega), by omega,
            by dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [hmas3, hma21, hrel1.2.2.2.1],
            by dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [hfmr3, hf2],
            by dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [havc3, ha2]⟩
      · intro k hp0
        have heff_eq : Pure.rootCntOverrideUsageBv st3 sc = Pure.rootCntOverrideUsageBv st0 sc := by
          unfold Pure.rootCntOverrideUsageBv; rw [husg3, husg2, husg1]
        have hge_u := Pure.rootCntOverrideUsageBv_ge_usage hinv0 hp0 hsc
        rw [← hcnt_exact]
        rcases higuard with hc_eq | ⟨hlt_u, _, _⟩ | hsingle
        · exact Or.inl hc_eq
        · rw [heff_eq] at hlt_u; exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr hsingle)
      · rw [← hcnt_exact]
        rcases hchoice with ⟨_, rfl, hpg⟩ | ⟨hlt, rfl, hpg⟩ | ⟨hge, ⟨c, hov, rfl, hpg⟩ | ⟨h16k, rfl, hpg⟩⟩
        · exact Or.inl ⟨Pure.GuardedCntOverride.to_isGuarded (Or.inl rfl), hpg⟩
        · exact Or.inr ⟨rfl, hpg, Or.inl (hpg ▸ hlt)⟩
        · exact Or.inl ⟨hov.to_isGuarded, hpg⟩
        · exact Or.inr ⟨rfl, hpg, Or.inr ⟨hpg ▸ hge, hpg ▸ h16k⟩⟩
  · have hmode_pre' : AllocSlotFastSmallPre sc req st0 physBudget slotsBudget := by
      simpa using hmode_pre
    rcases hmode_pre' with ⟨h0_usg, _, hmode_cases⟩
    rcases hstep2 with ⟨hma21, hfmr21, hpb2_eq, hsb2_eq⟩ | ⟨hf, _⟩
    · have hinUse2 : (st2.usageByClass.getD sc 0#64).toNat < 8 := by
        rw [husg2, husg1]; exact h0_usg sc hsc hall0_sc
      obtain ⟨_, hbounds, _⟩ := root_branch_smallUsage_bounds hsc hinUse2 hrcnt hgt2048
      let gDummy := Pure.mkRootMmapGroup st3 m 0#64 sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      obtain ⟨hc_39_d, hc_sw_d, hc_36_d⟩ :=
        allocSlot_root_fastSmall_cases (newG := gDummy) hsc7 hsc hreq_sc (fun _ _ _ => trivial)
          hbounds hgt2048 h39_x5 hchoice hpg_mod hpg_pos rfl rfl rfl
      have hbudg : pgLen ≤ physBudget2 ∧ 2 ≤ slotsBudget2 := by
        rcases hmode_cases with ⟨h39, hreq1, hlt_s, hpb, hsb⟩ |
          ⟨⟨hsw, hpb_imp⟩ | ⟨hsc32 | hsc36, hpb_imp⟩, hge_s, hsb⟩ | ⟨gPos0, hg0, rest0, hring0_ne, hmask0_ne⟩
        · obtain ⟨_, hpg_eq, _⟩ := hc_39_d ⟨h39, hreq1, hlt_s⟩; exact ⟨by omega, by omega⟩
        · have hpb := hpb_imp hall0_sc
          obtain ⟨_, _, _, _, _, _, hmax, _, _⟩ := hc_sw_d ⟨Or.inl hsw, hge_s⟩
          by_cases hsc23 : sc ≤ 23
          · simp only [hsc23, ↓reduceIte] at hpb
            have hle8k : Pure.maxSmallRootPhys sc ≤ 8192 :=
              (by decide : ∀ s : Fin 24, Pure.isSwissSmallChainSc s.val = true →
                Pure.maxSmallRootPhys s.val ≤ 8192) ⟨sc, by omega⟩ hsw
            exact ⟨by omega, by omega⟩
          · simp only [hsc23, ↓reduceIte] at hpb
            exact ⟨by omega, by omega⟩
        · have hpb := hpb_imp hall0_sc
          obtain ⟨_, _, _, _, _, _, hmax, _, _⟩ := hc_sw_d ⟨Or.inr hsc32, hge_s⟩; exact ⟨by omega, by omega⟩
        · have hpb := hpb_imp hall0_sc
          obtain ⟨_, _, _, hmax, _, _⟩ := hc_36_d ⟨hsc36, hge_s⟩
          rw [hsc36] at hpb; exact ⟨by omega, by omega⟩
        · have hg0_sc := group_sc_of_mem_activeRing hinv0 hg0 hring0_ne (List.Mem.head _)
          obtain ⟨ha, hf⟩ := hall0_sc _ (List.getElem_mem hg0) hg0_sc
          rw [ha, hf] at hmask0_ne; simp at hmask0_ne
      refine ⟨hbudg.1, hbudg.2, fun grpAddr => ?_⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := hbase_st' grpAddr
      refine ⟨hpool_st' grpAddr, c1, c2, c3, c4, c5, ?_⟩
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      let st' := Pure.insertRootMmapGroupState st5 sc newG
      change AllocSlotFastSmallPost sc req st0 st' st3.groups.length
        physBudget slotsBudget (physBudget2 - pgLen) (slotsBudget2 - 2)
      obtain ⟨_, hng_phys, hng_gid, _⟩ := hng_dummy grpAddr
      change newG.physBytes = pgLen at hng_phys
      change newG.groupId = st0.nextGroupId at hng_gid
      obtain ⟨hc_39, hc_sw, hc_36⟩ :=
        allocSlot_root_fastSmall_cases (newG := newG) hsc7 hsc hreq_sc (fun _ _ _ => trivial)
          hbounds hgt2048 h39_x5 hchoice hpg_mod hpg_pos rfl rfl rfl
      have hgPos_lt : st3.groups.length < st'.groups.length := by
        dsimp only [st', Pure.insertRootMmapGroupState, st5]; simp
      have hg_get? : st'.groups[st3.groups.length]? = some newG := by
        dsimp only [st', Pure.insertRootMmapGroupState, st5]
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have h1_meta := hrel1.2.2.2.2.1
      refine ⟨?_, ?_, Or.inr ⟨newG, ?_, hmp_pos, by omega,
        fun g0 hg0 hsc0 => hall0_sc g0 hg0 hsc0, ?_, ?_, by omega, by omega, ?_, ?_, ?_⟩⟩
      · dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [hmas3, hma21, hrel1.2.2.2.1]
      · dsimp only [st', Pure.insertRootMmapGroupState, st5]
        rw [List.length_append, List.length_singleton, hgrps3, hgrps2, hfmr3, havc3, hrel1.2.1]; omega
      · dsimp only [st', Pure.insertRootMmapGroupState, st5]; exact List.mem_append_right _ (List.Mem.head _)
      · intro g' hg' hmp'
        dsimp only [st', Pure.insertRootMmapGroupState, st5] at hg'
        rw [hgrps3, hgrps2, List.mem_append] at hg'
        rcases hg' with hg1 | hg_new
        · obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg1
          have hi0 : i < st0.groups.length := hrel1.2.1 ▸ hi1
          exact Or.inr ⟨st0.groups[i]'hi0, List.getElem_mem hi0, (hrel1.2.2.1 i hi1 hi0).1⟩
        · rw [List.mem_singleton] at hg_new; subst hg_new; exact Or.inl rfl
      · dsimp only [st', Pure.insertRootMmapGroupState, st5]
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          hgrps3, hgrps2, hphys10, hng_phys]
      · intro h39_in
        obtain ⟨_, _, s1, s2, s3, s4⟩ := hc_39 h39_in
        exact ⟨hgPos_lt, hg_get?, s1, s2, s3, s4⟩
      · intro hsw_in
        obtain ⟨s1, s2, s3, s4, s5, s6, _, _, s9⟩ := hc_sw hsw_in
        exact ⟨s1, s2, s3, s4, s5, s6, s9⟩
      · intro h36_in
        obtain ⟨s1, s2, s3, _, s5, s6 | ⟨s6a, s6b⟩⟩ := hc_36 h36_in
        · exact ⟨s1, s2, s3, s5, Or.inl s6⟩
        · exact ⟨s1, s2, s3, s5, Or.inr ⟨hgPos_lt, hg_get?, s6a, s6b⟩⟩
    · nomatch hf

/-- Full V4 root `mmap` branch from `alloc_slot+0x35c` (`blk 50`, matching `hcont_50` of
    `allocSlot_new_cnt_v4`), composing `step_bounces_seq_v4`, `step_override_v4`, and
    `allocSlot_new_mmap_v4`. -/
theorem allocSlot_new_root_v4 {vg : VaGranularity} {fastSmall : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {sc req cnt : Nat} {st0 st1 st2 : Pure.MallocngState} {m : BitVec 64}
    {physBudget slotsBudget physBudget2 slotsBudget2 : Nat}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hMmapCall : envCtx.calls asSymMmap ccId6_1 (mmapAnonRwZeroVmaV4Spec vg))
    (hsc7 : 7 ≤ sc) (hsc : sc < 48)
    (hreq_lt : req < Pure.MMAP_THRESHOLD) (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hinv0 : Pure.MallocngStateInv st0)
    (hrel1 : AllocSlotPreActRel st0 st1)
    (husg1 : st1.usageByClass = st0.usageByClass)
    (hmasks1 : ∀ (i : Nat) (h1 : i < st1.groups.length) (h0 : i < st0.groups.length),
      (st1.groups[i]'h1).availMask = (st0.groups[i]'h0).availMask ∧
      (st1.groups[i]'h1).freedMask = (st0.groups[i]'h0).freedMask)
    (hinv2 : Pure.MallocngStateInv st2) (hcarved2 : CarvedMetaOk st2 m)
    (ham2 : Pure.AllocMetaPostPure st1 st2 m)
    (hstep2 : AllocMetaCallStep fastSmall st1 st2 physBudget slotsBudget physBudget2 slotsBudget2)
    (hring2 : st2.activeRings[sc]? = some [])
    (hring_lt2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]?)
    (htbl2 : st2.allocTable = st0.allocTable)
    (hmono2 : Pure.AllocSlotMetaMono st0 st2)
    (hmode_pre : if fastSmall then AllocSlotFastSmallPre sc req st0 physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget)
    (hphys_lo2 : physBudget - 4096 ≤ physBudget2) (hphys_hi2 : physBudget2 ≤ physBudget)
    (hslots_lo2 : slotsBudget - 2 ≤ slotsBudget2) (hslots_hi2 : slotsBudget2 ≤ slotsBudget)
    (hphys_cap2 : 4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget2 ≤ maxHeapPhysInit vg)
    (hrcnt : ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt)
    (hgt2048 : 2048 < cnt * Pure.sizeClassStride sc + 16)
    (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hc1_27 : cnt = 1 → 27 ≤ sc) :
    (ctx ∗ allocaRes allocSlotFn.allocas ab ∗
      ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st2.groups ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab
        (allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab)
        (allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab)
        onExit 50
        [.int .w64 (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)),
          .int .w64 (st2.usageByClass.getD sc 0#64), .int .w64 4096#64,
          .int .w64 (BitVec.ofNat 64 (4 * cnt)), .int .w64 m,
          .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 sc),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
          .int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc))] := by
  let F_frame : SepProp := ctx ∗ allocaRes allocSlotFn.allocas ab ∗
    ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
    sepList (groupSepAt vg) st2.groups ∗ F
  refine Entails.trans (Q := allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ F_frame)
    (by dsimp only [F_frame]; sep_frame) ?_
  refine step_bounces_seq_v4 hSym hinv2 hsc7 hsc
    fun st3 x5 x7 hinv3 hgrps3 hrings3 htbl3 hmas3 hfmr3 hinit3 husg3 havc3 hngid3 _ h39_x5 => ?_
  rw [← husg3]
  refine step_override_v4 hSym hsc7 hsc hreq_lt hreq_sc hcnt1 hcnt32 hprod hc1_27
    fun cnt' pgLen hpre hchoice higuard => ?_
  obtain ⟨hpg_b2, hsl_b2, hextra_fn⟩ :=
    allocSlot_root_mmap_extra hinv0 hrel1 husg1 hmasks1 hinv2 ham2 hstep2 hring2
      hinv3 hgrps3 hrings3 hmas3 hfmr3 husg3 havc3 hngid3 hpre hreq_lt hreq_sc
      hrcnt hgt2048 (fun h => (h39_x5 h).1) hchoice higuard hmode_pre hphys_lo2 hslots_lo2
  refine Entails.trans (Q := ctx ∗ allocaRes allocSlotFn.allocas ab ∗
      ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st3 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st3.groups ∗ F)
    (by dsimp only [F_frame]; rw [hgrps3]; sep_frame) ?_
  exact allocSlot_new_mmap_v4 hSym hMmapCall hpre hreq_lt hreq_sc hinv3
    (CarvedMetaOk.of_aux_eq hcarved2 hinit3 hmas3 hfmr3 hgrps3)
    (by rw [hrings3]; exact hring2)
    (fun k hk => by rw [hrings3]; exact hring_lt2 k hk)
    (htbl3.trans htbl2) (allocSlotMetaMono_of_metaAreas_eq hmono2 hmas3)
    hpg_b2 hsl_b2 hphys_hi2 hslots_hi2 hextra_fn
    (by rw [hmas3, hgrps3]; exact hphys_cap2)

end VerifiedLibraries.Mallocng

end

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewCntBase
public import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Slot-Count Selection & Auxiliary Counter Updates in `alloc_slot` (`AllocSlotNewCnt`)

ProofLib V4 verification of `alloc_slot` blocks `35..36, 50..53, 57..59, 67..69`
(`__malloc_alloc_meta` call, `small_cnt_tab` / `med_cnt_tab` dispatch, and `bounces` /
`unmap_seq` / `seq` updates), connecting empty-ring entry (`blk 35`, `0x280`) to either:
- nested parent-slot carving at `blk 89` (`0x664`), or
- root `mmap` count overrides at `blk 60` (`0x3f0`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open CcTable
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4

/-! ## 1. Pre-`mmap` Count & Page-Aligned Length Helpers -/

/-- Pre-`mmap` count and page-aligned byte-length invariant produced at `alloc_slot+0x43c`
    (`x20 = cnt`, `x26 = pgLen`), consumed by `AllocSlotNewMmap`. -/
@[expose] def RootMmapPre (sc req cnt pgLen : Nat) : Prop :=
  7 ≤ sc ∧ sc < 48 ∧ 1 ≤ cnt ∧ cnt ≤ 32 ∧
  ((cnt * Pure.sizeClassStride sc ≤ 0xfffff ∧
      pgLen = Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16) ∧
      (cnt = 1 → 27 ≤ sc)) ∨
    (cnt = 1 ∧ 28 ≤ sc ∧ pgLen = Arm64.Process.pageAlignUp (req + 20)))

theorem pageAlignUp_bv64 {m k : Nat} (hpos : 1 ≤ m + k) (hbnd : m + k ≤ 1048576) :
    ((0#64 - BitVec.ofNat 64 k - BitVec.ofNat 64 m) &&& (0x1000#64 - 1#64)) +
      (BitVec.ofNat 64 m + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 (Arm64.Process.pageAlignUp (m + k)) := by
  have hmask : (0x1000#64 : BitVec 64) - 1#64 = BitVec.ofNat 64 (2 ^ 12 - 1) := rfl
  have hsub : 0#64 - BitVec.ofNat 64 k - BitVec.ofNat 64 m = 0#64 - BitVec.ofNat 64 (m + k) := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add (n := 64), Nat.add_comm k m]
  rw [hmask, hsub, ← BitVec.ofNat_add (n := 64) m k]
  have hand_mod : ((0#64 - BitVec.ofNat 64 (m + k)) &&& BitVec.ofNat 64 (2 ^ 12 - 1)).toNat =
      (0#64 - BitVec.ofNat 64 (m + k)).toNat % 4096 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.and_two_pow_sub_one_eq_mod _ 12
  let M := 2 ^ 64
  have hM_mod : M % 4096 = 0 := by decide
  have hM_gt : 2097152 < M := by decide
  have hneg_mod : (0#64 - BitVec.ofNat 64 (m + k)).toNat % 4096 = (4096 - (m + k) % 4096) % 4096 := by
    have hto : (0#64 - BitVec.ofNat 64 (m + k)).toNat = M - (m + k) := by
      rw [BitVec.toNat_sub]; change (M - (m + k) % M + 0) % M = M - (m + k)
      rw [Nat.mod_eq_of_lt (by omega : m + k < M), Nat.add_zero,
          Nat.mod_eq_of_lt (by omega : M - (m + k) < M)]
    rw [hto]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hand_mod, hneg_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (((4096 - (m + k) % 4096) % 4096 + (m + k) % M) % M) = Arm64.Process.pageAlignUp (m + k) % M
  rw [Nat.mod_eq_of_lt (by omega : m + k < M)]
  have hpg : (4096 - (m + k) % 4096) % 4096 + (m + k) = Arm64.Process.pageAlignUp (m + k) := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  rw [hpg]

theorem cnt_override_570_prod {sc c : Nat} (hsc : sc < 48)
    (hc : (sc % 4 = 0 ∧ (c = 3 ∨ c = 5)) ∨ (sc % 4 = 1 ∧ c = 2) ∨ (sc % 4 = 2 ∧ c = 3)) :
    c * Pure.sizeClassStride sc ≤ 0xfffff := by
  obtain ⟨h0, h1, h2⟩ := (by decide : ∀ s : Fin 48,
      (s.val % 4 = 0 → 5 * Pure.sizeClassStride s.val ≤ 0xfffff) ∧
      (s.val % 4 = 1 → 2 * Pure.sizeClassStride s.val ≤ 0xfffff) ∧
      (s.val % 4 = 2 → 3 * Pure.sizeClassStride s.val ≤ 0xfffff)) ⟨sc, hsc⟩
  dsimp only at h0 h1 h2
  rcases hc with ⟨hm0, rfl | rfl⟩ | ⟨hm1, rfl⟩ | ⟨hm2, rfl⟩
  · have := h0 hm0; omega
  · exact h0 hm0
  · exact h1 hm1
  · exact h2 hm2

/-! ## 2. Entry at `blk 35` (`__malloc_alloc_meta` + Count Selection) -/

/-- Opaque bundle of all `allocMetaStateSepAt` atoms other than `usage_by_class[sc]`. -/
@[expose, irreducible] def mallocCtxNonUsageSepAt (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (sc physBudget slotsBudget : Nat) : SepProp :=
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  mallocCtxHeadSep ctxAddr st ∗
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  mallocCtxMidSep ctxAddr st ∗
  mallocCtxActiveSep ctxAddr st ∗
  mallocCtxUsageRestSep ctxAddr st sc ∗
  mallocCtxUnmapSep ctxAddr st ∗
  mallocCtxBouncesSep ctxAddr st ∗
  ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗
  mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget

abbrev mallocCtxNonUsageSep (pl : LinkPlacement) (st : Pure.MallocngState)
    (sc physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxNonUsageSepAt .gib64 pl st sc physBudget slotsBudget

theorem allocMetaStateSep_eq_usage_split {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState)
    {sc : Nat} (hsc : sc < 48) (physBudget slotsBudget : Nat) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full
        (st.usageByClass.getD sc 0#64) ∗
        mallocCtxNonUsageSepAt vg pl st sc physBudget slotsBudget) := by
  rw [allocMetaStateSep_eq_slotFields pl st physBudget slotsBudget]
  rw [mallocCtxUsageSep_extract (pl.atomAddr malloc_contextAtom.id) st hsc]
  unfold mallocCtxNonUsageSepAt; dsimp only; sep_perm

/-- Combined postcondition of `__malloc_alloc_meta` across both `fastOnly = true` and `fastOnly = false`
    dispatched on `st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount`. -/
@[expose] def AllocMetaCallStep (fastOnly : Bool) (st1 st2 : Pure.MallocngState)
    (physB1 slotsB1 physB2 slotsB2 : Nat) : Prop :=
  (st2.metaAreas.length = st1.metaAreas.length ∧
    st2.freeMetaRing.length + st2.availMetaCount + 1 = st1.freeMetaRing.length + st1.availMetaCount ∧
    physB2 = physB1 ∧
    slotsB2 = slotsB1) ∨
  (fastOnly = false ∧
    st1.freeMetaRing = [] ∧
    st1.availMetaCount = 0 ∧
    st2.metaAreas.length = st1.metaAreas.length + 1 ∧
    st2.freeMetaRing = [] ∧
    st2.availMetaCount = 100 ∧
    4096 + physB2 = physB1 ∧
    physB1 - 4096 ≤ physB2 ∧
    physB2 ≤ physB1 ∧
    slotsB1 - 2 ≤ slotsB2 ∧
    slotsB2 ≤ slotsB1)

theorem AllocMetaCallStep.metaSupplyStep {fastOnly : Bool}
    {st1 st2 : Pure.MallocngState} {physB1 slotsB1 physB2 slotsB2 : Nat}
    (hstep : AllocMetaCallStep fastOnly st1 st2 physB1 slotsB1 physB2 slotsB2) :
    Pure.MetaSupplyStep st1 st2 := by
  rcases hstep with ⟨hma, hfm, _, _⟩ | ⟨_, hf0, hav0, hma, hf2, hav', _, _, _, _, _⟩
  · exact Or.inl ⟨hma, hfm⟩
  · exact Or.inr ⟨hf0, hav0, hma, hf2, hav'⟩

theorem AllocMetaCallStep.heapPhysUsed_eq {fastOnly : Bool}
    {st1 st2 : Pure.MallocngState} {physB1 slotsB1 physB2 slotsB2 : Nat}
    (hgrps : st2.groups = st1.groups)
    (hstep : AllocMetaCallStep fastOnly st1 st2 physB1 slotsB1 physB2 slotsB2) :
    Pure.heapPhysUsed st2 + physB2 = Pure.heapPhysUsed st1 + physB1 := by
  unfold Pure.heapPhysUsed
  rw [hgrps]
  rcases hstep with ⟨hma, _, hp_eq, _⟩ | ⟨_, _, _, hma, _, _, hp_ex, _, _, _, _⟩ <;> omega

theorem AllocMetaCallStep.heapSlotsUsed_le {fastOnly : Bool}
    {st1 st2 : Pure.MallocngState} {physB1 slotsB1 physB2 slotsB2 : Nat}
    (hgrps : st2.groups = st1.groups)
    (hstep : AllocMetaCallStep fastOnly st1 st2 physB1 slotsB1 physB2 slotsB2) :
    Pure.heapSlotsUsed st1 + slotsB1 ≤ Pure.heapSlotsUsed st2 + slotsB2 := by
  unfold Pure.heapSlotsUsed Pure.mappedGroupCount
  rw [hgrps]
  rcases hstep with ⟨hma, _, _, hs_eq⟩ | ⟨_, _, _, hma, _, _, _, _, _, hs_lo, _⟩ <;> omega

theorem AllocMetaCallStep.poolStructInvWithInFlight {fastOnly : Bool}
    {st1 st2 : Pure.MallocngState} {m : BitVec 64}
    {physB1 slotsB1 physB2 slotsB2 k : Nat}
    (hp : Pure.PoolStructInvWithInFlight st1 k)
    (ham : Pure.AllocMetaPostPure st1 st2 m)
    (hstep : AllocMetaCallStep fastOnly st1 st2 physB1 slotsB1 physB2 slotsB2) :
    Pure.PoolStructInvWithInFlight st2 (k + 1) ∧
    Pure.slottedUserAllocCount st2 = Pure.slottedUserAllocCount st1 ∧
    Pure.mmap63UserAllocCount st2 = Pure.mmap63UserAllocCount st1 ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st2 gidLo = Pure.slottedUserAllocCountAfter st1 gidLo) := by
  refine AllocMetaPostPure_poolStructInvWithInFlight hp ham ?_
  rcases hstep with ⟨hma, hfm, _, _⟩ | ⟨_, hf0, hav0, hma, hf2, hav', _, _, _, _, _⟩
  · exact Or.inl ⟨hma, hfm⟩
  · exact Or.inr ⟨hav0, hma, by rw [hf0, hf2], hav'⟩

/-- V4 call specification for `__malloc_alloc_meta` (`0` args, `1` return in `x0`). -/
@[expose] def allocMetaV4Spec (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (useFast : Bool) : V4CallSpec SepProp where
  cc := ccId0_1
  pre args := ⌜args = []⌝ ∗ (allocMetaSpecAt vg pl st physBudget slotsBudget useFast).pre {}
  post _ rets :=
    match rets with
    | [.int .w64 rv] => (allocMetaSpecAt vg pl st physBudget slotsBudget useFast).post {} { x0 := rv }
    | _ => ⌜False⌝

private theorem sizeClassUnits_lsl4_64 {sc : Nat} (hsc : sc < 48) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) <<< 4) =
      BitVec.ofNat 64 (Pure.sizeClassStride sc)) ∧
    ((BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) &&& 0xffff#64) <<< 4 =
      BitVec.ofNat 64 (Pure.sizeClassStride sc)) :=
  (by decide : ∀ s : Fin 48,
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits s.val))) <<< 4) =
      BitVec.ofNat 64 (Pure.sizeClassStride s.val)) ∧
    ((BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits s.val)) &&& 0xffff#64) <<< 4 =
      BitVec.ofNat 64 (Pure.sizeClassStride s.val))) ⟨sc, hsc⟩

private theorem sc_gt8_flag_equiv {sc : Nat} (hsc : sc < 48) :
    let v := BitVec.truncate 32 (BitVec.ofNat 64 sc)
    (!(v - 8#32 == 0#32) && !((v - 8#32).slt 0#32 !=
      evalOvfPred OvfPred.subS W.w32 v 8#32)) = decide (9 ≤ sc) :=
  (by decide : ∀ s : Fin 48,
    let v := BitVec.truncate 32 (BitVec.ofNat 64 s.val)
    (!(v - 8#32 == 0#32) && !((v - 8#32).slt 0#32 !=
      evalOvfPred OvfPred.subS W.w32 v 8#32)) = decide (9 ≤ s.val)) ⟨sc, hsc⟩

/-- Steps `alloc_slot+0x280 .. 0x358` + `0x3b0 .. 0x3d0` (`blk 35 -> call __malloc_alloc_meta ->
    blk 36 -> blk 37/40 -> blk 47 -> blk 89 | blk 50`), matching `hcont_280` of `allocSlot_dequeue_v4`. -/
theorem allocSlot_new_cnt_v4 {vg : VaGranularity} {fastOnly : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {sc req : Nat} {st0 st1 : Pure.MallocngState} {physBudget' slotsBudget' : Nat}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hro_sc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hro_sm : ctx ⊢ RODataAtomLoaded small_cnt_tabAtom pl)
    (hro_med : ctx ⊢ RODataAtomLoaded med_cnt_tabAtom pl)
    (hlibc_pg : ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64)
    (hAllocMetaCall : ∀ (useFast : Bool),
      envCtx.calls asSymAllocMeta ccId0_1 (allocMetaV4Spec vg pl st1 physBudget' slotsBudget' useFast))
    (hsc : sc < 48)
    (hinv1 : Pure.MallocngStateInv st1) (hring1 : st1.activeRings[sc]? = some [])
    (hring_lt1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (htbl1 : st1.allocTable = st0.allocTable) (hmono1 : Pure.AllocSlotMetaMono st0 st1)
    (ham_budget : if fastOnly then st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount
      else 16384 ≤ physBudget' ∧ 4 ≤ slotsBudget' ∧ metaShiftGuardAt vg st1 0)
    (hphys_cap1 : 4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget' ≤ maxHeapPhysInit vg)
    (hcont_89 : ∀ (st2 : Pure.MallocngState) (m : BitVec 64)
      (cnt physBudget2 slotsBudget2 : Nat),
      Pure.MallocngStateInv st2 → CarvedMetaOk st2 m →
      Pure.AllocMetaPostPure st1 st2 m →
      AllocMetaCallStep fastOnly st1 st2 physBudget' slotsBudget' physBudget2 slotsBudget2 →
      st2.groups = st1.groups → st2.activeRings[sc]? = some [] →
      (∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]?) →
      st2.allocTable = st0.allocTable → Pure.AllocSlotMetaMono st0 st2 →
      physBudget' - 4096 ≤ physBudget2 → physBudget2 ≤ physBudget' →
      slotsBudget' - 2 ≤ slotsBudget2 → slotsBudget2 ≤ slotsBudget' →
      4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget2 ≤ maxHeapPhysInit vg →
      ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt →
      2 ≤ cnt → cnt ≤ 31 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048 →
      (ctx ∗ ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
        allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st2.groups ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 89
          [.int .w64 (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)), .int .w64 m,
            .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
            .int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId)),
            .int .w64 (BitVec.ofNat 64 cnt)])
    (hcont_50 : ∀ (st2 : Pure.MallocngState) (m : BitVec 64)
      (cnt physBudget2 slotsBudget2 : Nat),
      Pure.MallocngStateInv st2 → CarvedMetaOk st2 m →
      Pure.AllocMetaPostPure st1 st2 m →
      AllocMetaCallStep fastOnly st1 st2 physBudget' slotsBudget' physBudget2 slotsBudget2 →
      st2.groups = st1.groups → st2.activeRings[sc]? = some [] →
      (∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]?) →
      st2.allocTable = st0.allocTable → Pure.AllocSlotMetaMono st0 st2 →
      physBudget' - 4096 ≤ physBudget2 → physBudget2 ≤ physBudget' →
      slotsBudget' - 2 ≤ slotsBudget2 → slotsBudget2 ≤ slotsBudget' →
      4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget2 ≤ maxHeapPhysInit vg →
      ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt →
      2048 < cnt * Pure.sizeClassStride sc + 16 →
      7 ≤ sc → 1 ≤ cnt → cnt ≤ 32 → cnt * Pure.sizeClassStride sc ≤ 0xfffff → (cnt = 1 → 27 ≤ sc) →
      (ctx ∗ ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
        allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st2.groups ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 50
          [.int .w64 (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)),
            .int .w64 (st2.usageByClass.getD sc 0#64), .int .w64 4096#64,
            .int .w64 (BitVec.ofNat 64 (4 * cnt)), .int .w64 m,
            .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
            .int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
            .int .w64 (BitVec.ofNat 64 req),
            .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc))]) :
    (ctx ∗ allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' ∗
      sepList (groupSepAt vg) st1.groups ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 35
        [.int .w64 (BitVec.ofNat 64 sc),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 req)] := by
  have hsc_id : malloc_size_classesAtom.id = malloc_size_classesAtomId := rfl
  have hmca_id : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hsymSc : arm64V4Arch.symAddr envCtx 11 = pl.atomAddr malloc_size_classesAtomId := hSym.symSc
  have hlsl1 : (BitVec.ofNat 64 sc) <<< 1 = BitVec.ofNat 64 (2 * sc) :=
    (by decide : ∀ s : Fin 48, (BitVec.ofNat 64 s.val) <<< 1 = BitVec.ofNat 64 (2 * s.val)) ⟨sc, hsc⟩
  have hro_u16 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc))
      .discarded (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) := by
    rw [← hsc_id]; exact Entails.trans hro_sc (roData_sizeClass_u16 hsc)
  -- `blk 35`: load `size_classes[sc]`, compute stride, call `__malloc_alloc_meta`
  wp_erased_enter
  wp_erased_pure
  rw [hsymSc, bv64_pageOf_add_lo12, hlsl1]
  refine ShallowHelpers.wpOps_load_u16_ro_erased hro_u16 rfl ?_
  wp_erased_pure
  generalize huf_eq : decide (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount) = useFast
  refine Entails.trans
    (Q := (allocMetaV4Spec vg pl st1 physBudget' slotsBudget' useFast).pre [] ∗
      (ctx ∗ sepList (groupSepAt vg) st1.groups ∗ F)) ?_
    (ShallowHelpers.wpOps_cons_call_1_erased (argVars := [])
      (spec := allocMetaV4Spec vg pl st1 physBudget' slotsBudget' useFast)
      (QPost := fun rv => (allocMetaSpecAt vg pl st1 physBudget' slotsBudget' useFast).post {} { x0 := rv })
      (hAllocMetaCall useFast) (fun _ => Entails.rfl)
      (fun rets hne => by
        dsimp only [allocMetaV4Spec]
        cases rets with
        | nil => exact Entails.rfl
        | cons r rs =>
          cases r with
          | int w v =>
            cases w <;> cases rs <;> try exact Entails.rfl
            exfalso; exact hne v rfl
          | _ => exact Entails.rfl)
      fun m => ?_)
  · dsimp only [allocMetaV4Spec, allocMetaSpecAt]
    cases useFast
    · dsimp only
      have hnot : ¬ (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount) := of_decide_eq_false huf_eq
      cases fastOnly with
      | true => exfalso; exact hnot (by simpa using ham_budget)
      | false =>
        obtain ⟨hp_ge, hs_ge, hmguard1⟩ :
            16384 ≤ physBudget' ∧ 4 ≤ slotsBudget' ∧ metaShiftGuardAt vg st1 0 := by
          simpa using ham_budget
        have _ : Pure.MallocngStateInv st1 ∧ 16384 ≤ physBudget' ∧ 4 ≤ slotsBudget' ∧
            4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
              physBudget' ≤ maxHeapPhysInit vg ∧
            metaShiftGuardAt vg st1 0 := ⟨hinv1, hp_ge, hs_ge, hphys_cap1, hmguard1⟩
        sep_frame
    · dsimp only
      have _ : Pure.MallocngStateInv st1 ∧ (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount) ∧
          4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
            physBudget' ≤ maxHeapPhysInit vg := ⟨hinv1, of_decide_eq_true huf_eq, hphys_cap1⟩
      sep_frame
  · -- Unpack `__malloc_alloc_meta` postcondition
    dsimp only [allocMetaSpecAt]
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun st2 => sepExists_elim fun physBudget2 => sepExists_elim fun slotsBudget2 => ?_
    refine Entails.trans (by sep_frame :
      ((⌜Pure.AllocMetaPostPure st1 st2 m ∧
          physBudget' - 4096 ≤ physBudget2 ∧ physBudget2 ≤ physBudget' ∧
          slotsBudget' - 2 ≤ slotsBudget2 ∧ slotsBudget2 ≤ slotsBudget' ∧
          4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
            physBudget2 ≤ maxHeapPhysInit vg⌝ ∗
        ⌜AllocMetaStepOutcome useFast st1 st2 physBudget' slotsBudget' physBudget2 slotsBudget2⌝ ∗
        ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
        allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2) ∗
        ctx ∗ sepList (groupSepAt vg) st1.groups ∗ F) ⊢
      ⌜Pure.AllocMetaPostPure st1 st2 m ∧
          physBudget' - 4096 ≤ physBudget2 ∧ physBudget2 ≤ physBudget' ∧
          slotsBudget' - 2 ≤ slotsBudget2 ∧ slotsBudget2 ≤ slotsBudget' ∧
          4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
            physBudget2 ≤ maxHeapPhysInit vg⌝ ∗
      ⌜AllocMetaStepOutcome useFast st1 st2 physBudget' slotsBudget' physBudget2 slotsBudget2⌝ ∗
      (ctx ∗ ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
        allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st1.groups ∗ F)) ?_
    refine pure_sepConj_elim_left ?_
    rintro ⟨hpost_am, hphys_lo2, hphys_hi2, hslots_lo2, hslots_hi2, hphys_cap2⟩
    refine pure_sepConj_elim_left fun hstep_raw => ?_
    have hstep_am : AllocMetaCallStep fastOnly st1 st2 physBudget' slotsBudget' physBudget2 slotsBudget2 := by
      rcases hstep_raw with ⟨_, hma, hfm, hp_eq, hs_eq⟩ | ⟨huf_false, hma, hfm, hav', hp1, hp2, hs1, hs2, hf0, hav0, hp_ex⟩
      · exact Or.inl ⟨hma, hfm, hp_eq, hs_eq⟩
      · have hnot : ¬ (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount) :=
          of_decide_eq_false (huf_eq.trans huf_false)
        have hfo : fastOnly = false := by
          cases fastOnly with
          | false => rfl
          | true => exfalso; exact hnot (by simpa using ham_budget)
        exact Or.inr ⟨hfo, hf0, hav0, hma, hfm.trans hf0, hav', hp_ex, hp1, hp2, hs1, hs2⟩
    have hcarved := CarvedMetaOk.of_allocMeta hpost_am
    have hgrps2 : st2.groups = st1.groups := hpost_am.2.2.1
    have hring2 : st2.activeRings[sc]? = some [] := by rw [hpost_am.2.2.2.1]; exact hring1
    have hring_lt2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
      rw [hpost_am.2.2.2.1]; exact hring_lt1 k hk
    have htbl2 : st2.allocTable = st0.allocTable := (AllocMetaPostPure_allocTable_eq hpost_am).trans htbl1
    rw [← hgrps2]
    wp_erased_pure
    wp_erased_term
    have hm_ne : (m == 0#64) = false := beq_eq_false_iff_ne.mpr hcarved.nz
    simp only [hm_ne, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.zero_or, bv64_pageOf_eq, (sizeClassUnits_lsl4_64 hsc).1, (sizeClassUnits_lsl4_64 hsc).2]
    -- `blk 36`: load `__libc.page_size` (`4096#64`) & `ctx.usage_by_class[sc]`, branch on `9 ≤ sc`
    wp_erased_enter
    wp_erased_pure
    have hsymCtx : arm64V4Arch.symAddr envCtx 10 = pl.atomAddr malloc_contextAtomId := hSym.symCtx
    have hsymLibc : arm64V4Arch.symAddr envCtx 15 = pl.symAddr "__libc" := hSym.symLibc
    rw [hsymCtx, hsymLibc, bv64_pageOf_add_lo12', bv64_pageOf_add_lo12]
    refine ShallowHelpers.wpOps_load_u64_ro_erased hlibc_pg rfl ?_
    wp_erased_pure
    have husage_off : (BitVec.ofNat 64 sc + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * sc) :=
      (by decide : ∀ s : Fin 48, (BitVec.ofNat 64 s.val + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * s.val)) ⟨sc, hsc⟩
    rw [husage_off, allocMetaStateSep_eq_usage_split pl st2 hsc physBudget2 slotsBudget2, hmca_id]
    wp_erased_load
    wp_erased_pure
    wp_erased_term
    let F_post : SepProp :=
      ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st2.groups ∗ F
    refine Entails.trans (Q := ctx ∗ F_post)
      (by dsimp only [F_post]; rw [allocMetaStateSep_eq_usage_split pl st2 hsc physBudget2 slotsBudget2, hmca_id]; sep_frame) ?_
    have h_join : ∀ cnt : Nat, 1 ≤ cnt → cnt ≤ 32 → cnt * Pure.sizeClassStride sc ≤ 0xfffff →
        (sc ≤ 8 → 4 ≤ cnt ∧ cnt ≤ 31) → (sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048) →
        (9 ≤ sc → sc ≤ 26 → sc % 4 < 3 → 3 ≤ cnt) →
        (if sc ≤ 8 then
           cnt = (Pure.smallCntTabBytes.getD
             (3 * sc + Pure.exactSmallCntIdx sc (st2.usageByClass.getD sc 0#64).toNat) 0#8).toNat
         else cnt = medHalve2Nat (Pure.sizeClassStride sc) 5
           (medHalve1Nat (st2.usageByClass.getD sc 0#64).toNat 5
             ((Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat))) →
        (ctx ∗ F_post) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 47
          [.int .w64 (st2.usageByClass.getD sc 0#64), .int .w64 4096#64, .int .w64 m,
            .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
            .int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
            .int .w64 (BitVec.ofNat 64 req),
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId)),
            .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc))] := by
      intro cnt hc1 hc32 hprod hsm hfit6 hmed3 hreach0
      have mk_reach : ∀ cnt',
          cnt' = (if cnt == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else cnt) →
          ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt' := by
        intro cnt' hcnt'_eq
        unfold ReachableSlotCnt Pure.exactAllocSlotCnt
        by_cases hle8 : sc ≤ 8
        · have hc4 := (hsm hle8).1
          have hne1 : (cnt == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hce : cnt' = cnt := by rw [hcnt'_eq, hne1]; simp
          simp only [hle8, ↓reduceIte, hce]
          simpa [hle8] using hreach0
        · simp only [hle8, ↓reduceIte, Pure.allocSlotCnt, Pure.allocSlotBaseCnt]
          have hcm : cnt = medHalve2Nat (Pure.sizeClassStride sc) 5
              (medHalve1Nat (st2.usageByClass.getD sc 0#64).toNat 5
                ((Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat)) := by
            simpa [hle8] using hreach0
          rw [← medHalve1Nat_eq_pure, ← medHalve2Nat_eq_pure, ← hcm]
          exact hcnt'_eq
      refine step_join_v4 hsc hc1 hc32 hprod hsm hfit6 hmed3
        (fun cnt' hcnt'_eq hc2' hc31' hfit' =>
          hcont_89 st2 m cnt' physBudget2 slotsBudget2 hpost_am.1 hcarved hpost_am hstep_am
            hgrps2 hring2 hring_lt2 htbl2 (hmono1.trans hpost_am.metaMono)
            hphys_lo2 hphys_hi2 hslots_lo2 hslots_hi2 hphys_cap2 (mk_reach cnt' hcnt'_eq) hc2' hc31' hfit')
        (fun cnt' hcnt'_eq hsc7 hc1' hc32' hprod' hc1_27 hgt' =>
          hcont_50 st2 m cnt' physBudget2 slotsBudget2 hpost_am.1 hcarved hpost_am hstep_am
            hgrps2 hring2 hring_lt2 htbl2 (hmono1.trans hpost_am.metaMono)
            hphys_lo2 hphys_hi2 hslots_lo2 hslots_hi2 hphys_cap2 (mk_reach cnt' hcnt'_eq) hgt' hsc7
            hc1' hc32' hprod' hc1_27)
    rw [sc_gt8_flag_equiv hsc]
    by_cases hsc9 : 9 ≤ sc
    · simp only [hsc9, decide_true, ↓reduceIte]
      refine step_med_v4 hSym hro_med hsc fun cnt hc1 hc32 hprod hmed3 hcnt_eq => ?_
      have hnot8 : ¬ sc ≤ 8 := by omega
      exact h_join cnt hc1 hc32 hprod (fun h => by omega) (fun h => by omega) (fun _ => hmed3)
        (by simp only [hnot8, ↓reduceIte]; exact hcnt_eq)
    · simp only [hsc9, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hsc8 : sc ≤ 8 := by omega
      refine step_small_v4 hSym hro_sm hsc8 fun j hj hj_eq => ?_
      obtain ⟨hb_lo, hb_hi, hb_prod, hb_fit6⟩ := smallCntTab_entry_bounds hsc8 hj
      have hzext : (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).zeroExtend 64 =
          BitVec.ofNat 64 (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).toNat :=
        (by decide : ∀ k : Fin 27, (Pure.smallCntTabBytes.getD k.val 0#8).zeroExtend 64 =
          BitVec.ofNat 64 (Pure.smallCntTabBytes.getD k.val 0#8).toNat) ⟨3 * sc + j, by omega⟩
      rw [hzext]
      exact h_join (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).toNat (by omega) (by omega)
        hb_prod (fun _ => ⟨hb_lo, hb_hi⟩) hb_fit6 (fun h => by omega)
        (by simp only [hsc8, ↓reduceIte, hj_eq])

/-! ## 3. Auxiliary Counter Updates (`blk 50..53, 57..59, 67..69 -> blk 60`) -/

@[irreducible] private def mallocCtxNonAuxSepAt (vg : VaGranularity) (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxHeadSep ctxAddr st ∗ ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  mallocCtxMidSep ctxAddr st ∗ mallocCtxActiveSep ctxAddr st ∗
  mallocCtxUsageSep ctxAddr st ∗ mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget

private theorem allocMetaStateSep_eq_aux_split {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState)
    (physB slotsB : Nat) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    allocMetaStateSepAt vg pl st physB slotsB = (mallocCtxUnmapSep ctxAddr st ∗ mallocCtxBouncesSep ctxAddr st ∗
      ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗ mallocCtxNonAuxSepAt vg ctxAddr st physB slotsB) := by
  intro ctxAddr; have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  rw [allocMetaStateSep_eq_slotFields pl st physB slotsB]; dsimp only [ctxAddr]
  unfold mallocCtxNonAuxSepAt; rw [hmca]; sep_perm

private theorem mallocCtxNonAuxSep_congr {vg : VaGranularity} (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (unmap' bounces' : List (BitVec 8)) (seq' : BitVec 8) (physBudget slotsBudget : Nat) :
    mallocCtxNonAuxSepAt vg ctxAddr { st with unmapSeq := unmap', bounces := bounces', seq := seq' } physBudget slotsBudget =
    mallocCtxNonAuxSepAt vg ctxAddr st physBudget slotsBudget := by
  let st' : Pure.MallocngState := { st with unmapSeq := unmap', bounces := bounces', seq := seq' }
  change mallocCtxNonAuxSepAt vg ctxAddr st' physBudget slotsBudget = mallocCtxNonAuxSepAt vg ctxAddr st physBudget slotsBudget
  unfold mallocCtxNonAuxSepAt
  rw [mallocCtxHeadSep_congr ctxAddr (st := st) (st' := st') rfl rfl,
    mallocCtxMidSep_congr ctxAddr (st := st) (st' := st') rfl rfl rfl rfl rfl rfl rfl rfl,
    mallocCtxActiveSep_congr ctxAddr (st := st) (st' := st') rfl rfl,
    mallocCtxUsageSep_congr ctxAddr (st := st) (st' := st') rfl,
    mallocCtxTailSep_congr ctxAddr (st := st) (st' := st') rfl rfl rfl rfl rfl rfl rfl rfl]

@[irreducible] private def unmapPrefixZeroSep (ctxAddr : BitVec 64) (i : Nat) : SepProp :=
  sepList (fun j => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + j)) .full [0#8]) ((List.range 32).take i)

@[irreducible] private def unmapSuffixSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) (i : Nat) : SepProp :=
  sepList (fun j => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + j)) .full [st.unmapSeq.getD j 0#8]) ((List.range 32).drop i)

private theorem unmapPrefixZeroSep_32_eq (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (h : st.unmapSeq = List.replicate 32 0#8) : unmapPrefixZeroSep ctxAddr 32 = mallocCtxUnmapSep ctxAddr st := by
  have htake : (List.range 32).take 32 = List.range 32 := by decide
  have hget : ∀ j, (List.replicate 32 (0#8 : BitVec 8)).getD j 0#8 = 0#8 := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  unfold unmapPrefixZeroSep mallocCtxUnmapSep; rw [htake, h]; simp only [hget]

private theorem step_unmap_zero_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st : Pure.MallocngState} {F : SepProp}
    {x0 x2 x4 x5 x6 x7 x19 x20 x21 x22 x23 x24 x25 x27 : BitVec 64}
    (k : Nat) (hk1 : 1 ≤ k) (hk32 : k ≤ 32)
    (hcont :
      (unmapPrefixZeroSep (pl.atomAddr malloc_contextAtomId) 32 ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 69
          [.int .w64 x0, .int .w64 x2, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7,
            .int .w64 x19, .int .w64 x20, .int .w64 x21, .int .w64 x22, .int .w64 x23,
            .int .w64 x24, .int .w64 x25, .int .w64 x27]) :
    (unmapPrefixZeroSep (pl.atomAddr malloc_contextAtomId) (32 - k) ∗
      unmapSuffixSep (pl.atomAddr malloc_contextAtomId) st (32 - k) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 68
        [.int .w64 x0, .int .w64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x350 + (32 - k))),
          .int .w64 x2, .int .w64 (pl.atomAddr malloc_contextAtomId + 0x370#64),
          .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7,
          .int .w64 x19, .int .w64 x20, .int .w64 x21, .int .w64 x22, .int .w64 x23,
          .int .w64 x24, .int .w64 x25, .int .w64 x27] := by
  induction k with
  | zero => omega
  | succ k' ih =>
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let i := 32 - (k' + 1)
    have hi : i < 32 := by omega
    have hdrop : (List.range 32).drop i = i :: (List.range 32).drop (i + 1) :=
      (by decide : ∀ m : Fin 32, (List.range 32).drop m.val = m.val :: (List.range 32).drop (m.val + 1)) ⟨i, hi⟩
    have htake : (List.range 32).take (i + 1) = (List.range 32).take i ++ [i] :=
      (by decide : ∀ m : Fin 32, (List.range 32).take (m.val + 1) = (List.range 32).take m.val ++ [m.val]) ⟨i, hi⟩
    have hsuf : unmapSuffixSep ctxAddr st i =
        (ptsToU8 (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full (st.unmapSeq.getD i 0#8) ∗
          unmapSuffixSep ctxAddr st (i + 1)) := by
      unfold unmapSuffixSep; rw [hdrop, sepList_cons]; rfl
    have hpre : unmapPrefixZeroSep ctxAddr (i + 1) =
        (unmapPrefixZeroSep ctxAddr i ∗
          ptsToU8 (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full 0#8) := by
      unfold unmapPrefixZeroSep; rw [htake, sepList_append, sepList_cons, sepList_nil]; sep_perm
    have hstep1 : ctxAddr + BitVec.ofNat 64 (0x350 + i) + 1#64 =
        ctxAddr + BitVec.ofNat 64 (0x350 + (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      exact (by decide : ∀ m : Fin 32, BitVec.ofNat 64 (0x350 + m.val) + 1#64 =
        BitVec.ofNat 64 (0x350 + (m.val + 1))) ⟨i, hi⟩
    change (unmapPrefixZeroSep ctxAddr i ∗ unmapSuffixSep ctxAddr st i ∗ F) ⊢ _
    rw [hsuf]
    wp_erased_enter
    wp_erased_pure
    refine Entails.trans
      (Q := ptsToU8 (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full (st.unmapSeq.getD i 0#8) ∗
        (unmapPrefixZeroSep ctxAddr i ∗ unmapSuffixSep ctxAddr st (i + 1) ∗ F))
      (by sep_perm) (ShallowHelpers.wpOps_store_u8_erased rfl rfl ?_)
    wp_erased_pure
    dsimp only [wpOps]
    refine ErasedSteps.wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
    simp only [envGet, envGetList, List.map, List.getD_cons_zero, List.getD_cons_succ, Val.asBool]
    rw [hstep1]
    have htr0 : BitVec.truncate 8 0#64 = 0#8 := rfl
    rw [htr0]
    by_cases hk0 : k' = 0
    · subst hk0
      have hi32 : i + 1 = 32 := rfl
      have h0370 : BitVec.ofNat 64 (0x350 + (i + 1)) = 0x370#64 := rfl
      rw [h0370, BitVec.sub_self]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsuf32 : unmapSuffixSep ctxAddr st 32 = emp := by
        unfold unmapSuffixSep; rw [(by decide : (List.range 32).drop 32 = []), sepList_nil]
      refine Entails.trans ?_ hcont
      rw [← hi32, hpre]
      sep_frame
    · have hk'1 : 1 ≤ k' := by omega
      have hi_eq : 32 - k' = i + 1 := by omega
      have hne_cond : (!(ctxAddr + 0x370#64 - (ctxAddr + BitVec.ofNat 64 (0x350 + (i + 1))) == 0#64)) = true := by
        have hdiff_ne : BitVec.ofNat 64 (0x350 + (i + 1)) ≠ 0x370#64 :=
          (by decide : ∀ m : Fin 31, BitVec.ofNat 64 (0x350 + (m.val + 1)) ≠ 0x370#64) ⟨i, by omega⟩
        have hsub_ne : ctxAddr + 0x370#64 - (ctxAddr + BitVec.ofNat 64 (0x350 + (i + 1))) ≠ 0#64 := by
          intro h0; exact hdiff_ne (by bv_omega)
        simp [beq_eq_false_iff_ne.mpr hsub_ne]
      dsimp only [ctxAddr] at hne_cond ⊢
      simp only [hne_cond, ↓reduceIte]
      rw [← hi_eq]
      refine Entails.trans ?_ (ih hk'1 (by omega))
      rw [hi_eq, hpre]
      sep_frame

theorem CarvedMetaOk.of_aux_eq {st st' : Pure.MallocngState} {m : BitVec 64} (h : CarvedMetaOk st m)
    (hi : st'.initDone = st.initDone) (hma : st'.metaAreas = st.metaAreas)
    (hfr : st'.freeMetaRing = st.freeMetaRing) (hg : st'.groups = st.groups) : CarvedMetaOk st' m :=
  ⟨hi.trans h.1, h.2, h.3, h.4, h.5, hma ▸ h.6, hfr ▸ h.7, hg ▸ h.8⟩

/-- Steps `alloc_slot+0x35c .. 0x3f0` + `0x534 .. 0x554` (`blk 50..53, 57..59, 67..69 -> blk 60`,
    `bounces`, `unmap_seq`, `seq` updates) preserving `MallocngStateInv`. -/
theorem step_bounces_seq_v4 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {sc : Nat} {st2 : Pure.MallocngState}
    {physBudget2 slotsBudget2 : Nat} {F : SepProp}
    {x0 x2 x4 x6 x19 x20 x23 x24 x25 x27 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hinv2 : Pure.MallocngStateInv st2) (hsc7 : 7 ≤ sc) (hsc : sc < 48)
    (hcont : ∀ (st3 : Pure.MallocngState) (x5 x7 : BitVec 64),
      Pure.MallocngStateInv st3 → st3.groups = st2.groups → st3.activeRings = st2.activeRings →
      st3.allocTable = st2.allocTable → st3.metaAreas = st2.metaAreas →
      st3.freeMetaRing = st2.freeMetaRing → st3.initDone = st2.initDone → st3.usageByClass = st2.usageByClass →
      st3.availMetaCount = st2.availMetaCount → st3.nextGroupId = st2.nextGroupId →
      ((x5 = 0#64 ∧ x7 = 1#64) ∨ (x5 = 1#64 ∧ x7 = 0#64)) →
      (39 ≤ sc → x5 = 0#64 ∧ x7 = 1#64) →
      (allocMetaStateSepAt vg pl st3 physBudget2 slotsBudget2 ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 60
          [.int .w64 x0, .int .w64 x2, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7,
            .int .w64 x19, .int .w64 x20, .int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
            .int .w64 x23, .int .w64 x24, .int .w64 x25, .int .w64 x27]) :
    (allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 50
        [.int .w64 x0, .int .w64 x2, .int .w64 x4, .int .w64 x6,
          .int .w64 x19, .int .w64 x20, .int .w64 (BitVec.ofNat 64 sc),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 x23, .int .w64 x24, .int .w64 x25, .int .w64 x27] := by
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hsymCtx : arm64V4Arch.symAddr envCtx 10 = ctxAddr := hSym.symCtx
  have hmc : st2.mmapCounter < 2 ^ 32 ∧ st2.usageByClass.length = 48 ∧
      st2.unmapSeq.length = 32 ∧ st2.bounces.length = 32 := by
    rcases hinv2 with ⟨_, hmc, _, _, husg, hunm, hbnc, _⟩; exact ⟨hmc, husg, hunm, hbnc⟩
  have hjoin_58 : ∀ (bounces' : List (BitVec 8)) (x5 x7 : BitVec 64),
      bounces'.length = 32 →
      ((x5 = 0#64 ∧ x7 = 1#64) ∨ (x5 = 1#64 ∧ x7 = 0#64)) →
      (39 ≤ sc → x5 = 0#64 ∧ x7 = 1#64) →
      (mallocCtxUnmapSep ctxAddr st2 ∗
        mallocCtxBouncesSep ctxAddr { st2 with bounces := bounces' } ∗
        ptsToU8 (ctxAddr + 0x390#64) .full st2.seq ∗
        mallocCtxNonAuxSepAt vg ctxAddr st2 physBudget2 slotsBudget2 ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 58
          [.int .w64 x0, .int .w64 (st2.seq.zeroExtend 64), .int .w64 x2, .int .w64 x4,
            .int .w64 x5, .int .w64 x6, .int .w64 x7, .int .w64 x19, .int .w64 x20,
            .int .w64 (BitVec.ofNat 64 sc), .int .w64 (Arm64.Obj.pageOf ctxAddr),
            .int .w64 x23, .int .w64 x24, .int .w64 x25, .int .w64 x27] := by
    intro bounces' x5 x7 hb_len h57 h39
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    rw [hsymCtx, bv64_pageOf_add_lo12']
    by_cases hff : (BitVec.truncate 32 (st2.seq.zeroExtend 64) - 0xff#32 == 0#32) = true
    · simp only [hff, ↓reduceIte]
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      have hunm_split : mallocCtxUnmapSep ctxAddr st2 =
          (unmapPrefixZeroSep ctxAddr 0 ∗ unmapSuffixSep ctxAddr st2 0) := by
        unfold mallocCtxUnmapSep unmapPrefixZeroSep unmapSuffixSep
        dsimp only [List.take, List.drop]; rw [sepList_nil]; sep_perm
      rw [hunm_split]
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (step_unmap_zero_v4 (st := st2) 32 (by omega) (by omega) ?_)
      wp_erased_enter
      wp_erased_pure
      rw [hsymCtx, bv64_pageOf_add_lo12']
      wp_erased_store
      wp_erased_term
      let st3 : Pure.MallocngState := { st2 with unmapSeq := List.replicate 32 0#8, bounces := bounces', seq := 1#8 }
      obtain ⟨hinv3, htbl3⟩ := Pure.updateAuxCounters_inv hinv2 hmc.1 hmc.2.1 (rfl : (List.replicate 32 0#8).length = 32) hb_len (seq' := 1#8)
      refine Entails.trans ?_ (hcont st3 x5 x7 hinv3 rfl rfl htbl3 rfl rfl rfl rfl rfl rfl h57 h39)
      rw [allocMetaStateSep_eq_aux_split pl st3 physBudget2 slotsBudget2, ← unmapPrefixZeroSep_32_eq ctxAddr st3 rfl,
        mallocCtxBouncesSep_congr ctxAddr (st := { st2 with bounces := bounces' }) (st' := st3) rfl,
        mallocCtxNonAuxSep_congr ctxAddr st2 (List.replicate 32 0#8) bounces' 1#8 physBudget2 slotsBudget2]
      have hseq1 : ptsTo (ctxAddr + 0x390#64) .full [st3.seq] = ptsToU8 (ctxAddr + 0x390#64) .full 1#8 := rfl
      rw [hseq1]
      sep_frame
    · have hff_f : (BitVec.truncate 32 (st2.seq.zeroExtend 64) - 0xff#32 == 0#32) = false := by
        cases h : (BitVec.truncate 32 (st2.seq.zeroExtend 64) - 0xff#32 == 0#32) <;> simp_all
      simp only [hff_f, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter
      wp_erased_pure
      wp_erased_store
      wp_erased_term
      generalize hseq_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (st2.seq.zeroExtend 64) + 1#32)) = seq'
      let st3 : Pure.MallocngState := { st2 with unmapSeq := st2.unmapSeq, bounces := bounces', seq := seq' }
      obtain ⟨hinv3, htbl3⟩ := Pure.updateAuxCounters_inv hinv2 hmc.1 hmc.2.1 hmc.2.2.1 hb_len (seq' := seq')
      refine Entails.trans ?_ (hcont st3 x5 x7 hinv3 rfl rfl htbl3 rfl rfl rfl rfl rfl rfl h57 h39)
      rw [allocMetaStateSep_eq_aux_split pl st3 physBudget2 slotsBudget2,
        mallocCtxUnmapSep_congr ctxAddr (st := st2) (st' := st3) rfl,
        mallocCtxBouncesSep_congr ctxAddr (st := { st2 with bounces := bounces' }) (st' := st3) rfl,
        mallocCtxNonAuxSep_congr ctxAddr st2 st2.unmapSeq bounces' seq' physBudget2 slotsBudget2]
      have hseq' : ptsTo (ctxAddr + 0x390#64) .full [st3.seq] = ptsToU8 (ctxAddr + 0x390#64) .full seq' := rfl
      rw [hseq']
      sep_frame
  -- `blk 50`: load `st2.seq`, branch on `39 ≤ sc` (`sc - 7 >u 31`)
  rw [allocMetaStateSep_eq_aux_split pl st2 physBudget2 slotsBudget2]
  have hpts_seq : ptsTo (ctxAddr + 0x390#64) .full [st2.seq] = ptsToU8 (ctxAddr + 0x390#64) .full st2.seq := rfl
  rw [hpts_seq]
  wp_erased_enter
  wp_erased_pure
  rw [hsymCtx, bv64_pageOf_add_lo12']
  wp_erased_load
  wp_erased_pure
  wp_erased_term
  have hhi_iff :
      (BitVec.ule 31#32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) - 7#32))) &&
        !(BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) - 7#32)) - 31#32 == 0#32)) =
      decide (39 ≤ sc) :=
    (by decide : ∀ s : Fin 48, 7 ≤ s.val →
      (BitVec.ule 31#32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val) - 7#32))) &&
        !(BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val) - 7#32)) - 31#32 == 0#32)) =
      decide (39 ≤ s.val))
      ⟨sc, hsc⟩ hsc7
  rw [hhi_iff]
  by_cases h39 : 39 ≤ sc
  · simp only [h39, decide_true, ↓reduceIte]
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    refine Entails.trans ?_ (hjoin_58 st2.bounces 0#64 1#64 hmc.2.2.2 (Or.inl ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩))
    rw [mallocCtxBouncesSep_congr ctxAddr (st := st2) (st' := { st2 with bounces := st2.bounces }) rfl]
    sep_frame
  · simp only [h39, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hbIdx_lt : sc - 7 < 32 := by omega
    have hsxtw : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) - 7#32))) =
        BitVec.ofNat 64 (sc - 7) :=
      (by decide : ∀ s : Fin 48, 7 ≤ s.val → s.val - 7 < 32 →
        BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val) - 7#32))) =
          BitVec.ofNat 64 (s.val - 7)) ⟨sc, hsc⟩ hsc7 hbIdx_lt
    generalize hbIdx_eq : sc - 7 = bIdx at hbIdx_lt hsxtw
    have ha350 : ctxAddr + BitVec.ofNat 64 (0x350 + bIdx) = (ctxAddr + BitVec.ofNat 64 bIdx) + 0x350#64 := by
      rw [(by decide : ∀ m : Fin 32, BitVec.ofNat 64 (0x350 + m.val) = BitVec.ofNat 64 m.val + 0x350#64) ⟨bIdx, hbIdx_lt⟩,
        BitVec.add_assoc]
    have ha370 : ctxAddr + BitVec.ofNat 64 (0x370 + bIdx) = (ctxAddr + BitVec.ofNat 64 bIdx) + 0x370#64 := by
      rw [(by decide : ∀ m : Fin 32, BitVec.ofNat 64 (0x370 + m.val) = BitVec.ofNat 64 m.val + 0x370#64) ⟨bIdx, hbIdx_lt⟩,
        BitVec.add_assoc]
    rw [mallocCtxUnmapSep_extract ctxAddr st2 hbIdx_lt, mallocCtxBouncesSep_extract ctxAddr st2 hbIdx_lt,
      ha350, ha370]
    generalize hu0_eq : st2.unmapSeq.getD bIdx 0#8 = u0
    generalize hb0_eq : st2.bounces.getD bIdx 0#8 = b0
    let ptr3 := ctxAddr + BitVec.ofNat 64 bIdx
    have hpu : ptsTo (ptr3 + 0x350#64) .full [u0] = ptsToU8 (ptr3 + 0x350#64) .full u0 := rfl
    have hpb : ptsTo (ptr3 + 0x370#64) .full [b0] = ptsToU8 (ptr3 + 0x370#64) .full b0 := rfl
    change (((ptsTo (ptr3 + 0x350#64) .full [u0] ∗ mallocCtxUnmapRestSep ctxAddr st2 bIdx) ∗
      (ptsTo (ptr3 + 0x370#64) .full [b0] ∗ mallocCtxBouncesRestSep ctxAddr st2 bIdx) ∗
      ptsToU8 (ctxAddr + 0x390#64) .full st2.seq ∗
      mallocCtxNonAuxSepAt vg ctxAddr st2 physBudget2 slotsBudget2) ∗ F) ⊢ _
    rw [hpu, hpb]
    -- `blk 51`: load `u0` & `b0`, compute `(x5, x7)`, branch on `u0 == 0`
    wp_erased_enter
    wp_erased_pure
    rw [hsxtw]
    wp_erased_load
    wp_erased_pure
    refine Entails.trans
      (Q := ptsToU8 (ptr3 + 0x370#64) .full b0 ∗
        (ptsToU8 (ptr3 + 0x350#64) .full u0 ∗
          ptsToU8 (ctxAddr + 0x390#64) .full st2.seq ∗ mallocCtxUnmapRestSep ctxAddr st2 bIdx ∗
          mallocCtxBouncesRestSep ctxAddr st2 bIdx ∗
          mallocCtxNonAuxSepAt vg ctxAddr st2 physBudget2 slotsBudget2 ∗ F))
      (by sep_perm) (ShallowHelpers.wpOps_load_u8_erased rfl ?_)
    wp_erased_pure
    wp_erased_term
    generalize hgt99_eq : (BitVec.ule 99#32 (BitVec.truncate 32 (BitVec.zeroExtend 64 b0)) &&
      !(BitVec.truncate 32 (BitVec.zeroExtend 64 b0) - 99#32 == 0#32)) = gt99
    let x5v : BitVec 64 := BitVec.zeroExtend 64 (if (!gt99) = true then 0#32 else 1#32)
    let x7v : BitVec 64 := BitVec.zeroExtend 64 (if gt99 = true then 0#32 else 1#32)
    have h57_cur : (x5v = 0#64 ∧ x7v = 1#64) ∨ (x5v = 1#64 ∧ x7v = 0#64) := by
      dsimp only [x5v, x7v]; cases gt99 <;> simp
    have hfold_nochg :
        (ptsToU8 (ptr3 + 0x370#64) .full b0 ∗ ptsToU8 (ptr3 + 0x350#64) .full u0 ∗
          ptsToU8 (ctxAddr + 0x390#64) .full st2.seq ∗ mallocCtxUnmapRestSep ctxAddr st2 bIdx ∗
          mallocCtxBouncesRestSep ctxAddr st2 bIdx ∗
          mallocCtxNonAuxSepAt vg ctxAddr st2 physBudget2 slotsBudget2 ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 58
            [.int .w64 x0, .int .w64 (st2.seq.zeroExtend 64), .int .w64 x2, .int .w64 x4,
              .int .w64 x5v, .int .w64 x6, .int .w64 x7v, .int .w64 x19, .int .w64 x20,
              .int .w64 (BitVec.ofNat 64 sc), .int .w64 (Arm64.Obj.pageOf ctxAddr),
              .int .w64 x23, .int .w64 x24, .int .w64 x25, .int .w64 x27] := by
      refine Entails.trans ?_ (hjoin_58 st2.bounces x5v x7v hmc.2.2.2 h57_cur (fun hc => absurd hc h39))
      rw [mallocCtxUnmapSep_extract ctxAddr st2 hbIdx_lt,
        mallocCtxBouncesSep_congr ctxAddr (st := st2) (st' := { st2 with bounces := st2.bounces }) rfl,
        mallocCtxBouncesSep_extract ctxAddr st2 hbIdx_lt, ha350, ha370, hu0_eq, hb0_eq]
      change _ ⊢ (ptsToU8 (ptr3 + 0x350#64) .full u0 ∗ _) ∗ (ptsToU8 (ptr3 + 0x370#64) .full b0 ∗ _) ∗ _
      sep_frame
    cases hu0_z : (BitVec.truncate 32 (BitVec.zeroExtend 64 u0) == 0#32)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      -- `blk 52`: check `(seq - u0) >s 9`
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      split
      · exact hfold_nochg
      · -- `blk 53`: store updated bounce byte `b1` at `[ptr3 + 0x370]`, jump to `blk 58`
        wp_erased_enter
        wp_erased_pure
        wp_erased_store
        wp_erased_term
        generalize hb1_eq : BitVec.truncate 8 _ = b1
        have hb_len1 : (st2.bounces.set bIdx b1).length = 32 := by rw [List.length_set]; exact hmc.2.2.2
        have hget_self : ({ st2 with bounces := st2.bounces.set bIdx b1 } : Pure.MallocngState).bounces.getD bIdx 0#8 = b1 := by
          dsimp only; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
        have hrest_eq : mallocCtxBouncesRestSep ctxAddr { st2 with bounces := st2.bounces.set bIdx b1 } bIdx =
            mallocCtxBouncesRestSep ctxAddr st2 bIdx :=
          mallocCtxBouncesRestSep_congr ctxAddr fun j hj => by
            dsimp only; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
        refine Entails.trans ?_ (hjoin_58 (st2.bounces.set bIdx b1) x5v x7v hb_len1 h57_cur (fun hc => absurd hc h39))
        rw [mallocCtxUnmapSep_extract ctxAddr st2 hbIdx_lt,
          mallocCtxBouncesSep_extract ctxAddr { st2 with bounces := st2.bounces.set bIdx b1 } hbIdx_lt,
          ha350, ha370, hu0_eq, hget_self, hrest_eq]
        change _ ⊢ (ptsToU8 (ptr3 + 0x350#64) .full u0 ∗ _) ∗ (ptsToU8 (ptr3 + 0x370#64) .full b1 ∗ _) ∗ _
        sep_frame
    · simp only [↓reduceIte]
      exact hfold_nochg

end VerifiedLibraries.Mallocng

end

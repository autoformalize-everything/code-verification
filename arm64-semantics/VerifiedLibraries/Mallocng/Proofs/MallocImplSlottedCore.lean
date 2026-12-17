/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplMmap
public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-! # Slotted Join, Slow `alloc_slot`, & Fast Pop (`MallocImplSlottedCore`) -/

set_option autoImplicit false
public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng.ShallowHelpers

/-! ## 1. Pure & Spatial Helpers for Slotted Dispatch & Commit -/

private theorem sizeClassStride_mono {a b : Nat} (hab : a ≤ b) (hb : b < 48) :
    Pure.sizeClassStride a ≤ Pure.sizeClassStride b :=
  (by decide : ∀ i j : Fin 48, i.val ≤ j.val →
    Pure.sizeClassStride i.val ≤ Pure.sizeClassStride j.val) ⟨a, by omega⟩ ⟨b, hb⟩ hab

private theorem mapPages_lt_2p52_of_va {mp : Nat} (hle : mp * 4096 ≤ Pure.PURE_USER_VA_LIMIT) :
    mp < 2 ^ 52 :=
  Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt hle (by unfold Pure.PURE_USER_VA_LIMIT; decide : _ < 2 ^ 52 * 4096))

private theorem mapPages_lt_2p52_of_postOk {sc req gPos : Nat} {st' : Pure.MallocngState}
    (hok : Pure.AllocSlotPostOk sc req st' gPos) (hgPos : gPos < st'.groups.length) :
    (st'.groups[gPos]'hgPos).mapPages < 2 ^ 52 := by
  rcases hok with ⟨hinv, _⟩ | ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, hw, rfl, rfl⟩
  · let g := st'.groups[gPos]'hgPos
    by_cases hpos : 0 < g.mapPages
    · have hva := ((inv_groups_wf hinv g (List.getElem_mem hgPos)).2.2.2.2.2.2.2.2.2.2.2.1 hpos).2.2.2.2
      exact mapPages_lt_2p52_of_va (Nat.le_trans (Nat.le_add_left _ _) hva)
    · have hz : g.mapPages = 0 := by omega
      change g.mapPages < 2 ^ 52; rw [hz]; decide
  · have hget : (Pure.insertRootMmapGroupState st₁ sc
        (Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3)).groups[st₁.groups.length]'hgPos =
        Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3 := by
      simp [Pure.insertRootMmapGroupState]
    rw [hget]
    exact mapPages_lt_2p52_of_va (Nat.le_trans (Nat.le_add_left _ _) hw.2.2.2.2.2.2.2.2.2.2.2.2.1)

private theorem activeHeadMetaAddr_of_postOk {sc req gPos : Nat} {rest : List Nat}
    {st' : Pure.MallocngState} (hok : Pure.AllocSlotPostOk sc req st' gPos)
    (hgPos : gPos < st'.groups.length)
    (hring : st'.activeRings[sc]? = some ((st'.groups[gPos]'hgPos).groupId :: rest)) :
    activeHeadMetaAddr st' sc = (st'.groups[gPos]'hgPos).metaAddr := by
  have hnd : (st'.groups.map Pure.GroupDesc.groupId).Nodup := by
    rcases hok with ⟨hinv, _⟩ | ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, hw, rfl, _⟩
    · exact (inv_groups_nodup hinv).1
    · have hinv₁ := hw.2.2.1
      have hnot : st₁.nextGroupId ∉ st₁.groups.map Pure.GroupDesc.groupId := fun hmem => by
        rcases List.mem_map.mp hmem with ⟨grp, hgrp, hid⟩
        have := (inv_groups_wf hinv₁ grp hgrp).1; omega
      dsimp only [Pure.insertRootMmapGroupState, Pure.mkRootMmapGroup]
      rw [List.map_append, List.map_singleton]
      exact List.nodup_append.mpr ⟨(inv_groups_nodup hinv₁).1, by simp,
        fun x hx y hy hxy => hnot (by simp at hy; subst hy hxy; exact hx)⟩
  unfold activeHeadMetaAddr
  have hgetD : st'.activeRings.getD sc [] = (st'.groups[gPos]'hgPos).groupId :: rest := by simp [List.getD, hring]
  rw [hgetD, List.head?_cons]; dsimp only; rw [find_gid_eq_some hnd (List.getElem_mem hgPos)]

private theorem find_gid_set_metaAddr (gs : List Pure.GroupDesc) (i : Nat) (hi : i < gs.length)
    (g' : Pure.GroupDesc) (hid : g'.groupId = (gs[i]'hi).groupId)
    (hm : g'.metaAddr = (gs[i]'hi).metaAddr) (k : Nat) :
    (match (gs.set i g').find? (fun x => x.groupId == k) with | some x => x.metaAddr | none => 0#64) =
    (match gs.find? (fun x => x.groupId == k) with | some x => x.metaAddr | none => 0#64) := by
  induction gs generalizing i with
  | nil => nomatch hi
  | cons a rest ih =>
    cases i with
    | zero =>
      dsimp only [List.set_cons_zero, List.find?]; simp only [List.getElem_cons_zero] at hid hm
      rw [hid]; cases a.groupId == k <;> simp [hm]
    | succ j =>
      dsimp only [List.set_cons_succ, List.find?]
      cases a.groupId == k
      · exact ih j (Nat.lt_of_succ_lt_succ hi) hid hm
      · rfl

private theorem allocMetaStateSepAt_commitUserAlloc {vg : VaGranularity} (pl : LinkPlacement)
    (st' : Pure.MallocngState) (gPos : Nat) (hgPos : gPos < st'.groups.length) (g' : Pure.GroupDesc)
    (hid : g'.groupId = (st'.groups[gPos]'hgPos).groupId)
    (hm : g'.metaAddr = (st'.groups[gPos]'hgPos).metaAddr) (physB slotsB : Nat) :
    allocMetaStateSepAt vg pl (Pure.commitUserAllocState st' gPos g') physB slotsB =
      allocMetaStateSepAt vg pl st' physB slotsB := by
  have hact : ∀ k, activeHeadMetaAddr (Pure.commitUserAllocState st' gPos g') k =
      activeHeadMetaAddr st' k := fun k => by
    unfold activeHeadMetaAddr Pure.commitUserAllocState; dsimp only
    cases (st'.activeRings.getD k []).head? with
    | none => rfl
    | some gid => exact find_gid_set_metaAddr st'.groups gPos hgPos g' hid hm gid
  unfold allocMetaStateSepAt mallocCtxSep Pure.commitUserAllocState; dsimp only
  rw [show (fun k => ptsToU64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x50 + 8 * k)) .full
      (activeHeadMetaAddr { st' with groups := st'.groups.set gPos g', nextAllocId := st'.nextAllocId + 1 } k)) =
      (fun k => ptsToU64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x50 + 8 * k)) .full
        (activeHeadMetaAddr st' k)) from funext fun k => congrArg _ (hact k)]

private theorem sum_physBytes_set {gs : List Pure.GroupDesc} {i : Nat} (hi : i < gs.length)
    {g' : Pure.GroupDesc} (hmp : g'.mapPages = (gs[i]'hi).mapPages) :
    ((gs.set i g').map Pure.GroupDesc.physBytes).sum = (gs.map Pure.GroupDesc.physBytes).sum := by
  induction gs generalizing i with
  | nil => nomatch hi
  | cons a rest ih =>
    cases i with
    | zero => simp only [List.getElem_cons_zero] at hmp; simp [Pure.GroupDesc.physBytes, hmp]
    | succ j =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      exact congrArg (a.physBytes + ·) (ih (Nat.lt_of_succ_lt_succ hi) hmp)

private theorem groupSepPoppedForSlotAt_trimmed_eq_enframe {vg : VaGranularity}
    (g : Pure.GroupDesc) (htr : isTrimmedSingleMmapGroup g = true) (hlen1 : g.slots.length = 1) :
    let g_pop : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask }
    groupSepPoppedForSlotAt vg g =
      (ptsToU64 (g_pop.metaAddr + 16#64) .full g_pop.groupAddr ∗
        ptsToU64 (g_pop.metaAddr + 32#64) .full
          (Pure.packMetaFlags g_pop.lastIdx g_pop.freeable g_pop.sc g_pop.mapPages) ∗
        ptsTo (g_pop.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
        ptsTo (g_pop.groupAddr + 16#64) .full (List.replicate (g_pop.mapPages * 4096 - 20) 0#8) ∗
        groupSepEnframeRestAt vg g_pop 0) := by
  intro g_pop
  have hmp : 0 < g.mapPages := (by simpa [isTrimmedSingleMmapGroup] using htr :
    g.sc < 48 ∧ g.lastIdx = 0 ∧ 0 < g.mapPages ∧ _).2.2.1
  have hzip_empty : g_pop.slots.zipIdx.take 0 ++ g_pop.slots.zipIdx.drop 1 = [] := by
    cases h : g.slots with
    | nil => simp [h] at hlen1
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => simp [h] at hlen1
  unfold groupSepPoppedForSlotAt groupSepEnframeRestAt
  simp only [htr, ↓reduceIte, hzip_empty, sepList_nil]
  have hmp' : 0 < g_pop.mapPages := hmp
  simp only [hmp', ↓reduceIte]
  dsimp only [g_pop]
  sep_perm

private theorem no_userAlloc_ge_nextAllocId_core {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {g : Pure.GroupDesc} (hg : g ∈ st.groups)
    {idx aid req off : Nat} (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc aid req off) :
    aid < st.nextAllocId := by
  have hgw := inv_groups_wf hinv g hg
  have hslot := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl] at hslot
  exact hslot.2.1

private theorem commitUserAlloc_slot_isTrimmed {sc req gPos idx off : Nat}
    {stMid : Pure.MallocngState} (hsc48 : sc < 48)
    (hgPos : gPos < stMid.groups.length) (hok : Pure.AllocSlotPostOk sc req stMid gPos) :
    let g := stMid.groups[gPos]'hgPos
    let g' : Pure.GroupDesc :=
      { g with availMask := Pure.popLowestBit32 g.availMask
               slots := g.slots.set idx (.userAlloc stMid.nextAllocId req off) }
    let st'' := Pure.commitUserAllocState stMid gPos g'
    ∀ {gPos0 idx0 off0 : Nat} (hgPos0 : gPos0 < st''.groups.length)
      (hidx0 : idx0 < (st''.groups[gPos0]'hgPos0).slots.length),
      (st''.groups[gPos0]'hgPos0).slots[idx0]'hidx0 = .userAlloc stMid.nextAllocId req off0 →
      (st''.groups[gPos0]'hgPos0).sc < 48 ∧
      isTrimmedSingleMmapGroup (st''.groups[gPos0]'hgPos0) = isTrimmedSingleMmapGroup g := by
  intro g g' st'' gPos0 idx0 off0 hgPos0 hidx0 hsl
  have hgPos0' : gPos0 < stMid.groups.length := by
    simpa [st'', Pure.commitUserAllocState] using hgPos0
  have hg_eq : gPos0 = gPos := Classical.byContradiction fun hne => by
    have hg_unch : st''.groups[gPos0]'hgPos0 = stMid.groups[gPos0]'hgPos0' := by
      dsimp only [st'', Pure.commitUserAllocState]
      exact List.getElem_set_ne (Ne.symm hne) hgPos0
    have hsl' : (stMid.groups[gPos0]'hgPos0').slots[idx0]'(hg_unch ▸ hidx0) =
        .userAlloc stMid.nextAllocId req off0 := by
      simpa [hg_unch] using hsl
    rcases hok with ⟨hinv', _⟩ | ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, hw, hstMid, hgPos_eq⟩
    · have hlt := no_userAlloc_ge_nextAllocId_core hinv' (List.getElem_mem hgPos0') _ hsl'
      omega
    · have hlt1 : gPos0 < st₁.groups.length := by
        have hlen' : stMid.groups.length = st₁.groups.length + 1 := by
          rw [hstMid]; simp [Pure.insertRootMmapGroupState]
        omega
      have hg1 : stMid.groups[gPos0]'hgPos0' = st₁.groups[gPos0]'hlt1 := by
        simp [hstMid, Pure.insertRootMmapGroupState, List.getElem_append_left hlt1]
      have hsl1 : (st₁.groups[gPos0]'hlt1).slots[idx0]'(by rwa [← hg1, ← hg_unch]) =
          .userAlloc stMid.nextAllocId req off0 := by
        simpa [hg1] using hsl'
      have haid1 : stMid.nextAllocId = st₁.nextAllocId := by rw [hstMid]; rfl
      have hlt := no_userAlloc_ge_nextAllocId_core hw.2.2.1 (List.getElem_mem hlt1) _ hsl1
      omega
  subst hg_eq
  have hg''_eq : st''.groups[gPos0]'hgPos0 = g' := by
    simp [st'', Pure.commitUserAllocState]
  rw [hg''_eq]
  have hsc_g : g.sc = sc := by
    rcases hok with ⟨_, hgPos', hsc_eq, _, _⟩ | ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, _, hstMid, hgPos_eq⟩
    · cases Subsingleton.elim hgPos' hgPos; exact hsc_eq
    · subst hstMid hgPos_eq; simp [g, Pure.insertRootMmapGroupState, Pure.mkRootMmapGroup]
  exact ⟨by change g.sc < 48; omega, rfl⟩

private theorem slotted_phys_cap_split {needP costP physAvail physExtra pb' a b cap : Nat}
    (hneed : needP ≤ costP) (hcost : costP ≤ physAvail)
    (hlo : (physAvail + physExtra) - needP ≤ pb') (hcap : a + b + pb' ≤ cap) :
    physAvail - costP ≤ pb' ∧ a + b + (physAvail - costP) + (pb' - (physAvail - costP)) ≤ cap :=
  have hrem : physAvail - costP ≤ pb' := by omega
  ⟨hrem, by rw [Nat.add_assoc (a + b), Nat.add_sub_of_le hrem]; exact hcap⟩

private theorem slot_ptr_props {g : Pure.GroupDesc} {idx off req : Nat}
    (hga_nz : g.groupAddr ≠ 0#64) (hga_16 : g.groupAddr.toNat % 16 = 0) (hstr_16 : g.stride % 16 = 0)
    (hidx_le : idx ≤ g.lastIdx) (hfit : 16 * off + req + 4 ≤ g.stride)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT) :
    let p := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
    p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT ∧ p.toNat + req ≤ 2 ^ 64 := by
  intro p; have hpow : USER_VA_LIMIT < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide : 48 < 64)
  have hmul : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right g.stride (by omega)
  have hstep : idx * g.stride + g.stride = (idx + 1) * g.stride := by rw [Nat.succ_mul]
  have htot_va : g.groupAddr.toNat + (16 + idx * g.stride) + 16 * off + req ≤ USER_VA_LIMIT := by omega
  have hp_tn : p.toNat = g.groupAddr.toNat + (16 + idx * g.stride) + 16 * off := by
    dsimp only [p, Pure.GroupDesc.slotAddr]; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride) + 16 * off < 2 ^ 64)]
  have hga_pos : 0 < g.groupAddr.toNat := Nat.pos_of_ne_zero fun h => hga_nz (BitVec.eq_of_toNat_eq (by simpa using h))
  have hm16 : (idx * g.stride) % 16 = 0 := by rw [Nat.mul_mod, hstr_16, Nat.mul_zero, Nat.zero_mod]
  exact ⟨fun hz => by have h0 : p.toNat = 0 := by rw [hz]; rfl
                      omega,
    by rw [hp_tn]; omega, by rw [hp_tn]; exact htot_va, by rw [hp_tn]; omega⟩

theorem sxtw_lsl3_ofNat_lt48 {sc : Nat} (hsc : sc < 48) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) <<< 3 = BitVec.ofNat 64 (8 * sc) :=
  (by decide : ∀ j : Fin 48,
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 j.val)) <<< 3 =
    BitVec.ofNat 64 (8 * j.val)) ⟨sc, hsc⟩

@[irreducible] def slottedGhostGlobalsSep (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) : SepProp :=
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
  ghostNatMapAuth γ st.allocTable ∗ sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds

theorem slottedGhostGlobalsSep_eq (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) :
    slottedGhostGlobalsSep γ pl st retiredIds =
      (ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        ghostNatMapAuth γ st.allocTable ∗ sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds) := by
  unfold slottedGhostGlobalsSep; rfl

@[expose] def mallocImplRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (physAvail slotsAvail stackNeed : Nat) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail stackNeed).post rb0 rb'

@[expose] def mallocImplRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (physAvail slotsAvail stackNeed : Nat) (retPc : BitVec 64) : SepProp :=
  mallocImplRetPostAt .gib64 γ pl rb0 physAvail slotsAvail stackNeed retPc

@[simp] theorem mallocImplRetPostAt_gib64 (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (physAvail slotsAvail stackNeed : Nat) :
    mallocImplRetPostAt .gib64 γ pl rb0 physAvail slotsAvail stackNeed =
      mallocImplRetPost γ pl rb0 physAvail slotsAvail stackNeed := rfl

theorem activeHead_of_inv {st : Pure.MallocngState} {sc : Nat}
    (hinv : Pure.MallocngStateInv st) (hsc48 : sc < 48) :
    activeHeadMetaAddr st sc = 0#64 ∨
    ∃ (gPos : Nat) (hgPos : gPos < st.groups.length),
      let g := st.groups[gPos]'hgPos
      activeHeadMetaAddr st sc = g.metaAddr ∧ g.sc = sc ∧ g.metaAddr ≠ 0#64 ∧
      g.metaAddr.toNat % 8 = 0 ∧ g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT := by
  obtain ⟨hlen48, hrings⟩ := inv_activeRings_wf hinv
  have hsc_len : sc < st.activeRings.length := by omega
  cases hr : st.activeRings[sc]'hsc_len with
  | nil => exact Or.inl (activeHeadMetaAddr_of_nil (by rw [List.getElem?_eq_getElem hsc_len, hr]))
  | cons gid rest =>
    have hropt : st.activeRings[sc]? = some (gid :: rest) := by rw [List.getElem?_eq_getElem hsc_len, hr]
    obtain ⟨g0, hg0_mem, hg0_id, hg0_sc⟩ := (hrings sc hsc_len).2.1 gid (by rw [hr]; simp)
    obtain ⟨gPos, hgPos, rfl⟩ := List.mem_iff_getElem.mp hg0_mem
    have hwf := inv_groups_wf hinv (st.groups[gPos]'hgPos) hg0_mem
    obtain ⟨hm_al, hm_bnd⟩ := metaAddr_align_bound (inv_metaAreas_wf hinv) hwf.2.2.1
    exact Or.inr ⟨gPos, hgPos, activeHeadMetaAddr_of_head hinv hropt hg0_mem hg0_id,
      hg0_sc, hwf.2.1, hm_al, hm_bnd⟩

/-! ## 2. Open-State Slotted Step, Join (`BLK 20`), Slow `alloc_slot` (`BLK 37`), & Fast Pop (`BLK 17`) -/

/-- Exact size-class choice (`sc0` or `+1` neighbor bump on even `sc0 < 32`, `sc0 ≠ 6`) made by
    `__libc_malloc_impl` at `BLK 6 .. 16` for `req < MMAP_THRESHOLD`. -/
@[expose] def SlottedSizeClassChoice (req sc : Nat) : Prop :=
  sc = Pure.sizeToClass req ∨
  (Pure.sizeToClass req < 32 ∧ Pure.sizeToClass req % 2 = 0 ∧
    Pure.sizeToClass req ≠ 6 ∧ sc = Pure.sizeToClass req + 1)

theorem SlottedSizeClassChoice.to_or {req sc : Nat} (h : SlottedSizeClassChoice req sc) :
    sc = Pure.sizeToClass req ∨ sc = Pure.sizeToClass req + 1 :=
  h.imp id fun h2 => h2.2.2.2

/-- Musl's size-class bump usage guard (`__libc_malloc_impl` at `0x108 .. 0x148`):
    bumping an even size class `sc0 = sizeToClass req` (`sc0 < 32, sc0 ≠ 6`) to `sc0 + 1`
    requires `usage_by_class[sc0] = 0` and either `usage_by_class[sc0 + 1] ≤ 12` (when
    `active[sc0 + 1]` has non-zero `avail_mask` or `freed_mask`) or
    `(usage_by_class[sc0 + 1] + 3#64) ≤ 12` (otherwise). Under `Pure.PoolStructInv st`
    (or any non-wrapping bound `usage_by_class[sc0 + 1] + 3 < 2 ^ 64`), the second
    disjunct strengthens to `(st.usageByClass.getD (sc0 + 1) 0#64).toNat ≤ 12`. -/
@[expose] def SlottedBumpUsageGuard (st : Pure.MallocngState) (req sc : Nat) : Prop :=
  let sc0 := Pure.sizeToClass req
  sc = sc0 + 1 →
    (st.usageByClass.getD sc0 0#64).toNat = 0 ∧
    ((st.usageByClass.getD (sc0 + 1) 0#64).toNat ≤ 12 ∨
      (st.usageByClass.getD (sc0 + 1) 0#64 + 3#64).toNat ≤ 12) ∧
    (Pure.PoolStructInv st → (st.usageByClass.getD (sc0 + 1) 0#64).toNat ≤ 12)

theorem SlottedBumpUsageGuard.of_eq {st : Pure.MallocngState} {req sc : Nat}
    (heq : sc = Pure.sizeToClass req) : SlottedBumpUsageGuard st req sc :=
  fun h => absurd (heq.symm.trans h) (by omega)

theorem SlottedBumpUsageGuard.of_bump {st : Pure.MallocngState} {req : Nat}
    (hinv : Pure.MallocngStateInv st) (hsc1 : Pure.sizeToClass req + 1 < 48)
    (hu0 : st.usageByClass.getD (Pure.sizeToClass req) 0#64 = 0#64)
    (hu1 : (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12 ∨
      (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64 + 3#64).toNat ≤ 12) :
    SlottedBumpUsageGuard st req (Pure.sizeToClass req + 1) := by
  intro _
  refine ⟨by rw [hu0]; rfl, hu1, fun hp => ?_⟩
  rcases hu1 with hle | hadd
  · exact hle
  · have hsum := hp.usage_sum _ hsc1
    have hlt := Pure.usage_sum_add32_lt_pow64 hinv (Pure.sizeToClass req + 1)
    rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)] at hadd
    omega

theorem SlottedBumpUsageGuard.usage_of_poolStructInv {st : Pure.MallocngState} {req sc : Nat}
    (hp : Pure.PoolStructInv st) (hb : SlottedBumpUsageGuard st req sc)
    (h : sc = Pure.sizeToClass req + 1) :
    (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
    (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12 :=
  ⟨(hb h).1, (hb h).2.2 hp⟩

theorem SlottedBumpUsageGuard.usage_of_no_wrap {st : Pure.MallocngState} {req sc : Nat}
    (hb : SlottedBumpUsageGuard st req sc)
    (hnowrap : (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat + 3 < 2 ^ 64)
    (h : sc = Pure.sizeToClass req + 1) :
    (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
    (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12 := by
  obtain ⟨hu0, hu1, _⟩ := hb h
  refine ⟨hu0, ?_⟩
  rcases hu1 with hle | hadd
  · exact hle
  · rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt hnowrap] at hadd
    omega

/-- Granularity-parameterized pure state-transition relation for slotted (`req < MMAP_THRESHOLD`) `malloc`. -/
@[expose] def SlottedOpenStepAt (vg : VaGranularity) (fastSmall : Bool) (req physBudget slotsBudget : Nat)
    (st st'' : Pure.MallocngState) (physRem slotsRem : Nat) : Prop :=
  Pure.MallocngStateInv st'' ∧
  4096 * st''.metaAreas.length + (st''.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤ maxHeapPhysInit vg ∧
  physRem ≤ physBudget ∧ slotsRem ≤ slotsBudget ∧
  ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length) (off : Nat),
    sc < 48 ∧ SlottedSizeClassChoice req sc ∧ Pure.AllocSlotPostOk sc req st' gPos ∧
    AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
    (off < 256 ∧ SlottedBumpUsageGuard st req sc) ∧ 16 * off + req + 4 ≤ (st'.groups[gPos]'hgPos).stride ∧
    let g := st'.groups[gPos]'hgPos
    let g' : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask
                                        slots := g.slots.set (Pure.ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
    st'' = Pure.commitUserAllocState st' gPos g'

@[expose] def SlottedOpenStep := SlottedOpenStepAt .gib64
@[simp] theorem SlottedOpenStepAt_gib64 : SlottedOpenStepAt .gib64 = SlottedOpenStep := rfl

/-- ID-exposing open-state slotted transition (`allocId = st'.nextAllocId`, `st''.nextAllocId = allocId + 1`). -/
@[expose] def SlottedOpenIdStepAt (vg : VaGranularity) (fastSmall : Bool) (req physBudget slotsBudget : Nat)
    (st st'' : Pure.MallocngState) (allocId physRem slotsRem : Nat) : Prop :=
  Pure.MallocngStateInv st'' ∧
  4096 * st''.metaAreas.length + (st''.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤ maxHeapPhysInit vg ∧
  physRem ≤ physBudget ∧ slotsRem ≤ slotsBudget ∧ st.nextAllocId ≤ allocId ∧ st''.nextAllocId = allocId + 1 ∧
  ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length) (off : Nat),
    allocId = st'.nextAllocId ∧ sc < 48 ∧ SlottedSizeClassChoice req sc ∧
    Pure.AllocSlotPostOk sc req st' gPos ∧
    AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
    (off < 256 ∧ SlottedBumpUsageGuard st req sc) ∧ 16 * off + req + 4 ≤ (st'.groups[gPos]'hgPos).stride ∧
    let g := st'.groups[gPos]'hgPos
    let g' : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask
                                        slots := g.slots.set (Pure.ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
    st'' = Pure.commitUserAllocState st' gPos g'

@[expose] def SlottedOpenIdStep := SlottedOpenIdStepAt .gib64
@[simp] theorem SlottedOpenIdStepAt_gib64 : SlottedOpenIdStepAt .gib64 = SlottedOpenIdStep := rfl

theorem SlottedOpenIdStepAt.to_step {vg : VaGranularity} {fastSmall : Bool}
    {req physBudget slotsBudget allocId physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (h : SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem) :
    SlottedOpenStepAt vg fastSmall req physBudget slotsBudget st st'' physRem slotsRem := by
  obtain ⟨h1, h2, h3, h4, _, _, sc, gPos, st', hgPos, off, _, hsc, hch, hok, hex, hoff, hfit, hst⟩ := h
  exact ⟨h1, h2, h3, h4, sc, gPos, st', hgPos, off, hsc, hch, hok, hex, hoff, hfit, hst⟩

/-- `SlottedOpenStepAt` preserves `Pure.PoolStructInv`, threads `AllocSlotExtraPost`, and exposes
    musl's size-class bump usage guard (`usage_by_class[sc0] = 0 ∧ usage_by_class[sc0 + 1] ≤ 12`). -/
theorem SlottedOpenStepAt.poolStructInvBump {vg : VaGranularity} {fastSmall : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStepAt vg fastSmall req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length),
      sc < 48 ∧ SlottedSizeClassChoice req sc ∧
      (sc = Pure.sizeToClass req + 1 →
        (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
        (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12) ∧
      AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st'' gidLo =
        Pure.slottedUserAllocCountAfter st gidLo + (if gidLo ≤ (st'.groups[gPos]'hgPos).groupId then 1 else 0)) ∧
      st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes ∧
      st''.metaAreas = st'.metaAreas ∧ st''.freeMetaRing = st'.freeMetaRing ∧
      st''.availMetaCount = st'.availMetaCount ∧ st''.groups.length = st'.groups.length := by
  obtain ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hchoice, hok, hextra, ⟨_, hbump⟩, _, hst''⟩ := hstep
  obtain ⟨hgPos_ok, _, hp'', hsl'', hmm'', hsla'', hpb''⟩ :=
    Pure.PoolStructInv_commitUserAlloc_of_postOk (off := off) hsc48 hok (hextra.1 0 (hp.toInFlight 0))
  cases Subsingleton.elim hgPos_ok hgPos
  rw [← hst''] at hp'' hsl'' hmm'' hsla'' hpb''
  refine ⟨hp'', hsl''.trans (congrArg (· + 1) hextra.2.1), hmm''.trans hextra.2.2.1,
    sc, gPos, st', hgPos, hsc48, hchoice, hbump.usage_of_poolStructInv hp, hextra,
    fun gidLo => (hsla'' gidLo).trans (congrArg (· + _) (hextra.2.2.2.1 gidLo)),
    hpb'', ?_, ?_, ?_, ?_⟩
  all_goals rw [hst'']; simp [Pure.commitUserAllocState]

theorem SlottedOpenStep.poolStructInvBump {fastSmall : Bool} {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState} (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStep fastSmall req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧ Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length),
      sc < 48 ∧ SlottedSizeClassChoice req sc ∧
      (sc = Pure.sizeToClass req + 1 →
        (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
        (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12) ∧
      AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st'' gidLo =
        Pure.slottedUserAllocCountAfter st gidLo + (if gidLo ≤ (st'.groups[gPos]'hgPos).groupId then 1 else 0)) ∧
      st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes ∧
      st''.metaAreas = st'.metaAreas ∧ st''.freeMetaRing = st'.freeMetaRing ∧
      st''.availMetaCount = st'.availMetaCount ∧ st''.groups.length = st'.groups.length :=
  SlottedOpenStepAt.poolStructInvBump hp hstep

/-- `SlottedOpenStepAt` preserves `Pure.PoolStructInv` and threads `AllocSlotExtraPost`. -/
theorem SlottedOpenStepAt.poolStructInv {vg : VaGranularity} {fastSmall : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStepAt vg fastSmall req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length),
      sc < 48 ∧ SlottedSizeClassChoice req sc ∧
      AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st'' gidLo =
        Pure.slottedUserAllocCountAfter st gidLo + (if gidLo ≤ (st'.groups[gPos]'hgPos).groupId then 1 else 0)) ∧
      st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes ∧
      st''.metaAreas = st'.metaAreas ∧ st''.freeMetaRing = st'.freeMetaRing ∧
      st''.availMetaCount = st'.availMetaCount ∧ st''.groups.length = st'.groups.length := by
  obtain ⟨h1, h2, h3, sc, gPos, st', hgPos, hsc48, hch, _, hex, rest⟩ :=
    SlottedOpenStepAt.poolStructInvBump hp hstep
  exact ⟨h1, h2, h3, sc, gPos, st', hgPos, hsc48, hch, hex, rest⟩

theorem SlottedOpenStep.poolStructInv {fastSmall : Bool} {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState} (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStep fastSmall req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧ Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length),
      sc < 48 ∧ SlottedSizeClassChoice req sc ∧
      AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st'' gidLo =
        Pure.slottedUserAllocCountAfter st gidLo + (if gidLo ≤ (st'.groups[gPos]'hgPos).groupId then 1 else 0)) ∧
      st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes ∧
      st''.metaAreas = st'.metaAreas ∧ st''.freeMetaRing = st'.freeMetaRing ∧
      st''.availMetaCount = st'.availMetaCount ∧ st''.groups.length = st'.groups.length :=
  SlottedOpenStepAt.poolStructInv hp hstep

private theorem filter_map_set_eq_slotted {α β : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (p : α → Bool) (f : α → β)
    (hp : p v = p (xs[i]'hi)) (hf : f v = f (xs[i]'hi)) :
    ((xs.set i v).filter p).map f = (xs.filter p).map f := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp hf; dsimp only [List.set, List.filter]
      rw [hp]; cases p x <;> simp [hf]
    | succ j =>
      simp only [List.getElem_cons_succ] at hp hf; dsimp only [List.set, List.filter]
      cases p x <;> simp [ih (Nat.lt_of_succ_lt_succ hi) hp hf]

/-- Complete `OpenPoolPure` conservation and guarded root-`mmap` trichotomy across
    `SlottedOpenStepAt vg false` (`fastSmall = false`). -/
theorem SlottedOpenStepAt.openPoolDerived {vg : VaGranularity}
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStepAt vg false req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    Pure.heapPhysUsed st'' + physRem = Pure.heapPhysUsed st + physBudget ∧
    Pure.heapSlotsUsed st + slotsBudget ≤ Pure.heapSlotsUsed st'' + slotsRem ∧
    Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st ∧
    (st''.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length =
      (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length ∧
    ((∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st c ≤ 159) →
      (∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st'' c ≤ 159)) ∧
    ∃ sc < 48,
      SlottedSizeClassChoice req sc ∧
      Pure.heapSlotsUsed st'' ≤ Pure.heapSlotsUsed st + Pure.allocSlotSlotsNeed sc ∧
      (∀ c < sc, Pure.usageAtSc st'' c = Pure.usageAtSc st c ∧
        Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st c) ∧
      (Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount →
        st''.metaAreas.length = st.metaAreas.length ∧
        st.freeMetaRing.length + st.availMetaCount ≤
          st''.freeMetaRing.length + st''.availMetaCount + Pure.allocSlotMaxDepth sc + 1) ∧
      (st''.metaAreas.length = st.metaAreas.length ∨
        (st''.metaAreas.length = st.metaAreas.length + 1 ∧
          101 * st.metaAreas.length ≤ st''.groups.length)) ∧
      ((Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st) ∨
        ∃ (rSc cnt' pgLen : Nat),
          sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
          1 ≤ cnt' ∧ cnt' ≤ 32 ∧
          Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st + 1 ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st + pgLen ∧
          (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
          let cnt := Pure.exactAllocSlotCnt rSc (st.usageByClass.getD rSc 0#64).toNat
          2048 < cnt * Pure.sizeClassStride rSc + 16 ∧
          ((Pure.isGuardedCntOverride rSc cnt cnt' = true ∧
              pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride rSc + 16)) ∨
            (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
              (pgLen < Pure.sizeClassStride sc + 16 ∨
                (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) := by
  obtain ⟨hp'', hsl'', hmm'', _⟩ := SlottedOpenStepAt.poolStructInv hp hstep
  obtain ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hchoice, _, hextra, _, _, hst''⟩ := hstep
  obtain ⟨hphys_tr, hslots_tr, htr⟩ := hextra.2.2.2.2.2.2.2.2.2
  obtain ⟨hs_le, hm63p, hm63c, hlow, hsup, hma_or, hmed, hroot⟩ := htr.derived hsc48
  let g := st'.groups[gPos]'hgPos
  let g' : Pure.GroupDesc := { g with
    availMask := Pure.popLowestBit32 g.availMask
    slots := g.slots.set (Pure.ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
  have hlen_eq : ∀ p : Pure.GroupDesc → Bool, p g' = p g →
      (st''.groups.filter p).length = (st'.groups.filter p).length := fun p hp_eq => by
    rw [hst'']; simpa [Pure.commitUserAllocState] using congrArg List.length
      (filter_map_set_eq_slotted st'.groups hgPos g' p (fun _ => ()) hp_eq rfl)
  have hsum_eq : ∀ (p : Pure.GroupDesc → Bool) (f : Pure.GroupDesc → Nat), p g' = p g → f g' = f g →
      ((st''.groups.filter p).map f).sum = ((st'.groups.filter p).map f).sum := fun p f hp_eq hf_eq => by
    rw [hst'']; exact congrArg List.sum (filter_map_set_eq_slotted st'.groups hgPos g' p f hp_eq hf_eq)
  have hma_eq : st''.metaAreas.length = st'.metaAreas.length := by rw [hst'']; rfl
  have hfmr_eq : st''.freeMetaRing.length = st'.freeMetaRing.length := by rw [hst'']; rfl
  have havc_eq : st''.availMetaCount = st'.availMetaCount := by rw [hst'']; rfl
  have hgl_eq : st''.groups.length = st'.groups.length := by rw [hst'']; simp [Pure.commitUserAllocState]
  have hhp_eq : Pure.heapPhysUsed st'' = Pure.heapPhysUsed st' := by
    unfold Pure.heapPhysUsed; rw [hma_eq, hst'']; dsimp only [Pure.commitUserAllocState]
    rw [sum_physBytes_set (g' := g') hgPos rfl]
  have hhs_eq : Pure.heapSlotsUsed st'' = Pure.heapSlotsUsed st' := by
    unfold Pure.heapSlotsUsed Pure.mappedGroupCount; rw [hma_eq, hlen_eq _ rfl]
  have hm63p_eq : Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st' := hsum_eq _ _ rfl rfl
  have hm63c_eq : (st''.groups.filter (fun x => x.sc == Pure.MMAP_SC)).length =
      (st'.groups.filter (fun x => x.sc == Pure.MMAP_SC)).length := hlen_eq _ rfl
  have hslmc_eq : Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st' := hlen_eq _ rfl
  have hslp_eq : Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st' := hsum_eq _ _ rfl rfl
  have husg_eq : ∀ c, Pure.usageAtSc st'' c = Pure.usageAtSc st' c := fun c => hsum_eq _ _ rfl rfl
  have hnst_eq : ∀ c, Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st' c := fun c => hsum_eq _ _ rfl rfl
  refine ⟨hp'', hsl'', hmm'', by rw [hhp_eq]; exact hphys_tr, by rw [hhs_eq]; exact hslots_tr,
    hm63p_eq.trans hm63p, hm63c_eq.trans hm63c,
    fun hprev c hc9 hc19 => by rw [hnst_eq c]; exact hmed 0 (hp.toInFlight 0) hprev c hc9 hc19,
    sc, hsc48, hchoice, by rw [hhs_eq]; exact hs_le,
    fun c hc => ⟨(husg_eq c).trans (hlow c hc).1, (hnst_eq c).trans (hlow c hc).2⟩,
    fun hsup0 => by rw [hma_eq, hfmr_eq, havc_eq]; exact hsup hsup0,
    by rw [hma_eq, hgl_eq]; simpa using hma_or 0 (hp.toInFlight 0),
    by rw [hslmc_eq, hslp_eq]; exact hroot⟩

/-- Strengthened `OpenPoolPure` conservation, `inUse < 4 * cnt`-guarded root-`mmap` trichotomy,
    and musl's size-class bump usage guard (`usage_by_class[sc0] = 0 ∧ usage_by_class[sc0 + 1] ≤ 12`)
    across `SlottedOpenStepAt vg false` (`fastSmall = false`). -/
theorem SlottedOpenStepAt.openPoolRootCntGuardBump {vg : VaGranularity}
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStepAt vg false req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    Pure.heapPhysUsed st'' + physRem = Pure.heapPhysUsed st + physBudget ∧
    Pure.heapSlotsUsed st + slotsBudget ≤ Pure.heapSlotsUsed st'' + slotsRem ∧
    Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st ∧
    (st''.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length =
      (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length ∧
    ((∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st c ≤ 159) →
      (∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st'' c ≤ 159)) ∧
    (∀ c, Pure.usageAtSc st c ≤ Pure.usageAtSc st'' c) ∧
    ∃ sc < 48,
      SlottedSizeClassChoice req sc ∧
      (sc = Pure.sizeToClass req + 1 →
        (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
        (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12) ∧
      Pure.heapSlotsUsed st'' ≤ Pure.heapSlotsUsed st + Pure.allocSlotSlotsNeed sc ∧
      (∀ c < sc, Pure.usageAtSc st'' c = Pure.usageAtSc st c ∧
        Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st c) ∧
      (Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount →
        st''.metaAreas.length = st.metaAreas.length ∧
        st.freeMetaRing.length + st.availMetaCount ≤
          st''.freeMetaRing.length + st''.availMetaCount + Pure.allocSlotMaxDepth sc + 1) ∧
      (st''.metaAreas.length = st.metaAreas.length ∨
        (st''.metaAreas.length = st.metaAreas.length + 1 ∧
          101 * st.metaAreas.length ≤ st''.groups.length)) ∧
      ((Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st ∧
          ∀ c, 20 ≤ c → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∨
        ∃ (rSc cnt' pgLen : Nat),
          sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
          1 ≤ cnt' ∧ cnt' ≤ 32 ∧
          Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st + 1 ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st + pgLen ∧
          Pure.usageAtSc st'' rSc = Pure.usageAtSc st rSc + cnt' ∧
          (∀ c, 20 ≤ c → c ≠ rSc → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∧
          (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
          let inUse := (st.usageByClass.getD rSc 0#64).toNat
          let cnt := Pure.exactAllocSlotCnt rSc inUse
          inUse = Pure.usageAtSc st rSc ∧
          2048 < cnt * Pure.sizeClassStride rSc + 16 ∧
          ((Pure.isGuardedCntOverride rSc cnt cnt' = true ∧
              (cnt' = cnt ∨ inUse < 4 * cnt) ∧
              pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride rSc + 16)) ∨
            (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
              (pgLen < Pure.sizeClassStride sc + 16 ∨
                (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) := by
  obtain ⟨hp'', hsl'', hmm'', _⟩ := SlottedOpenStepAt.poolStructInv hp hstep
  obtain ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hchoice, _, hextra, ⟨_, hbump⟩, _, hst''⟩ := hstep
  obtain ⟨hphys_tr, hslots_tr, htr⟩ := hextra.2.2.2.2.2.2.2.2.2
  obtain ⟨hs_le, hm63p, hm63c, hlow, hsup, hma_or, hmed, _⟩ := htr.derived hsc48
  obtain ⟨husg_mono, hroot_g⟩ := htr.derived_rootCntGuard hsc48 (hp.toInFlight 0)
  let g := st'.groups[gPos]'hgPos
  let g' : Pure.GroupDesc := { g with
    availMask := Pure.popLowestBit32 g.availMask
    slots := g.slots.set (Pure.ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
  have hlen_eq : ∀ p : Pure.GroupDesc → Bool, p g' = p g →
      (st''.groups.filter p).length = (st'.groups.filter p).length := fun p hp_eq => by
    rw [hst'']; simpa [Pure.commitUserAllocState] using congrArg List.length
      (filter_map_set_eq_slotted st'.groups hgPos g' p (fun _ => ()) hp_eq rfl)
  have hsum_eq : ∀ (p : Pure.GroupDesc → Bool) (f : Pure.GroupDesc → Nat), p g' = p g → f g' = f g →
      ((st''.groups.filter p).map f).sum = ((st'.groups.filter p).map f).sum := fun p f hp_eq hf_eq => by
    rw [hst'']; exact congrArg List.sum (filter_map_set_eq_slotted st'.groups hgPos g' p f hp_eq hf_eq)
  have hma_eq : st''.metaAreas.length = st'.metaAreas.length := by rw [hst'']; rfl
  have hfmr_eq : st''.freeMetaRing.length = st'.freeMetaRing.length := by rw [hst'']; rfl
  have havc_eq : st''.availMetaCount = st'.availMetaCount := by rw [hst'']; rfl
  have hgl_eq : st''.groups.length = st'.groups.length := by rw [hst'']; simp [Pure.commitUserAllocState]
  have hhp_eq : Pure.heapPhysUsed st'' = Pure.heapPhysUsed st' := by
    unfold Pure.heapPhysUsed; rw [hma_eq, hst'']; dsimp only [Pure.commitUserAllocState]
    rw [sum_physBytes_set (g' := g') hgPos rfl]
  have hhs_eq : Pure.heapSlotsUsed st'' = Pure.heapSlotsUsed st' := by
    unfold Pure.heapSlotsUsed Pure.mappedGroupCount; rw [hma_eq, hlen_eq _ rfl]
  have hm63p_eq : Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st' := hsum_eq _ _ rfl rfl
  have hm63c_eq : (st''.groups.filter (fun x => x.sc == Pure.MMAP_SC)).length =
      (st'.groups.filter (fun x => x.sc == Pure.MMAP_SC)).length := hlen_eq _ rfl
  have hslmc_eq : Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st' := hlen_eq _ rfl
  have hslp_eq : Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st' := hsum_eq _ _ rfl rfl
  have husg_eq : ∀ c, Pure.usageAtSc st'' c = Pure.usageAtSc st' c := fun c => hsum_eq _ _ rfl rfl
  have hnst_eq : ∀ c, Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st' c := fun c => hsum_eq _ _ rfl rfl
  refine ⟨hp'', hsl'', hmm'', by rw [hhp_eq]; exact hphys_tr, by rw [hhs_eq]; exact hslots_tr,
    hm63p_eq.trans hm63p, hm63c_eq.trans hm63c,
    fun hprev c hc9 hc19 => by rw [hnst_eq c]; exact hmed 0 (hp.toInFlight 0) hprev c hc9 hc19,
    fun c => by rw [husg_eq c]; exact husg_mono c,
    sc, hsc48, hchoice, hbump.usage_of_poolStructInv hp, by rw [hhs_eq]; exact hs_le,
    fun c hc => ⟨(husg_eq c).trans (hlow c hc).1, (hnst_eq c).trans (hlow c hc).2⟩,
    fun hsup0 => by rw [hma_eq, hfmr_eq, havc_eq]; exact hsup hsup0,
    by rw [hma_eq, hgl_eq]; simpa using hma_or 0 (hp.toInFlight 0), ?_⟩
  rcases hroot_g with ⟨hmc0, hsp0, hu20_0⟩ |
    ⟨rSc, cnt', pgLen, h1, h2, h3, h4, h5, h6, hmc1, hsp1, hur1, hu20_1, hfull1, hin1, hgt1, hch1⟩
  · exact Or.inl ⟨hslmc_eq.trans hmc0, hslp_eq.trans hsp0, fun c hc => (husg_eq c).trans (hu20_0 c hc)⟩
  · exact Or.inr ⟨rSc, cnt', pgLen, h1, h2, h3, h4, h5, h6,
      hslmc_eq.trans hmc1, hslp_eq.trans hsp1, (husg_eq rSc).trans hur1,
      fun c hc hne => (husg_eq c).trans (hu20_1 c hc hne), hfull1, hin1, hgt1, hch1⟩

theorem SlottedOpenStep.openPoolRootCntGuardBump
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStep false req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    Pure.heapPhysUsed st'' + physRem = Pure.heapPhysUsed st + physBudget ∧
    Pure.heapSlotsUsed st + slotsBudget ≤ Pure.heapSlotsUsed st'' + slotsRem ∧
    Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st ∧
    (st''.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length =
      (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length ∧
    ((∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st c ≤ 159) →
      (∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st'' c ≤ 159)) ∧
    (∀ c, Pure.usageAtSc st c ≤ Pure.usageAtSc st'' c) ∧
    ∃ sc < 48,
      SlottedSizeClassChoice req sc ∧
      (sc = Pure.sizeToClass req + 1 →
        (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
        (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12) ∧
      Pure.heapSlotsUsed st'' ≤ Pure.heapSlotsUsed st + Pure.allocSlotSlotsNeed sc ∧
      (∀ c < sc, Pure.usageAtSc st'' c = Pure.usageAtSc st c ∧
        Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st c) ∧
      (Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount →
        st''.metaAreas.length = st.metaAreas.length ∧
        st.freeMetaRing.length + st.availMetaCount ≤
          st''.freeMetaRing.length + st''.availMetaCount + Pure.allocSlotMaxDepth sc + 1) ∧
      (st''.metaAreas.length = st.metaAreas.length ∨
        (st''.metaAreas.length = st.metaAreas.length + 1 ∧
          101 * st.metaAreas.length ≤ st''.groups.length)) ∧
      ((Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st ∧
          ∀ c, 20 ≤ c → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∨
        ∃ (rSc cnt' pgLen : Nat),
          sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
          1 ≤ cnt' ∧ cnt' ≤ 32 ∧
          Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st + 1 ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st + pgLen ∧
          Pure.usageAtSc st'' rSc = Pure.usageAtSc st rSc + cnt' ∧
          (∀ c, 20 ≤ c → c ≠ rSc → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∧
          (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
          let inUse := (st.usageByClass.getD rSc 0#64).toNat
          let cnt := Pure.exactAllocSlotCnt rSc inUse
          inUse = Pure.usageAtSc st rSc ∧
          2048 < cnt * Pure.sizeClassStride rSc + 16 ∧
          ((Pure.isGuardedCntOverride rSc cnt cnt' = true ∧
              (cnt' = cnt ∨ inUse < 4 * cnt) ∧
              pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride rSc + 16)) ∨
            (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
              (pgLen < Pure.sizeClassStride sc + 16 ∨
                (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) :=
  SlottedOpenStepAt.openPoolRootCntGuardBump hp hstep

/-- Strengthened `OpenPoolPure` conservation and `inUse < 4 * cnt`-guarded root-`mmap` trichotomy
    across `SlottedOpenStepAt vg false` (`fastSmall = false`), additionally tracking `usageAtSc`
    monotonicity and exact `rSc` slot growth `usageAtSc st'' rSc = usageAtSc st rSc + cnt'`. -/
theorem SlottedOpenStepAt.openPoolRootCntGuard {vg : VaGranularity}
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStepAt vg false req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    Pure.heapPhysUsed st'' + physRem = Pure.heapPhysUsed st + physBudget ∧
    Pure.heapSlotsUsed st + slotsBudget ≤ Pure.heapSlotsUsed st'' + slotsRem ∧
    Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st ∧
    (st''.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length =
      (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length ∧
    ((∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st c ≤ 159) →
      (∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st'' c ≤ 159)) ∧
    (∀ c, Pure.usageAtSc st c ≤ Pure.usageAtSc st'' c) ∧
    ∃ sc < 48,
      SlottedSizeClassChoice req sc ∧
      Pure.heapSlotsUsed st'' ≤ Pure.heapSlotsUsed st + Pure.allocSlotSlotsNeed sc ∧
      (∀ c < sc, Pure.usageAtSc st'' c = Pure.usageAtSc st c ∧
        Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st c) ∧
      (Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount →
        st''.metaAreas.length = st.metaAreas.length ∧
        st.freeMetaRing.length + st.availMetaCount ≤
          st''.freeMetaRing.length + st''.availMetaCount + Pure.allocSlotMaxDepth sc + 1) ∧
      (st''.metaAreas.length = st.metaAreas.length ∨
        (st''.metaAreas.length = st.metaAreas.length + 1 ∧
          101 * st.metaAreas.length ≤ st''.groups.length)) ∧
      ((Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st ∧
          ∀ c, 20 ≤ c → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∨
        ∃ (rSc cnt' pgLen : Nat),
          sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
          1 ≤ cnt' ∧ cnt' ≤ 32 ∧
          Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st + 1 ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st + pgLen ∧
          Pure.usageAtSc st'' rSc = Pure.usageAtSc st rSc + cnt' ∧
          (∀ c, 20 ≤ c → c ≠ rSc → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∧
          (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
          let inUse := (st.usageByClass.getD rSc 0#64).toNat
          let cnt := Pure.exactAllocSlotCnt rSc inUse
          inUse = Pure.usageAtSc st rSc ∧
          2048 < cnt * Pure.sizeClassStride rSc + 16 ∧
          ((Pure.isGuardedCntOverride rSc cnt cnt' = true ∧
              (cnt' = cnt ∨ inUse < 4 * cnt) ∧
              pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride rSc + 16)) ∨
            (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
              (pgLen < Pure.sizeClassStride sc + 16 ∨
                (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sc, hsc48, hch, _, rest⟩ :=
    SlottedOpenStepAt.openPoolRootCntGuardBump hp hstep
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sc, hsc48, hch, rest⟩

theorem SlottedOpenStep.openPoolRootCntGuard
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStep false req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    Pure.heapPhysUsed st'' + physRem = Pure.heapPhysUsed st + physBudget ∧
    Pure.heapSlotsUsed st + slotsBudget ≤ Pure.heapSlotsUsed st'' + slotsRem ∧
    Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st ∧
    (st''.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length =
      (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length ∧
    ((∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st c ≤ 159) →
      (∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st'' c ≤ 159)) ∧
    (∀ c, Pure.usageAtSc st c ≤ Pure.usageAtSc st'' c) ∧
    ∃ sc < 48,
      SlottedSizeClassChoice req sc ∧
      Pure.heapSlotsUsed st'' ≤ Pure.heapSlotsUsed st + Pure.allocSlotSlotsNeed sc ∧
      (∀ c < sc, Pure.usageAtSc st'' c = Pure.usageAtSc st c ∧
        Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st c) ∧
      (Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount →
        st''.metaAreas.length = st.metaAreas.length ∧
        st.freeMetaRing.length + st.availMetaCount ≤
          st''.freeMetaRing.length + st''.availMetaCount + Pure.allocSlotMaxDepth sc + 1) ∧
      (st''.metaAreas.length = st.metaAreas.length ∨
        (st''.metaAreas.length = st.metaAreas.length + 1 ∧
          101 * st.metaAreas.length ≤ st''.groups.length)) ∧
      ((Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st ∧
          ∀ c, 20 ≤ c → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∨
        ∃ (rSc cnt' pgLen : Nat),
          sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
          1 ≤ cnt' ∧ cnt' ≤ 32 ∧
          Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st + 1 ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st + pgLen ∧
          Pure.usageAtSc st'' rSc = Pure.usageAtSc st rSc + cnt' ∧
          (∀ c, 20 ≤ c → c ≠ rSc → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∧
          (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
          let inUse := (st.usageByClass.getD rSc 0#64).toNat
          let cnt := Pure.exactAllocSlotCnt rSc inUse
          inUse = Pure.usageAtSc st rSc ∧
          2048 < cnt * Pure.sizeClassStride rSc + 16 ∧
          ((Pure.isGuardedCntOverride rSc cnt cnt' = true ∧
              (cnt' = cnt ∨ inUse < 4 * cnt) ∧
              pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride rSc + 16)) ∨
            (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
              (pgLen < Pure.sizeClassStride sc + 16 ∨
                (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) :=
  SlottedOpenStepAt.openPoolRootCntGuard hp hstep

/-- ID-exposing open-state `AbiSpec` for `__libc_malloc_impl(req)` on `1 ≤ req < MMAP_THRESHOLD` at `vg`. -/
@[expose] def mallocImplSlottedOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let req := rb0.x0.toNat
    (match fastSmall with
     | false =>
       ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg ∧
         metaShiftGuardAt vg st 25⌝
     | true =>
       ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         (∀ sc, SlottedSizeClassChoice req sc → AllocSlotFastSmallPre sc req st physBudget slotsBudget) ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg⌝) ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat; let ptr := rb'.x0
    ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

abbrev mallocImplSlottedOpenIdSpec (γ : GName) (pl : LinkPlacement) (st : Pure.MallocngState)
    (retiredIds : List Nat) (pb sb sn : Nat) (fastSmall : Bool := false) : AbiSpec :=
  mallocImplSlottedOpenIdSpecAt .gib64 γ pl st retiredIds pb sb sn fastSmall

@[expose] def slottedOpenIdRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb'

abbrev slottedOpenIdRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (pb sb sn : Nat) (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  slottedOpenIdRetPostAt .gib64 γ pl rb0 st retiredIds pb sb sn fastSmall retPc

/-- Zero-tracking ID-exposing open-state `AbiSpec` for `__libc_malloc_impl(req)` on
    `1 ≤ req < MMAP_THRESHOLD` at `vg`: identical to `mallocImplSlottedOpenIdSpecAt` except that
    trimmed single-slot root-`mmap` allocations (`isTrimmedSingleMmapGroup = true`, where strong
    `__malloc_allzerop` returns `1`) preserve `ptsTo ptr .full (List.replicate req 0#8)` instead of
    weakening to `ptsToUninit`. -/
@[expose] def mallocImplSlottedOpenIdZeroSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat; let ptr := rb'.x0
    ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat) (isZero : Bool),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem ∧
        (∀ {gPos idx off} (hgPos : gPos < st''.groups.length)
           (hidx : idx < (st''.groups[gPos]'hgPos).slots.length),
           (st''.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
           (st''.groups[gPos]'hgPos).sc < 48 ∧
           isTrimmedSingleMmapGroup (st''.groups[gPos]'hgPos) = isZero)⌝ ∗
      (if isZero then ptsTo ptr .full (List.replicate req 0#8) else ptsToUninit ptr req) ∗
      MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

@[expose] def slottedOpenIdZeroRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb'

/-- Granularity-parameterized open-state `AbiSpec` for `__libc_malloc_impl(req)` on `1 ≤ req < MMAP_THRESHOLD`. -/
@[expose] def mallocImplSlottedOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat; let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenStepAt vg fastSmall req physBudget slotsBudget st st'' physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

/-- Open-state `AbiSpec` for `__libc_malloc_impl(req)` on `1 ≤ req < MMAP_THRESHOLD`. -/
@[expose] def mallocImplSlottedOpenSpec (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let req := rb0.x0.toNat
    (match fastSmall with
     | false =>
       ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝
     | true =>
       ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         (∀ sc, SlottedSizeClassChoice req sc → AllocSlotFastSmallPre sc req st physBudget slotsBudget) ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝) ∗
    mmapOpenHeapSep γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat; let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenStep fastSmall req physBudget slotsBudget st st'' physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
      mmapOpenHeapSep γ pl st'' retiredIds physRem slotsRem

@[simp] theorem mallocImplSlottedOpenSpecAt_gib64 (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastSmall : Bool) :
    mallocImplSlottedOpenSpecAt .gib64 γ pl st retiredIds pb sb sn fastSmall =
      mallocImplSlottedOpenSpec γ pl st retiredIds pb sb sn fastSmall := by
  cases fastSmall <;>
    (unfold mallocImplSlottedOpenSpecAt mallocImplSlottedOpenIdSpecAt mallocImplSlottedOpenSpec
     simp [mmapOpenHeapSepAt_gib64])

/-- Granularity-parameterized return postcondition at `rb0.x30` for open-state slotted allocation. -/
@[expose] def slottedOpenRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (mallocImplSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb'

/-- Return postcondition at `rb0.x30` for open-state slotted allocation. -/
@[expose] def slottedOpenRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (mallocImplSlottedOpenSpec γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb'

@[simp] theorem slottedOpenRetPostAt_gib64 (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastSmall : Bool) :
    slottedOpenRetPostAt .gib64 γ pl rb0 st retiredIds pb sb sn fastSmall =
      slottedOpenRetPost γ pl rb0 st retiredIds pb sb sn fastSmall := by
  funext retPc; unfold slottedOpenRetPostAt slottedOpenRetPost; simp [mallocImplSlottedOpenSpecAt_gib64]

theorem mallocImplSlottedOpenIdSpecAt_post_to_open (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool) (rb0 rb' : MachineRegs) :
    (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb' ⊢
    (mallocImplSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb' := by
  dsimp only [mallocImplSlottedOpenIdSpecAt, mallocImplSlottedOpenSpecAt]
  refine sepExists_elim fun allocId => sepExists_mono fun st'' =>
    sepExists_mono fun physRem => sepExists_mono fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hstep⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, h4, hstep.to_step⟩ ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ MallocngBlockWithId_to_block)

theorem slottedOpenIdRetPostAt_to_open (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool) (retPc : BitVec 64) :
    slottedOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall retPc ⊢
    slottedOpenRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall retPc := by
  unfold slottedOpenIdRetPostAt slottedOpenRetPostAt
  exact sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _
      (mallocImplSlottedOpenIdSpecAt_post_to_open vg γ pl st retiredIds physBudget slotsBudget
        stackNeed fastSmall rb0 rb'))))

theorem mallocImplSlottedOpenIdZeroSpecAt_post_to_id (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool) (rb0 rb' : MachineRegs) :
    (mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb' ⊢
    |==> (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb' := by
  dsimp only [mallocImplSlottedOpenIdZeroSpecAt, mallocImplSlottedOpenIdSpecAt]
  refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
    sepExists_elim fun physRem => sepExists_elim fun slotsRem =>
      sepExists_elim fun isZero => ?_
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hstep, _⟩ => ?_
  have hmem :
      (if isZero then ptsTo rb'.x0 .full (List.replicate rb0.x0.toNat 0#8)
       else ptsToUninit rb'.x0 rb0.x0.toNat) ⊢
      |==> ptsToUninit rb'.x0 rb0.x0.toNat := by
    cases isZero
    · exact bupd_intro _
    · simpa [List.length_replicate] using
        ptsTo_uninit_of_full rb'.x0 (List.replicate rb0.x0.toNat 0#8)
  refine Entails.trans (Entails.trans (sepConj_mono_left _ hmem) (bupd_frame_r _ _)) (bupd_mono ?_)
  refine Entails.trans ?_ (sepExists_intro _ allocId)
  refine Entails.trans ?_ (sepExists_intro _ st'')
  refine Entails.trans ?_ (sepExists_intro _ physRem)
  refine Entails.trans ?_ (sepExists_intro _ slotsRem)
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, hstep⟩ Entails.rfl

theorem slottedOpenIdZeroRetPostAt_to_id (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool) (retPc : BitVec 64) :
    slottedOpenIdZeroRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall retPc ⊢
    |==> slottedOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall retPc := by
  unfold slottedOpenIdZeroRetPostAt slottedOpenIdRetPostAt
  refine pure_sepConj_elim_left fun hret => ?_
  refine sepExists_elim fun rb' => ?_
  refine pure_sepConj_elim_left fun hcs => ?_
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _
      (mallocImplSlottedOpenIdZeroSpecAt_post_to_id vg γ pl st retiredIds physBudget slotsBudget
        stackNeed fastSmall rb0 rb'))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  refine pure_sepConj_intro_left hret (Entails.trans ?_ (sepExists_intro _ rb'))
  exact pure_sepConj_intro_left hcs Entails.rfl

/-! ## 3. V4 Slotted Callee Specs, Join (`BLK 20`), Slow `alloc_slot` (`BLK 37`), & Fast Pop (`BLK 17`) -/

/-- V4 `CallSpec` wrapper for `alloc_slot(sc, req)` matching `allocSlotSpecAt`. -/
@[expose] def allocSlotV4Spec (vg : VaGranularity) (pl : LinkPlacement) (sc req : Nat)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (fastSmall : Bool) :
    V4CallSpec SepProp where
  cc := miCcAllocSlot
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1] =>
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall).pre { x0 := x0, x1 := x1 }
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 _, .int .w64 _], [.int .w64 r0] =>
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall).post {} { x0 := r0 }
    | _, _ => ⌜False⌝

/-- V4 `Arm64EnvCtx` for the slotted path (`__unlock` + `alloc_slot` at a fixed `fastSmall`). -/
@[expose] def slottedEnvCtx (vg : VaGranularity) (pl : LinkPlacement) (fastSmall : Bool) : Arm64EnvCtx where
  symAddr := fun s =>
    if s == miSymDebruijn4681 then pl.atomAddr debruijn32_4681AtomId
    else if s == miSymSizeClasses then pl.atomAddr malloc_size_classesAtomId
    else if s == miSymLibc then pl.symAddr "__libc"
    else if s == miSymMallocLock then pl.symAddr "__malloc_lock"
    else if s == miSymMallocContext then pl.atomAddr malloc_contextAtomId
    else 0#64
  calls := fun sym cc spec =>
    (sym = miSymUnlock ∧ cc = miCcUnlock ∧ spec = mallocLockNoopV4Spec (pl.atomAddr malloc_lockAtom.id)) ∨
    (sym = miSymAllocSlot ∧ cc = miCcAllocSlot ∧
      ∃ sc req st pb sb, spec = allocSlotV4Spec vg pl sc req st pb sb fastSmall)
  callsInd := fun _ _ _ => False

theorem slottedEnvCtx_ok (vg : VaGranularity) (pl : LinkPlacement) (fastSmall : Bool) :
    MallocImplEnvOk pl (slottedEnvCtx vg pl fastSmall) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- V4 `|==>` return postcondition matching `mallocImplSlottedOpenIdZeroSpecAt`. -/
@[expose] def slottedZeroIdPost (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (req physBudget slotsBudget : Nat) (fastSmall : Bool) : List Val → SepProp :=
  fun rets =>
    |==> (match rets with
      | [.int .w64 ptr] =>
        ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat) (isZero : Bool),
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
            SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem ∧
            (∀ {gPos idx off} (hgPos : gPos < st''.groups.length)
               (hidx : idx < (st''.groups[gPos]'hgPos).slots.length),
               (st''.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
               (st''.groups[gPos]'hgPos).sc < 48 ∧
               isTrimmedSingleMmapGroup (st''.groups[gPos]'hgPos) = isZero)⌝ ∗
          (if isZero then ptsTo ptr .full (List.replicate req 0#8) else ptsToUninit ptr req) ∗
          MallocngBlockWithId γ allocId ptr req ∗
          mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem
      | _ => ⌜False⌝)

private theorem slotted_call_sc_trunc32 {sc : Nat} (hsc48 : sc < 48) :
    BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc))) =
      BitVec.ofNat 32 sc :=
  (by decide : ∀ j : Fin 48,
    BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 j.val))) =
      BitVec.ofNat 32 j.val) ⟨sc, hsc48⟩

private theorem slotted_idx_and_signbit_false {idx : Nat} (h : idx < 32) :
    (((BitVec.ofNat 64 idx) &&& 0x80000000#64) != 0#64) = false :=
  (by decide : ∀ j : Fin 32, (((BitVec.ofNat 64 j.val) &&& 0x80000000#64) != 0#64) = false) ⟨idx, h⟩

private theorem slotted_idx_zext32_trunc32 {idx : Nat} (h : idx < 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) = BitVec.ofNat 64 idx :=
  (by decide : ∀ j : Fin 32,
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 j.val)) = BitVec.ofNat 64 j.val) ⟨idx, h⟩

private theorem slotted_idx_shl32_ashr32 {idx : Nat} (h : idx < 32) :
    (BitVec.ofNat 64 idx <<< 32).sshiftRight 32 = BitVec.ofNat 64 idx :=
  (by decide : ∀ j : Fin 32,
    (BitVec.ofNat 64 j.val <<< 32).sshiftRight 32 = BitVec.ofNat 64 j.val) ⟨idx, h⟩

private theorem slotted_ctx_active_addr {ctxAddr : BitVec 64} {sc : Nat} (hsc48 : sc < 48) :
    (ctxAddr + (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) <<< 3)) + 0x50#64 =
      ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc) := by
  rw [sxtw_lsl3_ofNat_lt48 hsc48]; bv_omega

private theorem slotted_m_eq0_false {m : BitVec 64} (hm : m ≠ 0#64) : (m == 0#64) = false :=
  beq_false_of_ne hm

private theorem slotted_zero_or64 (x : BitVec 64) : (0#64 ||| x) = x := BitVec.zero_or

private theorem slotted_lsb_eq_zero_iff (m : BitVec 32) :
    (((0#32 - m) &&& m) == 0#32) = (m == 0#32) := by
  by_cases h : m = 0#32
  · subst h; rfl
  · have hlsb := (Pure.lsb_eq_shiftLeft_ctz32 h).1
    have hk := Pure.ctz32Pure_lt_32 m
    have hne1 : (1#32 <<< Pure.ctz32Pure m) ≠ 0#32 := by
      intro hz; have := congrArg (fun x => x.getLsbD (Pure.ctz32Pure m)) hz; simp [hk] at this
    rw [hlsb, beq_false_of_ne hne1, beq_false_of_ne h]

private theorem slotted_fast_pop_arith (availMask : BitVec 32) (hne : availMask ≠ 0#32) :
    let lsb := (0#32 - availMask) &&& availMask
    let k := Pure.ctz32Pure availMask
    let dIdx := Pure.ctz32DebruijnIdx availMask
    BitVec.truncate 32 (BitVec.zeroExtend 64 availMask) - BitVec.truncate 32 (BitVec.zeroExtend 64 lsb) =
      Pure.popLowestBit32 availMask ∧
    BitVec.zeroExtend 64
      ((((0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 lsb)) &&&
          BitVec.truncate 32 (BitVec.zeroExtend 64 lsb)) *
        bvInsertBits 16 16 0x0000e629#32 0x0000076b#32) >>> 27) = BitVec.ofNat 64 dIdx ∧
    BitVec.zeroExtend 64 (Pure.debruijn32Bytes.getD dIdx 0#8) = BitVec.ofNat 64 k := by
  intro lsb k dIdx
  have htz : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := fun x => by
    ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
  have hconst : bvInsertBits 16 16 0x0000e629#32 0x0000076b#32 = 0x076be629#32 := by decide
  have hk32 : k < 32 := Pure.ctz32Pure_lt_32 availMask
  have hlsb_pow : lsb = 1#32 <<< k := (Pure.lsb_eq_shiftLeft_ctz32 hne).1
  have hlsb_ne : lsb ≠ 0#32 := by
    rw [hlsb_pow]; intro hz; have := congrArg (fun x => x.getLsbD k) hz; simp [hk32] at this
  have hlsb_idem : (0#32 - lsb) &&& lsb = lsb := by
    have h1 := (Pure.lsb_eq_shiftLeft_ctz32 hlsb_ne).1
    rw [hlsb_pow] at h1 ⊢
    rw [Pure.ctz32Pure_pow2 hk32] at h1
    exact h1
  have hd_eq : BitVec.zeroExtend 64 ((lsb * 0x076be629#32) >>> 27) = BitVec.ofNat 64 dIdx := by
    dsimp only [dIdx, Pure.ctz32DebruijnIdx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl
  have hbyte : Pure.debruijn32Bytes.getD dIdx 0#8 = BitVec.ofNat 8 k := by
    have hd32 : dIdx < 32 := Pure.ctz32DebruijnIdx_lt_32 availMask
    have hlen : dIdx < Pure.debruijn32Bytes.length := by rw [Pure.debruijn32Bytes_length]; exact hd32
    have hdef : Pure.debruijn32Bytes.getD dIdx 0#8 = Pure.debruijn32Bytes.getD dIdx 0xff#8 := by
      unfold List.getD; rw [List.getElem?_eq_getElem hlen]; rfl
    rw [hdef]
    dsimp only [dIdx, Pure.ctz32DebruijnIdx]
    rw [show (0#32 - availMask &&& availMask) = lsb from rfl, hlsb_pow]
    exact Pure.debruijn32_ctz hk32
  refine ⟨?_, ?_, ?_⟩
  · rw [htz availMask, htz lsb, ← Pure.popLowestBit32_eq_sub]
  · rw [htz lsb, hlsb_idem, hconst]; exact hd_eq
  · rw [hbyte]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : k < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

private theorem slotted_fit_of_choice {req sc : Nat} (hreq_hi : req < Pure.MMAP_THRESHOLD)
    (hsc48 : sc < 48) (hchoice : SlottedSizeClassChoice req sc) :
    req + 4 ≤ Pure.sizeClassStride sc := by
  have h0 := Pure.sizeToClass_stride_ge hreq_hi
  rcases hchoice.to_or with rfl | rfl
  · exact h0
  · exact Nat.le_trans h0 (sizeClassStride_mono (by omega) hsc48)

private theorem slotted_allocSlot_mode_pre {vg : VaGranularity} {fastSmall : Bool}
    {sc req physBudget slotsBudget : Nat} {st : Pure.MallocngState}
    (hreq_lo : 1 ≤ req) (hreq_hi : req < Pure.MMAP_THRESHOLD)
    (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hmode_pre :
      if fastSmall then
        ∀ sc', SlottedSizeClassChoice req sc' → AllocSlotFastSmallPre sc' req st physBudget slotsBudget
      else
        Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
          metaShiftGuardAt vg st 25) :
    if fastSmall then AllocSlotFastSmallPre sc req st physBudget slotsBudget
    else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
      metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1) := by
  cases fastSmall
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmode_pre ⊢
    exact ⟨Nat.le_trans (Pure.allocSlotPhysNeed_le_mallocPhysCost hreq_lo hreq_hi hsc48 hsc_choice.to_or) hmode_pre.1,
      Nat.le_trans (Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc req hreq_hi) hmode_pre.2.1,
      metaShiftGuardAt_mono hmode_pre.2.2 (by split <;> omega)⟩
  · simp only [↓reduceIte] at hmode_pre ⊢
    exact hmode_pre sc hsc_choice

private theorem slotted_rem_lt_of_stride {s req : Nat} (hs : s < 2 ^ 31) : (s - 4) - req < 2 ^ 31 := by omega
private theorem slotted_idx0_of_le0 {idx : Nat} (h : idx ≤ 0) : idx = 0 := by omega
private theorem slotted_zero_lt_of_eq1 {n : Nat} (h : n = 1) : 0 < n := by omega
private theorem slotted_aid_ge {st stMid : Pure.MallocngState}
    (htbl : stMid.allocTable = st.allocTable) (hnone : stMid.allocTable stMid.nextAllocId = none) :
    st.nextAllocId ≤ stMid.nextAllocId := by
  have h0 : st.allocTable stMid.nextAllocId = none := htbl ▸ hnone
  unfold Pure.MallocngState.allocTable at h0; split at h0
  · cases h0
  · by_cases hlt : stMid.nextAllocId < st.nextAllocId <;> simp [hlt] at h0; omega

private theorem slotted_fast_ok_of_inv {st : Pure.MallocngState} {sc req gPos : Nat}
    (hinv : Pure.MallocngStateInv st) (hreq_hi : req < Pure.MMAP_THRESHOLD)
    (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hgPos : gPos < st.groups.length) (hg_sc : (st.groups[gPos]'hgPos).sc = sc)
    (hmask_ne : (st.groups[gPos]'hgPos).availMask ≠ 0#32) :
    Pure.AllocSlotPostOk sc req st gPos := by
  have hfit_sc := slotted_fit_of_choice hreq_hi hsc48 hsc_choice
  have hstr_ge := (inv_groups_wf hinv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hg_sc ▸ hsc48) (Or.inl hmask_ne)
  exact Pure.AllocSlotPostOk.of_inv hinv hgPos hg_sc hmask_ne (by rw [hg_sc] at hstr_ge; omega)

/-- V4 slotted join (`BLK 20 -> 53`): runs `mallocImpl_enframe_blk20_zero_single_mmap_at`
    (for trimmed single-slot root-`mmap` groups) or `mallocImpl_enframe_blk20_at` (for general
    slotted groups), then commits `Pure.commitAllocSlotUserAlloc_inv` and `ghostNatMap_insert`
    inside the return `|==>`. -/
private theorem step_slotted_join_blk20 {vg : VaGranularity} {ctx : SepProp} [SepPersistent ctx]
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {γ : GName} {pl : LinkPlacement}
    {st stMid : Pure.MallocngState} {retiredIds : List Nat}
    {sc req gPos physBudget slotsBudget physBudget' slotsBudget' : Nat} {fastSmall : Bool}
    {v19 : BitVec 64}
    (hpl : MallocngPlacement pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsc48 : sc < 48) (hchoice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc)
    (hreq_hi : req < Pure.MMAP_THRESHOLD)
    (hgPos : gPos < stMid.groups.length) (hok : Pure.AllocSlotPostOk sc req stMid gPos)
    (hextra : AllocSlotExtraPost fastSmall sc req st stMid gPos physBudget slotsBudget physBudget' slotsBudget')
    (htbl_eq : stMid.allocTable = st.allocTable)
    (hpb_le : physBudget' ≤ physBudget) (hsb_le : slotsBudget' ≤ slotsBudget)
    (hphys_cap' : 4096 * stMid.metaAreas.length +
      (stMid.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg) :
    let g := stMid.groups[gPos]'hgPos
    let idx := Pure.ctz32Pure g.availMask
    (ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
      allocMetaStateSepAt vg pl stMid physBudget' slotsBudget' ∗
      allocSlotGroupsPostSepAt vg stMid gPos) ⊢
    miWp (slottedEnvCtx vg pl fastSmall) cfg ab
      (slottedZeroIdPost vg γ pl st retiredIds req physBudget slotsBudget fastSmall)
      tailPost onExit 20
      [.int .w64 (BitVec.ofNat 64 req),
       .int .w64 v19,
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 (pl.symAddr "__malloc_lock" &&& 0xfffffffffffff000#64),
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 idx)] := by
  intro g idx
  let g_pop : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask }
  obtain ⟨hgPos_sf, hidx_len, hdr3, hsl_free, hsc_g, _, hfit0, hga_nz, hga_16,
    hlast, _, hidx_le, _, hva_pure⟩ := Pure.AllocSlotPostOk.slot_free_props hsc48 hok
  cases Subsingleton.elim hgPos_sf hgPos
  have hmp52 : g.mapPages < 2 ^ 52 := mapPages_lt_2p52_of_postOk hok hgPos
  have hstr_lt : g.stride < 2 ^ 31 := Pure.AllocSlotPostOk.stride_lt_2pow31 sc req stMid gPos hgPos hsc48 hok
  have hrem_lt : (g_pop.stride - 4) - req < 2 ^ 31 := slotted_rem_lt_of_stride hstr_lt
  have hsc_cases : g_pop.sc < 48 ∨ (g_pop.sc = Pure.MMAP_SC ∧ g_pop.lastIdx = 0 ∧ 0 < g_pop.mapPages) :=
    Or.inl (by change g.sc < 48; rw [hsc_g]; exact hsc48)
  have hlock_pg : (pl.symAddr "__malloc_lock" &&& 0xfffffffffffff000#64) =
      (pl.atomAddr malloc_lockAtom.id &&& 0xfffffffffffff000#64) := by
    rw [hpl.sym_malloc_lock]
  have hunl : (slottedEnvCtx vg pl fastSmall).calls miSymUnlock miCcUnlock
      (mallocLockNoopV4Spec (pl.atomAddr malloc_lockAtom.id)) := Or.inl ⟨rfl, rfl, rfl⟩
  let F_enf : SepProp := ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    ghostNatMapAuth γ stMid.allocTable ∗ sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    allocMetaStateSepAt vg pl stMid physBudget' slotsBudget' ∗
    sepList (groupSepAt vg) (stMid.groups.take gPos ++ stMid.groups.drop (gPos + 1))
  have hfinish : ∀ (isZero : Bool) (hisZero : isTrimmedSingleMmapGroup g = isZero) (off : Nat),
      let ptr := g_pop.slotAddr idx + BitVec.ofNat 64 (16 * off)
      let g' := { g_pop with slots := g_pop.slots.set idx (.userAlloc stMid.nextAllocId req off) }
      off ≤ 255 → 16 * off + req + 4 ≤ g_pop.stride →
      (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ groupSepAt vg g' ∗
        (if isZero then ptsTo ptr .full (List.replicate req 0#8) else ptsToUninit ptr req) ∗ F_enf) ⊢
      slottedZeroIdPost vg γ pl st retiredIds req physBudget slotsBudget fastSmall [.int .w64 ptr] := by
    intro isZero hisZero off ptr g' hoff255 hfit'
    let st'' := Pure.commitUserAllocState stMid gPos g'
    let info : Pure.BlockInfo :=
      { ptr := ptr, reqSize := req, groupId := g.groupId, slotIdx := idx, offUnits := off, sc := g.sc, mapPages := g.mapPages }
    obtain ⟨hinv'', hnone'', htbl''⟩ := Pure.commitAllocSlotUserAlloc_inv hsc48 hok hgPos hreq_hi hoff255 hfit'
    obtain ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ :=
      slot_ptr_props hga_nz hga_16 (groupStride_mod16 hsc_cases) hidx_le hfit' hva_pure
    have hcap'' : 4096 * st''.metaAreas.length +
        (st''.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg := by
      dsimp only [st'', Pure.commitUserAllocState]
      rw [sum_physBytes_set (g' := g') hgPos rfl]; exact hphys_cap'
    have ham_eq := (allocMetaStateSepAt_commitUserAlloc (vg := vg) pl stMid gPos hgPos g' rfl rfl physBudget' slotsBudget').symm
    have hgrps_eq := sepList_set (groupSepAt vg) stMid.groups gPos hgPos g'
    let bufSep : SepProp :=
      if isZero then ptsTo ptr .full (List.replicate req 0#8) else ptsToUninit ptr req
    let R_post : SepProp :=
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗ allocMetaStateSepAt vg pl stMid physBudget' slotsBudget' ∗
      (groupSepAt vg g' ∗ sepList (groupSepAt vg) (stMid.groups.take gPos ++ stMid.groups.drop (gPos + 1))) ∗ bufSep
    have hghost_upd : (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ groupSepAt vg g' ∗ bufSep ∗ F_enf) ⊢
        |==> ((ghostNatMapAuth γ st''.allocTable ∗
          ghostNatMapFrag γ stMid.nextAllocId .full (Pure.encodeBlockInfo info)) ∗ R_post) := by
      refine Entails.trans (Q := ghostNatMapAuth γ stMid.allocTable ∗ R_post) (by dsimp only [F_enf, R_post]; sep_frame) ?_
      have hins := mmap63_sep_apply_left (ghostNatMap_insert (γ := γ) (Pure.encodeBlockInfo info) hnone'') (bupd_frame_r _ R_post)
      have htbl_eq'' : st''.allocTable =
          (fun k' => if k' = stMid.nextAllocId then some (Pure.encodeBlockInfo info) else stMid.allocTable k') := htbl''
      rw [← htbl_eq''] at hins; exact hins
    dsimp only [slottedZeroIdPost]
    refine Entails.trans hghost_upd (bupd_mono ?_)
    have hblk_intro : ghostNatMapFrag γ stMid.nextAllocId .full (Pure.encodeBlockInfo info) ⊢
        MallocngBlockWithId γ stMid.nextAllocId ptr req := by
      unfold MallocngBlockWithId
      refine Entails.trans ?_ (sepExists_intro _ info)
      have hp_blk : ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          info.ptr = ptr ∧ info.reqSize = req := ⟨hptr_nz, hptr_16, hptr_64, rfl, rfl⟩
      sep_frame
    let heapPre : SepProp := ghostNatMapAuth γ st''.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      allocMetaStateSepAt vg pl stMid physBudget' slotsBudget' ∗
      (groupSepAt vg g' ∗ sepList (groupSepAt vg) (stMid.groups.take gPos ++ stMid.groups.drop (gPos + 1)))
    have hheap_eq : heapPre ⊢ mmapOpenHeapSepAt vg γ pl st'' retiredIds physBudget' slotsBudget' := by
      dsimp only [heapPre]; rw [ham_eq, hgrps_eq]; unfold mmapOpenHeapSepAt; sep_frame
    have haid_ge : st.nextAllocId ≤ stMid.nextAllocId := slotted_aid_ge htbl_eq hnone''
    have hstep_out : SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' stMid.nextAllocId physBudget' slotsBudget' :=
      ⟨hinv'', hcap'', hpb_le, hsb_le, haid_ge, rfl, sc, gPos, stMid, hgPos, off, rfl, hsc48, hchoice, hok, hextra,
        ⟨Nat.lt_succ_of_le hoff255, hbump⟩, hfit', rfl⟩
    have htrim_out : ∀ {gPos0 idx0 off0 : Nat} (hgPos0 : gPos0 < st''.groups.length)
        (hidx0 : idx0 < (st''.groups[gPos0]'hgPos0).slots.length),
        (st''.groups[gPos0]'hgPos0).slots[idx0]'hidx0 = .userAlloc stMid.nextAllocId req off0 →
        (st''.groups[gPos0]'hgPos0).sc < 48 ∧
        isTrimmedSingleMmapGroup (st''.groups[gPos0]'hgPos0) = isZero := by
      intro gPos0 idx0 off0 hgPos0 hidx0 hsl0
      let hres := commitUserAlloc_slot_isTrimmed (idx := idx) (off := off) hsc48 hgPos hok hgPos0 hidx0 hsl0
      exact ⟨hres.1, hres.2.trans hisZero⟩
    have hpure_post : ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' stMid.nextAllocId physBudget' slotsBudget' ∧
        (∀ {gPos0 idx0 off0 : Nat} (hgPos0 : gPos0 < st''.groups.length)
          (hidx0 : idx0 < (st''.groups[gPos0]'hgPos0).slots.length),
          (st''.groups[gPos0]'hgPos0).slots[idx0]'hidx0 = .userAlloc stMid.nextAllocId req off0 →
          (st''.groups[gPos0]'hgPos0).sc < 48 ∧
          isTrimmedSingleMmapGroup (st''.groups[gPos0]'hgPos0) = isZero) :=
      ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep_out, htrim_out⟩
    refine Entails.trans (Q := ghostNatMapFrag γ stMid.nextAllocId .full (Pure.encodeBlockInfo info) ∗
        (heapPre ∗ bufSep))
      (by dsimp only [R_post, heapPre]; sep_frame) (mmap63_sep_apply_left hblk_intro ?_)
    refine Entails.trans (Q := heapPre ∗ (MallocngBlockWithId γ stMid.nextAllocId ptr req ∗ bufSep))
      (by sep_perm) (mmap63_sep_apply_left hheap_eq ?_)
    refine Entails.trans ?_ (sepExists_intro _ stMid.nextAllocId)
    refine Entails.trans ?_ (sepExists_intro _ st'')
    refine Entails.trans ?_ (sepExists_intro _ physBudget')
    refine Entails.trans ?_ (sepExists_intro _ slotsBudget')
    refine Entails.trans ?_ (sepExists_intro _ isZero)
    exact pure_sepConj_intro_left hpure_post (by dsimp only [bufSep]; sep_perm)
  rw [show ([Val.int .w64 (BitVec.ofNat 64 req), Val.int .w64 v19, Val.int .w64 (BitVec.ofNat 64 idx),
        Val.int .w64 (pl.symAddr "__malloc_lock" &&& 0xfffffffffffff000#64), Val.int .w64 g.metaAddr,
        Val.int .w64 (BitVec.ofNat 64 idx)] : List Val) =
      [Val.int .w64 (BitVec.ofNat 64 req), Val.int .w64 v19, Val.int .w64 (BitVec.ofNat 64 idx),
        Val.int .w64 (pl.atomAddr malloc_lockAtom.id &&& 0xfffffffffffff000#64), Val.int .w64 g.metaAddr,
        Val.int .w64 (BitVec.ofNat 64 idx)] by rw [hlock_pg]]
  by_cases htr : isTrimmedSingleMmapGroup g = true
  · have htr_p : g.sc < 48 ∧ g.lastIdx = 0 ∧ 0 < g.mapPages ∧
        g.mapPages * 4096 - 16 < Pure.sizeClassStride g.sc := by
      simpa [isTrimmedSingleMmapGroup] using htr
    have hidx0 : idx = 0 := slotted_idx0_of_le0 (htr_p.2.1 ▸ hidx_le)
    have hlen1 : g.slots.length = 1 := by
      rcases hok with ⟨hinv', hgPos', _, hav_ne, _⟩ | ⟨st₁, mA, gA, mp, hdr, _, hstMid, hgPos_eq⟩
      · cases Subsingleton.elim hgPos' hgPos
        have hf_tr := isTrimmedSingleMmapGroup_false_of_inv hinv' hgPos hav_ne
        rw [htr] at hf_tr; cases hf_tr
      · subst hstMid hgPos_eq
        simp [g, Pure.insertRootMmapGroupState, Pure.mkRootMmapGroup]
    have hstr_mp : g_pop.stride = g_pop.mapPages * 4096 - 16 := by
      change g.stride = g.mapPages * 4096 - 16
      unfold Pure.GroupDesc.stride Pure.groupStride
      simp [htr_p.2.1, htr_p.2.2.1]
    have henf_eq := groupSepPoppedForSlotAt_trimmed_eq_enframe (vg := vg) g htr hlen1
    have hargs0 : ([Val.int .w64 (BitVec.ofNat 64 req), Val.int .w64 v19, Val.int .w64 (BitVec.ofNat 64 idx),
        Val.int .w64 (pl.atomAddr malloc_lockAtom.id &&& 0xfffffffffffff000#64), Val.int .w64 g.metaAddr,
        Val.int .w64 (BitVec.ofNat 64 idx)] : List Val) =
      [Val.int .w64 (BitVec.ofNat 64 req), Val.int .w64 v19, Val.int .w64 (BitVec.ofNat 64 0),
        Val.int .w64 (pl.atomAddr malloc_lockAtom.id &&& 0xfffffffffffff000#64), Val.int .w64 g_pop.metaAddr,
        Val.int .w64 (BitVec.ofNat 64 0)] := by
      rw [hidx0]
    rw [hargs0]
    refine Entails.trans (Q :=
        ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g_pop.metaAddr + 16#64) .full g_pop.groupAddr ∗
        ptsToU64 (g_pop.metaAddr + 32#64) .full
          (Pure.packMetaFlags g_pop.lastIdx g_pop.freeable g_pop.sc g_pop.mapPages) ∗
        ptsTo (g_pop.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
        ptsTo (g_pop.groupAddr + 16#64) .full (List.replicate (g_pop.mapPages * 4096 - 20) 0#8) ∗
        groupSepEnframeRestAt vg g_pop 0 ∗ F_enf)
      (by
        rw [slottedGhostGlobalsSep_eq, allocSlotGroupsPostSepAt_eq_extract_popped vg stMid hgPos, ← htbl_eq]
        dsimp only [F_enf, g_pop, g] at henf_eq ⊢
        rw [henf_eq]; sep_perm) ?_
    refine mallocImpl_enframe_blk20_zero_single_mmap_at (vg := vg) (ctx := ctx) (F := F_enf)
      (g := g_pop) (req := req) (allocId := stMid.nextAllocId)
      hpl (slottedEnvCtx_ok vg pl fastSmall) hunl hsc_ro
      (Or.inl htr_p.1) htr_p.2.1 htr_p.2.2.1 hstr_mp hmp52 (slotted_zero_lt_of_eq1 hlen1)
      hfit0 hrem_lt hva_pure fun off hoff255 hfit' => ?_
    simpa only [hidx0, ↓reduceIte] using hfinish true htr off hoff255 hfit'
  · have htr_f : isTrimmedSingleMmapGroup g = false := Bool.eq_false_iff.mpr htr
    have hg_unfold : groupSepPoppedForSlotAt vg g = groupSepAt vg g_pop := by
      unfold groupSepPoppedForSlotAt groupSepPoppedAt; simp [htr_f, g_pop]
    refine Entails.trans (Q := ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        groupSepAt vg g_pop ∗ F_enf)
      (by
        rw [slottedGhostGlobalsSep_eq, allocSlotGroupsPostSepAt_eq_extract_popped vg stMid hgPos, ← htbl_eq]
        dsimp only [F_enf, g_pop, g] at hg_unfold ⊢
        rw [hg_unfold]; sep_perm) ?_
    refine mallocImpl_enframe_blk20_at (vg := vg) (ctx := ctx) (F := F_enf)
      (g := g_pop) (idx := idx) (req := req) (allocId := stMid.nextAllocId)
      hpl (slottedEnvCtx_ok vg pl fastSmall) hunl hsc_ro
      hlast hmp52 hsc_cases hidx_le hidx_len hsl_free hfit0 hrem_lt hva_pure
      fun off hoff255 hfit' => ?_
    simpa only [Bool.false_eq_true, ↓reduceIte] using hfinish false htr_f off hoff255 hfit'

private theorem allocSlotV4Spec_pre_intro {vg : VaGranularity} {pl : LinkPlacement}
    {sc req physBudget slotsBudget : Nat} {st : Pure.MallocngState} {fastSmall : Bool}
    {x0 x1 : BitVec 64} {F : SepProp}
    (hsc48 : sc < 48) (hreq_hi : req < Pure.MMAP_THRESHOLD) (hfit_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hx0 : BitVec.setWidth 32 x0 = BitVec.ofNat 32 sc) (hx1 : x1 = BitVec.ofNat 64 req)
    (hinv : Pure.MallocngStateInv st)
    (has_mode : if fastSmall then AllocSlotFastSmallPre sc req st physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
        metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1))
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg) :
    (F ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
      (allocSlotV4Spec vg pl sc req st physBudget slotsBudget fastSmall).pre [.int .w64 x0, .int .w64 x1] ∗ F := by
  dsimp only [allocSlotV4Spec, allocSlotSpecAt]
  have hpre : sc < 48 ∧ req < Pure.MMAP_THRESHOLD ∧ req + 4 ≤ Pure.sizeClassStride sc ∧
      BitVec.setWidth 32 x0 = BitVec.ofNat 32 sc ∧ x1 = BitVec.ofNat 64 req ∧
      Pure.MallocngStateInv st ∧
      (if fastSmall then AllocSlotFastSmallPre sc req st physBudget slotsBudget
       else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
         metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1)) ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg :=
    ⟨hsc48, hreq_hi, hfit_sc, hx0, hx1, hinv, has_mode, hphys_cap⟩
  unfold allocSlotStateSepAt
  sep_frame

private theorem allocSlotV4Spec_post_ok {vg : VaGranularity} {pl : LinkPlacement}
    {sc req physBudget slotsBudget : Nat} {st : Pure.MallocngState} {fastSmall : Bool}
    {x0 x1 rv : BitVec 64} :
    (allocSlotV4Spec vg pl sc req st physBudget slotsBudget fastSmall).post
      [.int .w64 x0, .int .w64 x1] [.int .w64 rv] ⊢
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall).post {} { x0 := rv } :=
  Entails.rfl

private theorem allocSlotV4Spec_post_other {vg : VaGranularity} {pl : LinkPlacement}
    {sc req physBudget slotsBudget : Nat} {st : Pure.MallocngState} {fastSmall : Bool}
    {x0 x1 : BitVec 64} (rets : List Val) (hne : ∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) :
    (allocSlotV4Spec vg pl sc req st physBudget slotsBudget fastSmall).post
      [.int .w64 x0, .int .w64 x1] rets ⊢ ⌜False⌝ := by
  dsimp only [allocSlotV4Spec]
  rcases rets with _ | ⟨r0, _ | _⟩
  · exact Entails.rfl
  · cases r0 with
    | int w v =>
      cases w with
      | w64 => exact absurd rfl (hne v)
      | _ => exact Entails.rfl
    | _ => exact Entails.rfl
  · cases r0 with
    | int w _ => cases w <;> exact Entails.rfl
    | _ => exact Entails.rfl

private theorem allocSlotV4Spec_post_elim {vg : VaGranularity} {pl : LinkPlacement}
    {sc req physBudget slotsBudget : Nat} {st : Pure.MallocngState} {fastSmall : Bool}
    {rv : BitVec 64} {F Q : SepProp}
    (h : ∀ (st' : Pure.MallocngState) (gPos : Nat) (hgPos : gPos < st'.groups.length)
        (physBudget' slotsBudget' : Nat),
      let g := st'.groups[gPos]'hgPos
      Pure.AllocSlotPostOk sc req st' gPos →
      activeHeadMetaAddr st' sc = g.metaAddr →
      st'.allocTable = st.allocTable →
      rv = BitVec.ofNat 64 (Pure.ctz32Pure g.availMask) →
      AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget' →
      physBudget' ≤ physBudget → slotsBudget' ≤ slotsBudget →
      4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤
        maxHeapPhysInit vg →
      (allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗ allocSlotGroupsPostSepAt vg st' gPos ∗ F) ⊢ Q) :
    ((allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall).post {} { x0 := rv } ∗ F) ⊢ Q := by
  dsimp only [allocSlotSpecAt]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun st' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun gPos => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rest => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun physBudget' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun slotsBudget' => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hgPos, hok, _, hring, _, htbl_eq, _, hrv_eq,
      hex1, hex2, hex3, hex4, hex5, hex6, hex7, hpb_le, hsb_le, hphys_cap'⟩ => ?_
  have hhead_m : activeHeadMetaAddr st' sc = (st'.groups[gPos]'hgPos).metaAddr :=
    activeHeadMetaAddr_of_postOk hok hgPos hring
  refine Entails.trans (by sep_perm)
    (h st' gPos hgPos physBudget' slotsBudget' hok hhead_m htbl_eq hrv_eq
      ⟨hex1, hex2, hex3, hex4, hex5, hex6, hex7⟩ hpb_le hsb_le hphys_cap')

private theorem step_slotted_slow_blk38 {vg : VaGranularity} {ctx : SepProp} [SepPersistent ctx]
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {γ : GName} {pl : LinkPlacement}
    {st st' : Pure.MallocngState} {retiredIds : List Nat}
    {sc req gPos physBudget slotsBudget physBudget' slotsBudget' : Nat} {fastSmall : Bool}
    (hpl : MallocngPlacement pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hreq_hi : req < Pure.MMAP_THRESHOLD)
    (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc)
    (hgPos : gPos < st'.groups.length) (hok : Pure.AllocSlotPostOk sc req st' gPos)
    (hhead_m : activeHeadMetaAddr st' sc = (st'.groups[gPos]'hgPos).metaAddr)
    (htbl_eq : st'.allocTable = st.allocTable)
    (hextra : AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget')
    (hpb_le : physBudget' ≤ physBudget) (hsb_le : slotsBudget' ≤ slotsBudget)
    (hphys_cap' : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg) :
    let idx := Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask
    (ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
      allocSlotGroupsPostSepAt vg st' gPos) ⊢
    miWp (slottedEnvCtx vg pl fastSmall) cfg ab
      (slottedZeroIdPost vg γ pl st retiredIds req physBudget slotsBudget fastSmall)
      tailPost onExit 38
      [.int .w64 (BitVec.ofNat 64 req),
       .int .w64 (BitVec.ofNat 64 sc),
       .int .w64 (pl.symAddr "__malloc_lock" &&& 0xfffffffffffff000#64),
       .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64),
       .int .w64 (BitVec.ofNat 64 idx)] := by
  intro idx
  have hctx_sym : (slottedEnvCtx vg pl fastSmall).symAddr miSymMallocContext = pl.atomAddr malloc_contextAtom.id := rfl
  have hctx_add : (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64) +
      (pl.atomAddr malloc_contextAtom.id &&& 0xfff#64) = pl.atomAddr malloc_contextAtom.id :=
    bv64_add_page_lo12 _
  have hact_addr := slotted_ctx_active_addr (ctxAddr := pl.atomAddr malloc_contextAtom.id) hsc48
  have hidx_lt32 : idx < 32 := Pure.ctz32Pure_lt_32 _
  have hsh_idx := slotted_idx_shl32_ashr32 hidx_lt32
  wp_erased_enter_l2
  mi_v4_pures
  let ctxA := pl.atomAddr malloc_contextAtom.id
  let F_as : SepProp := ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds
  let r38mc : SepProp :=
    ptsToU64 (ctxA + BitVec.ofNat 64 (0x50 + 8 * sc)) .full (activeHeadMetaAddr st' sc) ∗
    mallocCtxHeadSep ctxA st' ∗ mallocCtxMidSep ctxA st' ∗
    mallocCtxActiveRestSep ctxA st' sc ∗ mallocCtxUsageSep ctxA st' ∗
    mallocCtxUnmapSep ctxA st' ∗ mallocCtxBouncesSep ctxA st' ∗
    ptsTo (ctxA + 0x390#64) .full [st'.seq] ∗
    mallocCtxTailSepAt vg ctxA st' physBudget' slotsBudget' ∗
    allocSlotGroupsPostSepAt vg st' gPos ∗ F_as
  refine Entails.trans (Q := ptsToU32 (ctxA + 0x0c#64) .full (BitVec.ofNat 32 st'.mmapCounter) ∗ r38mc)
    (by
      rw [allocMetaStateSep_eq_slotFields (vg := vg) pl st' physBudget' slotsBudget',
        mallocCtxActiveSep_extract ctxA st' hsc48]
      unfold r38mc F_as; sep_perm) ?_
  refine wpOps_load_u32_erased (P := r38mc) (addr := ctxA + 0x0c#64)
    (by simp only [mi_envGet_zero, hctx_sym, hctx_add]; rfl) ?_
  mi_v4_pures
  let r38act : SepProp :=
    ptsToU32 (ctxA + 0x0c#64) .full (BitVec.ofNat 32 st'.mmapCounter) ∗
    mallocCtxHeadSep ctxA st' ∗ mallocCtxMidSep ctxA st' ∗
    mallocCtxActiveRestSep ctxA st' sc ∗ mallocCtxUsageSep ctxA st' ∗
    mallocCtxUnmapSep ctxA st' ∗ mallocCtxBouncesSep ctxA st' ∗
    ptsTo (ctxA + 0x390#64) .full [st'.seq] ∗
    mallocCtxTailSepAt vg ctxA st' physBudget' slotsBudget' ∗
    allocSlotGroupsPostSepAt vg st' gPos ∗ F_as
  refine Entails.trans (Q := ptsToU64 (ctxA + BitVec.ofNat 64 (0x50 + 8 * sc)) .full (activeHeadMetaAddr st' sc) ∗ r38act)
    (by unfold r38mc r38act; sep_perm) ?_
  refine wpOps_load_u64_erased (P := r38act) (addr := ctxA + BitVec.ofNat 64 (0x50 + 8 * sc))
    (by simp only [mi_envGet_zero, hctx_sym, hctx_add]; exact hact_addr) ?_
  apply ErasedSteps.wpOps_nil_erased
  refine mi_wpTerm_br_eq (by
    simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hsh_idx, hhead_m]; rfl) ?_
  refine Entails.trans ?_
    (step_slotted_join_blk20 (vg := vg) (ctx := ctx) (γ := γ) (pl := pl)
      (st := st) (stMid := st') (retiredIds := retiredIds) (fastSmall := fastSmall)
      (sc := sc) (req := req) (gPos := gPos)
      (physBudget := physBudget) (slotsBudget := slotsBudget)
      (physBudget' := physBudget') (slotsBudget' := slotsBudget')
      hpl hsc_ro hsc48 hsc_choice hbump hreq_hi hgPos hok hextra htbl_eq hpb_le hsb_le hphys_cap')
  rw [allocMetaStateSep_eq_slotFields (vg := vg) pl st' physBudget' slotsBudget',
    mallocCtxActiveSep_extract ctxA st' hsc48]
  unfold r38act F_as; sep_perm

/-- V4 slow slotted path (`BLK 37 -> 38 -> 20`): calls `alloc_slot(sc, req)`, reloads
    `ctx.mmap_counter` and `ctx.active[sc]`, and joins `step_slotted_join_blk20`. -/
theorem step_slotted_slow_blk37 {vg : VaGranularity} {ctx : SepProp} [SepPersistent ctx]
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {sc req physBudget slotsBudget : Nat} {fastSmall : Bool}
    (hpl : MallocngPlacement pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hinv : Pure.MallocngStateInv st)
    (hreq_lo : 1 ≤ req) (hreq_hi : req < Pure.MMAP_THRESHOLD)
    (hmode_pre :
      if fastSmall then
        ∀ sc', SlottedSizeClassChoice req sc' → AllocSlotFastSmallPre sc' req st physBudget slotsBudget
      else
        Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
          metaShiftGuardAt vg st 25)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc) :
    (ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
    miWp (slottedEnvCtx vg pl fastSmall) cfg ab
      (slottedZeroIdPost vg γ pl st retiredIds req physBudget slotsBudget fastSmall)
      tailPost onExit 37
      [.int .w64 (BitVec.ofNat 64 req),
       .int .w64 (BitVec.ofNat 64 sc),
       .int .w64 (pl.symAddr "__malloc_lock" &&& 0xfffffffffffff000#64),
       .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)] := by
  have hfit_sc := slotted_fit_of_choice hreq_hi hsc48 hsc_choice
  have has_mode := slotted_allocSlot_mode_pre (vg := vg) hreq_lo hreq_hi hsc48 hsc_choice hmode_pre
  have htr_sc := slotted_call_sc_trunc32 hsc48
  have hor_req := slotted_zero_or64 (BitVec.ofNat 64 req)
  wp_erased_enter_l2
  mi_v4_pures
  let F_as : SepProp := ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds
  have hcall_as : (slottedEnvCtx vg pl fastSmall).calls miSymAllocSlot miCcAllocSlot
      (allocSlotV4Spec vg pl sc req st physBudget slotsBudget fastSmall) :=
    Or.inr ⟨rfl, rfl, sc, req, st, physBudget, slotsBudget, rfl⟩
  refine Entails.trans ?_
    (wpOps_cons_call_1_erased
      (spec := allocSlotV4Spec vg pl sc req st physBudget slotsBudget fastSmall)
      (P := F_as)
      (QPost := fun rv =>
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall).post {} { x0 := rv })
      hcall_as
      (fun _ => by
        dsimp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]
        exact allocSlotV4Spec_post_ok)
      (fun rets hne => by
        dsimp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]
        exact allocSlotV4Spec_post_other rets hne)
      fun rv => ?_)
  · dsimp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]
    exact Entails.trans (by unfold F_as; sep_perm)
      (allocSlotV4Spec_pre_intro hsc48 hreq_hi hfit_sc htr_sc hor_req hinv has_mode hphys_cap)
  refine allocSlotV4Spec_post_elim fun st' gPos hgPos physBudget' slotsBudget'
      hok hhead_m htbl_eq hrv_eq hextra hpb_le hsb_le hphys_cap' => ?_
  have hidx_lt32 : Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask < 32 := Pure.ctz32Pure_lt_32 _
  have hsb_false := slotted_idx_and_signbit_false hidx_lt32
  have hze_idx := slotted_idx_zext32_trunc32 hidx_lt32
  mi_v4_pures
  apply ErasedSteps.wpOps_nil_erased
  refine wpTerm_condBr_eq (c := false)
    (by simp only [mi_envGet_zero, Val.asBool, hrv_eq, hsb_false])
    rfl
    (by
      simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hrv_eq, hze_idx]
      rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans (by unfold F_as; sep_perm)
    (step_slotted_slow_blk38 hpl hsc_ro hreq_hi hsc48 hsc_choice hbump
      hgPos hok hhead_m htbl_eq hextra hpb_le hsb_le hphys_cap')

/-- V4 slotted fast-pop / slow dispatch (`BLK 17 -> 18 -> 19 -> 20` or `BLK 37`):
    if `active[sc]` is null or has `avail_mask == 0`, jumps to `step_slotted_slow_blk37`;
    otherwise pops the lowest set bit of `avail_mask`, computes `idx` via De Bruijn lookup,
    and joins `step_slotted_join_blk20`. -/
theorem step_slotted_at_blk17 {vg : VaGranularity} {ctx : SepProp} [SepPersistent ctx]
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {sc req physBudget slotsBudget : Nat} {fastSmall : Bool}
    (hpl : MallocngPlacement pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hinv : Pure.MallocngStateInv st)
    (hreq_lo : 1 ≤ req) (hreq_hi : req < Pure.MMAP_THRESHOLD)
    (hmode_pre :
      if fastSmall then
        ∀ sc', SlottedSizeClassChoice req sc' → AllocSlotFastSmallPre sc' req st physBudget slotsBudget
      else
        Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
          metaShiftGuardAt vg st 25)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc) :
    (ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
    miWp (slottedEnvCtx vg pl fastSmall) cfg ab
      (slottedZeroIdPost vg γ pl st retiredIds req physBudget slotsBudget fastSmall)
      tailPost onExit 17
      [.int .w64 (BitVec.ofNat 64 req),
       .int .w64 (BitVec.ofNat 64 sc),
       .int .w64 (pl.symAddr "__malloc_lock" &&& 0xfffffffffffff000#64),
       .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64),
       .int .w64 (activeHeadMetaAddr st sc)] := by
  have hctx_sym : (slottedEnvCtx vg pl fastSmall).symAddr miSymMallocContext = pl.atomAddr malloc_contextAtom.id := rfl
  have hdeb_sym : (slottedEnvCtx vg pl fastSmall).symAddr miSymDebruijn4681 = pl.atomAddr debruijn32_4681Atom.id := rfl
  have hctx_add : (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64) +
      (pl.atomAddr malloc_contextAtom.id &&& 0xfff#64) = pl.atomAddr malloc_contextAtom.id :=
    bv64_add_page_lo12 _
  wp_erased_enter_l2
  mi_v4_pures
  apply ErasedSteps.wpOps_nil_erased
  rcases activeHead_of_inv hinv hsc48 with hzero | ⟨gPos, hgPos, hhead, hg_sc, hmnz, _, _⟩
  · -- active[sc] == 0 -> BLK 37
    refine wpTerm_condBr_eq (c := true)
      (by simp only [mi_envGet_zero, hzero]; rfl)
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl)
      rfl ?_
    simp only [↓reduceIte]
    exact step_slotted_slow_blk37 hpl hsc_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap hsc48 hsc_choice hbump
  · -- active[sc] = g.metaAddr ≠ 0 -> BLK 18
    let g := st.groups[gPos]'hgPos
    have hmeq0 := slotted_m_eq0_false hmnz
    refine wpTerm_condBr_eq (c := false)
      (by simp only [mi_envGet_zero, hhead, hmeq0])
      rfl
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hhead]; rfl) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2
    mi_v4_pures
    let r18 : SepProp :=
      ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
      groupSepRestAt vg g ∗
      sepList (groupSepAt vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))
    refine Entails.trans (Q := ptsToU32 (g.metaAddr + 0x18#64) .full g.availMask ∗ r18)
      (by
        rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_eq_avail (vg := vg) g]
        unfold r18; sep_perm) ?_
    refine wpOps_load_u32_erased (P := r18) (addr := g.metaAddr + 0x18#64) rfl ?_
    mi_v4_pures
    apply ErasedSteps.wpOps_nil_erased
    have hlsb_iff := slotted_lsb_eq_zero_iff g.availMask
    by_cases hmask_z : g.availMask = 0#32
    · -- avail_mask == 0 -> BLK 37
      refine wpTerm_condBr_eq (c := true)
        (by simp only [mi_envGet_zero, hmask_z]; rfl)
        (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl)
        rfl ?_
      simp only [↓reduceIte]
      refine Entails.trans ?_
        (step_slotted_slow_blk37 hpl hsc_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap hsc48 hsc_choice hbump)
      rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_eq_avail (vg := vg) g]
      unfold r18; sep_perm
    · -- avail_mask ≠ 0 -> BLK 19 (fast pop + De Bruijn) -> BLK 20
      have hmz_f : (g.availMask == 0#32) = false := beq_false_of_ne hmask_z
      refine wpTerm_condBr_eq (c := false)
        (by simp only [mi_envGet_zero, hlsb_iff, hmz_f])
        rfl
        (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨hpop_eq, hdIdx_eq, hbOut_eq⟩ := slotted_fast_pop_arith g.availMask hmask_z
      let k := Pure.ctz32Pure g.availMask
      let dIdx := Pure.ctz32DebruijnIdx g.availMask
      have hd32 : dIdx < 32 := Pure.ctz32DebruijnIdx_lt_32 g.availMask
      have hdeb_u8 : ctx ⊢ ptsToU8 (pl.atomAddr debruijn32_4681Atom.id + BitVec.ofNat 64 dIdx)
          .discarded (Pure.debruijn32Bytes.getD dIdx 0#8) :=
        Entails.trans hdeb_ro (roData_debruijn4681_u8 hd32)
      wp_erased_enter_l2
      mi_v4_pures
      -- Op 19: store `popLowestBit32 g.availMask` to `g.metaAddr + 0x18#64`
      refine wpOps_store_u32_erased (P := r18) (addr := g.metaAddr + 0x18#64) rfl rfl ?_
      mi_v4_pures
      -- Op 22: load `ctx.mmap_counter` from `ctxA + 0x0c#64`
      let ctxA := pl.atomAddr malloc_contextAtom.id
      let r19mc : SepProp :=
        ptsToU32 (g.metaAddr + 0x18#64) .full (Pure.popLowestBit32 g.availMask) ∗
        ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
        mallocCtxHeadSep ctxA st ∗ mallocCtxMidSep ctxA st ∗
        mallocCtxActiveSep ctxA st ∗ mallocCtxUsageSep ctxA st ∗
        mallocCtxUnmapSep ctxA st ∗ mallocCtxBouncesSep ctxA st ∗
        ptsTo (ctxA + 0x390#64) .full [st.seq] ∗
        mallocCtxTailSepAt vg ctxA st physBudget slotsBudget ∗
        groupSepRestAt vg g ∗
        sepList (groupSepAt vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))
      refine Entails.trans (Q := ptsToU32 (ctxA + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗ r19mc)
        (by
          unfold r18 r19mc
          rw [hpop_eq, allocMetaStateSep_eq_slotFields (vg := vg) pl st physBudget slotsBudget]
          sep_perm) ?_
      refine wpOps_load_u32_erased (P := r19mc) (addr := ctxA + 0x0c#64)
        (by simp only [mi_envGet_zero, hctx_sym, hctx_add]; rfl) ?_
      mi_v4_pures
      -- Op 28: load De Bruijn byte from `debruijn32_4681Atom + dIdx`
      let r19deb : SepProp :=
        ptsToU32 (ctxA + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗ r19mc
      refine Entails.trans (Q := ptsToU8 (pl.atomAddr debruijn32_4681Atom.id + BitVec.ofNat 64 dIdx)
          .discarded (Pure.debruijn32Bytes.getD dIdx 0#8) ∗ r19deb)
        (by
          refine Entails.trans (Q := ctx ∗ r19deb) (by unfold r19deb r19mc; sep_frame) ?_
          exact sepConj_mono_left r19deb hdeb_u8) ?_
      refine wpOps_load_u8_erased (P := r19deb)
        (addr := pl.atomAddr debruijn32_4681Atom.id + BitVec.ofNat 64 dIdx)
        (by simp only [mi_envGet_zero, hdeb_sym]; exact congrArg (pl.atomAddr debruijn32_4681Atom.id + ·) hdIdx_eq) ?_
      mi_v4_pures
      apply ErasedSteps.wpOps_nil_erased
      refine mi_wpTerm_br_eq (by
        simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, dIdx, hbOut_eq]; rfl) ?_
      have hok_st : Pure.AllocSlotPostOk sc req st gPos :=
        slotted_fast_ok_of_inv hinv hreq_hi hsc48 hsc_choice hgPos hg_sc hmask_z
      have hextra_refl : AllocSlotExtraPost fastSmall sc req st st gPos physBudget slotsBudget physBudget slotsBudget :=
        AllocSlotExtraPost_refl fastSmall sc req st gPos physBudget slotsBudget
      refine Entails.trans ?_
        (step_slotted_join_blk20 (vg := vg) (ctx := ctx) (γ := γ) (pl := pl)
          (st := st) (stMid := st) (retiredIds := retiredIds) (fastSmall := fastSmall)
          (sc := sc) (req := req) (gPos := gPos)
          (physBudget := physBudget) (slotsBudget := slotsBudget)
          (physBudget' := physBudget) (slotsBudget' := slotsBudget)
          hpl hsc_ro hsc48 hsc_choice hbump hreq_hi hgPos hok_st hextra_refl
          rfl (Nat.le_refl _) (Nat.le_refl _) hphys_cap)
      have hnt_g : isTrimmedSingleMmapGroup g = false :=
        isTrimmedSingleMmapGroup_false_of_inv hinv hgPos hmask_z
      have hg_pop_eq : groupSepPoppedForSlotAt vg g =
          (ptsToU32 (g.metaAddr + 24#64) .full (Pure.popLowestBit32 g.availMask) ∗ groupSepRestAt vg g) := by
        unfold groupSepPoppedForSlotAt groupSepPoppedAt
        simp only [hnt_g, Bool.false_eq_true, ↓reduceIte]
        rw [groupSepAt_eq_avail (vg := vg), groupSepRestAt_with_availMask (vg := vg)]
      rw [allocSlotGroupsPostSepAt_eq_extract_popped vg st hgPos, hg_pop_eq,
        allocMetaStateSep_eq_slotFields (vg := vg) pl st physBudget slotsBudget]
      unfold r19deb r19mc
      sep_frame

end VerifiedLibraries.Mallocng

end

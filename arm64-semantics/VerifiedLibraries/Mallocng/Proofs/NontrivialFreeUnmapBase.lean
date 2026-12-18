/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeQueue
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeErasePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedErasePure
public meta import Lean.Elab.Tactic
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-! # Consolidation Invariants, `free_meta` Push & Mmap Collapse (`NontrivialFreeUnmapBase`) -/

public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust ProofLib.V4 ProofLib.Arm64.V4

theorem unlinkAndEraseNestedGroupState_eq_eraseNestedGroupState :
    Pure.unlinkAndEraseNestedGroupState = Pure.eraseNestedGroupState := rfl

theorem pushFreeMetaState_sc0_act {st : Pure.MallocngState} {m : BitVec 64} (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.pushFreeMetaState st m).groups, g.sc = 0 → g.activeIdx = g.lastIdx := h
theorem pushFreeMetaState_last0_sc {st : Pure.MallocngState} {m : BitVec 64} (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.pushFreeMetaState st m).groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := h
theorem pushFreeMetaState_sc48_stride {st : Pure.MallocngState} {m : BitVec 64} (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.pushFreeMetaState st m).groups, g.sc < 48 → g.stride < 2 ^ 31 := h
theorem updateFreeCountersState_sc0_act {st : Pure.MallocngState} {usage' : List (BitVec 64)} {unmapSeq' bounces' : List (BitVec 8)} {seq' : BitVec 8}
    (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ ({ st with usageByClass := usage', unmapSeq := unmapSeq', bounces := bounces', seq := seq' } : Pure.MallocngState).groups, g.sc = 0 → g.activeIdx = g.lastIdx := h
theorem updateFreeCountersState_last0_sc {st : Pure.MallocngState} {usage' : List (BitVec 64)} {unmapSeq' bounces' : List (BitVec 8)} {seq' : BitVec 8}
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ ({ st with usageByClass := usage', unmapSeq := unmapSeq', bounces := bounces', seq := seq' } : Pure.MallocngState).groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := h
theorem updateFreeCountersState_sc48_stride {st : Pure.MallocngState} {usage' : List (BitVec 64)} {unmapSeq' bounces' : List (BitVec 8)} {seq' : BitVec 8}
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ ({ st with usageByClass := usage', unmapSeq := unmapSeq', bounces := bounces', seq := seq' } : Pure.MallocngState).groups, g.sc < 48 → g.stride < 2 ^ 31 := h
theorem activateHeadGroupState_sc48_stride {st : Pure.MallocngState} {gPos na : Nat}
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.activateHeadGroupState st gPos na).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.activateHeadGroupState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48; rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
    · exact h gx hin h48
    · exact h g0 (List.mem_of_getElem? hget) h48
theorem activateNewHeadState_sc0_act {st : Pure.MallocngState} {gPos : Nat} (hgPos : gPos < st.groups.length)
    (hact_le : (st.groups[gPos]'hgPos).activeIdx ≤ (st.groups[gPos]'hgPos).lastIdx) (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.activateHeadGroupState st gPos (st.groups[gPos]'hgPos).activeIdx).groups, g.sc = 0 → g.activeIdx = g.lastIdx :=
  activateHeadGroupState_sc0_act h hgPos (Nat.le_refl _) hact_le
theorem activateNewHeadState_last0_sc {st : Pure.MallocngState} {gPos : Nat} (hgPos : gPos < st.groups.length)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.activateHeadGroupState st gPos (st.groups[gPos]'hgPos).activeIdx).groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold Pure.activateHeadGroupState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48 hl0 hmp; rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
    · exact h gx hin h48 hl0 hmp
    · exact h g0 (List.mem_of_getElem? hget) h48 hl0 hmp
theorem activateNewHeadState_sc48_stride {st : Pure.MallocngState} {gPos : Nat} (hgPos : gPos < st.groups.length)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.activateHeadGroupState st gPos (st.groups[gPos]'hgPos).activeIdx).groups, g.sc < 48 → g.stride < 2 ^ 31 :=
  activateHeadGroupState_sc48_stride h
theorem vacateSlotState_sc0_act {st : Pure.MallocngState} {gPos idx : Nat} {hdr3 : BitVec 8 × BitVec 16} (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.vacateSlotState st gPos idx hdr3).groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.vacateSlotState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h0; cases List.mem_or_eq_of_mem_set hgx with | inl hin => exact h gx hin h0 | inr hq => cases hq; exact h g0 (List.mem_of_getElem? hget) h0
theorem vacateSlotState_last0_sc {st : Pure.MallocngState} {gPos idx : Nat} {hdr3 : BitVec 8 × BitVec 16}
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.vacateSlotState st gPos idx hdr3).groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold Pure.vacateSlotState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48 hl0 hmp; cases List.mem_or_eq_of_mem_set hgx with
    | inl hin => exact h gx hin h48 hl0 hmp | inr hq => cases hq; exact h g0 (List.mem_of_getElem? hget) h48 hl0 hmp
theorem vacateSlotState_sc48_stride {st : Pure.MallocngState} {gPos idx : Nat} {hdr3 : BitVec 8 × BitVec 16} (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.vacateSlotState st gPos idx hdr3).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.vacateSlotState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48; cases List.mem_or_eq_of_mem_set hgx with | inl hin => exact h gx hin h48 | inr hq => cases hq; exact h g0 (List.mem_of_getElem? hget) h48
theorem markVacatedSlotFreedState_sc0_act {st : Pure.MallocngState} {gPos idx : Nat} (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.markVacatedSlotFreedState st gPos idx).groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.markVacatedSlotFreedState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h0; cases List.mem_or_eq_of_mem_set hgx with | inl hin => exact h gx hin h0 | inr hq => cases hq; exact h g0 (List.mem_of_getElem? hget) h0
theorem markVacatedSlotFreedState_sc48_stride {st : Pure.MallocngState} {gPos idx : Nat} (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.markVacatedSlotFreedState st gPos idx).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.markVacatedSlotFreedState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48; cases List.mem_or_eq_of_mem_set hgx with | inl hin => exact h gx hin h48 | inr hq => cases hq; exact h g0 (List.mem_of_getElem? hget) h48
theorem enqueueVacatedGroupState_sc0_act {st : Pure.MallocngState} {gPos idx : Nat}
    (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.enqueueVacatedGroupState st gPos idx).groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.enqueueVacatedGroupState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h0; obtain ⟨gy, hgy_mem, rfl⟩ := List.mem_map.mp hgx
    unfold Pure.enqueueGroupMap at h0 ⊢; by_cases heq1 : gy.groupId == g0.groupId
    · simp only [heq1, ↓reduceIte] at h0 ⊢; exact h gy hgy_mem h0
    · simp only [heq1, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; revert h0
      cases (List.idxOf? gy.groupId (st.activeRings.getD g0.sc [] ++ [g0.groupId])) <;> exact h gy hgy_mem
theorem enqueueVacatedGroupState_sc48_stride {st : Pure.MallocngState} {gPos idx : Nat}
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.enqueueVacatedGroupState st gPos idx).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.enqueueVacatedGroupState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48; obtain ⟨gy, hgy_mem, rfl⟩ := List.mem_map.mp hgx
    unfold Pure.enqueueGroupMap at h48 ⊢; by_cases heq1 : gy.groupId == g0.groupId
    · simp only [heq1, ↓reduceIte] at h48 ⊢; exact h gy hgy_mem h48
    · simp only [heq1, Bool.false_eq_true, ↓reduceIte] at h48 ⊢; revert h48
      cases (List.idxOf? gy.groupId (st.activeRings.getD g0.sc [] ++ [g0.groupId])) <;> exact h gy hgy_mem

theorem dequeueGroupMap_fields (gid0 : Nat) (addrs : List (BitVec 64)) (ids : List Nat) (gx : Pure.GroupDesc) :
    (Pure.dequeueGroupMap gid0 addrs ids gx).sc = gx.sc ∧ (Pure.dequeueGroupMap gid0 addrs ids gx).activeIdx = gx.activeIdx ∧
    (Pure.dequeueGroupMap gid0 addrs ids gx).lastIdx = gx.lastIdx ∧ (Pure.dequeueGroupMap gid0 addrs ids gx).mapPages = gx.mapPages ∧
    (Pure.dequeueGroupMap gid0 addrs ids gx).stride = gx.stride := by
  unfold Pure.dequeueGroupMap Pure.GroupDesc.stride; by_cases h1 : gx.groupId == gid0
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]; cases List.idxOf? gx.groupId ids <;> simp

private theorem mem_erase_opt_dequeue {gs : List Pure.GroupDesc} {gPos gid0 : Nat} {optRIdx : Option Nat}
    {addrs : List (BitVec 64)} {ids : List Nat} {P : Pure.GroupDesc → Prop}
    (hP_eq : ∀ a b : Pure.GroupDesc, a.sc = b.sc → a.activeIdx = b.activeIdx → a.lastIdx = b.lastIdx → a.mapPages = b.mapPages → a.stride = b.stride → P b → P a)
    (hgs : ∀ g ∈ gs, P g) :
    ∀ g ∈ (match optRIdx with | none => Pure.eraseAt gs gPos | some _ => (Pure.eraseAt gs gPos).map (Pure.dequeueGroupMap gid0 addrs ids)), P g := by
  cases optRIdx with
  | none => exact fun gx hgx => hgs gx ((Pure.eraseAt_sublist gs gPos).subset hgx)
  | some _ =>
    intro gx hgx; obtain ⟨gy, hgy, rfl⟩ := List.mem_map.mp hgx; obtain ⟨h1, h2, h3, h4, h5⟩ := dequeueGroupMap_fields gid0 addrs ids gy
    exact hP_eq _ gy h1 h2 h3 h4 h5 (hgs gy ((Pure.eraseAt_sublist gs gPos).subset hgy))

theorem unlinkAndEraseMmapGroupState_sc0_act {st : Pure.MallocngState} {gPos : Nat} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hsc0_act : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx usage').groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.unlinkAndEraseMmapGroupState; cases st.groups[gPos]? with | none => exact hsc0_act | some g =>
    cases optRIdx <;> dsimp only
    · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
        (fun _ _ h1 h2 h3 _ _ hp h0 => by rw [h2, h3]; exact hp (h1 ▸ h0)) hsc0_act
    · exact mem_erase_opt_dequeue (optRIdx := some 0)
        (fun _ _ h1 h2 h3 _ _ hp h0 => by rw [h2, h3]; exact hp (h1 ▸ h0)) hsc0_act
theorem unlinkAndEraseMmapGroupState_last0_sc {st : Pure.MallocngState} {gPos : Nat} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hlast0_sc : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx usage').groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold Pure.unlinkAndEraseMmapGroupState; cases st.groups[gPos]? with | none => exact hlast0_sc | some g =>
    cases optRIdx <;> dsimp only
    · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
        (fun _ _ h1 _ h3 h4 _ hp h48 hl0 hmp => by rw [h1, h4]; exact hp (h1 ▸ h48) (h3 ▸ hl0) (h4 ▸ hmp)) hlast0_sc
    · exact mem_erase_opt_dequeue (optRIdx := some 0)
        (fun _ _ h1 _ h3 h4 _ hp h48 hl0 hmp => by rw [h1, h4]; exact hp (h1 ▸ h48) (h3 ▸ hl0) (h4 ▸ hmp)) hlast0_sc
theorem unlinkAndEraseMmapGroupState_sc48_stride {st : Pure.MallocngState} {gPos : Nat} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hsc48_stride : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx usage').groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.unlinkAndEraseMmapGroupState; cases st.groups[gPos]? with | none => exact hsc48_stride | some g =>
    cases optRIdx <;> dsimp only
    · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
        (fun _ _ h1 _ _ _ h5 hp h48 => by rw [h5]; exact hp (h1 ▸ h48)) hsc48_stride
    · exact mem_erase_opt_dequeue (optRIdx := some 0)
        (fun _ _ h1 _ _ _ h5 hp h48 => by rw [h5]; exact hp (h1 ▸ h48)) hsc48_stride
theorem unlinkAndEraseNestedGroupState_sc0_act {st : Pure.MallocngState} {gPos pPos pidx : Nat}
    {phdr3 : BitVec 8 × BitVec 16} {optRIdx : Option Nat} {usage' : List (BitVec 64)} (hsc0_act : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage').groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.unlinkAndEraseNestedGroupState; cases st.groups[gPos]? with | none => exact hsc0_act | some g =>
    cases h2 : st.groups[pPos]? with | none => exact hsc0_act | some pg =>
      have hset : ∀ gx ∈ st.groups.set pPos { pg with slots := pg.slots.set pidx (.free (some phdr3)) },
          gx.sc = 0 → gx.activeIdx = gx.lastIdx := by
        intro gx hgx h0; rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
        · exact hsc0_act gx hin h0
        · exact hsc0_act pg (List.mem_of_getElem? h2) h0
      cases optRIdx <;> dsimp only
      · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
          (fun _ _ h1 h2' h3 _ _ hp h0 => by rw [h2', h3]; exact hp (h1 ▸ h0)) hset
      · exact mem_erase_opt_dequeue (optRIdx := some 0)
          (fun _ _ h1 h2' h3 _ _ hp h0 => by rw [h2', h3]; exact hp (h1 ▸ h0)) hset
theorem unlinkAndEraseNestedGroupState_last0_sc {st : Pure.MallocngState} {gPos pPos pidx : Nat}
    {phdr3 : BitVec 8 × BitVec 16} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hlast0_sc : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage').groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold Pure.unlinkAndEraseNestedGroupState; cases st.groups[gPos]? with | none => exact hlast0_sc | some g =>
    cases h2 : st.groups[pPos]? with | none => exact hlast0_sc | some pg =>
      have hset : ∀ gx ∈ st.groups.set pPos { pg with slots := pg.slots.set pidx (.free (some phdr3)) },
          gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)) := by
        intro gx hgx h48 hl0 hmp; rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
        · exact hlast0_sc gx hin h48 hl0 hmp
        · exact hlast0_sc pg (List.mem_of_getElem? h2) h48 hl0 hmp
      cases optRIdx <;> dsimp only
      · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
          (fun _ _ h1 _ h3 h4 _ hp h48 hl0 hmp => by rw [h1, h4]; exact hp (h1 ▸ h48) (h3 ▸ hl0) (h4 ▸ hmp)) hset
      · exact mem_erase_opt_dequeue (optRIdx := some 0)
          (fun _ _ h1 _ h3 h4 _ hp h48 hl0 hmp => by rw [h1, h4]; exact hp (h1 ▸ h48) (h3 ▸ hl0) (h4 ▸ hmp)) hset
theorem unlinkAndEraseNestedGroupState_sc48_stride {st : Pure.MallocngState} {gPos pPos pidx : Nat}
    {phdr3 : BitVec 8 × BitVec 16} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hsc48_stride : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage').groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.unlinkAndEraseNestedGroupState; cases st.groups[gPos]? with | none => exact hsc48_stride | some g =>
    cases h2 : st.groups[pPos]? with | none => exact hsc48_stride | some pg =>
      have hset : ∀ gx ∈ st.groups.set pPos { pg with slots := pg.slots.set pidx (.free (some phdr3)) },
          gx.sc < 48 → gx.stride < 2 ^ 31 := by
        intro gx hgx h48; rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
        · exact hsc48_stride gx hin h48
        · exact hsc48_stride pg (List.mem_of_getElem? h2) h48
      cases optRIdx <;> dsimp only
      · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
          (fun _ _ h1 _ _ _ h5 hp h48 => by rw [h5]; exact hp (h1 ▸ h48)) hset
      · exact mem_erase_opt_dequeue (optRIdx := some 0)
          (fun _ _ h1 _ _ _ h5 hp h48 => by rw [h5]; exact hp (h1 ▸ h48)) hset

/-! ## 2. `free_meta` Tail Push (`+0x224 .. +0x254`, `+0x418 .. +0x420` -> `+0x490`) -/

theorem bupd_left_u {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) := Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)
theorem bupd_both_u {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)
theorem ptsTo_pair64_u (addr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) (R : SepProp) :
    (ptsToU64 addr dq v0 ∗ ptsToU64 (addr + 8#64) dq v1 ∗ R) = (ptsTo addr dq (leBytes64 v0 ++ leBytes64 v1) ∗ R) := by rw [← sepConj_assoc, ← ptsTo_pair64]
theorem bv64_hi52_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a :=
  pageOf_add_lo12Mask a

theorem wpOps_load_byte {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 8} {P : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsTo addr dq [v] ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 v :: env) k) :
    (ptsTo addr dq [v] ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k :=
  ShallowHelpers.wpOps_load_u8_erased hAddr hCont

theorem wpOps_store_byte {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {oldV newV : BitVec 8} {P : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w8 newV)
    (hCont : (ptsTo addr .full [newV] ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full [oldV] ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k :=
  ShallowHelpers.wpOps_store_u8_erased hAddr hVal hCont

theorem wpOps_bupd_store_w8 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {oldV newV : BitVec 8} {P Q : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w8 newV)
    (hUpd : P ⊢ |==> (ptsTo addr .full [oldV] ∗ Q))
    (hCont : (ptsTo addr .full [newV] ∗ Q) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k :=
  ProofLib.Arm64.V4.Bridges.wpOps_bupd_left_erased hUpd
    (ShallowHelpers.wpOps_store_u8_erased hAddr hVal hCont)
    (ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased ..).elim_bupd

theorem wpOps_bupd_store_w64 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {oldV newV : BitVec 64} {P Q : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w64 newV)
    (hUpd : P ⊢ |==> (ptsToU64 addr .full oldV ∗ Q))
    (hCont : (ptsToU64 addr .full newV ∗ Q) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k :=
  ProofLib.Arm64.V4.Bridges.wpOps_bupd_left_erased hUpd
    (ShallowHelpers.wpOps_store_u64_erased hAddr hVal hCont)
    (ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased ..).elim_bupd

open Lean Elab Tactic Meta in
private meta partial def flattenSepConj (e : Expr) : List Expr :=
  match e.consumeMData.app2? ``AtomSep.sepConj with
  | some (a, b) => flattenSepConj a ++ flattenSepConj b
  | none => [e.consumeMData]

open Lean Elab Tactic Meta in
private meta def mkSepConjList : List Expr → Expr
  | [] => mkConst ``AtomSep.emp
  | [a] => a
  | a :: rest => mkApp2 (mkConst ``AtomSep.sepConj) a (mkSepConjList rest)

/-- Pull the first `∗`-conjunct on the LHS of `P ⊢ G` matching `pat` to the front: `target ∗ rest ⊢ G`. -/
elab "nf_pull " pat:term : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.Meta.whnfR (← Lean.instantiateMVars (← g.getType))
  let some (lhs, rhs) := ty.consumeMData.app2? ``AtomSep.Entails
    | throwError "nf_pull: goal is not an Entails"
  let atoms := flattenSepConj lhs
  let patExpr ← Lean.Elab.Tactic.elabTerm pat (some (Lean.mkConst ``AtomSep.SepProp))
  let mut foundIdx : Option Nat := none
  for h : i in [0:atoms.length] do
    if foundIdx.isNone then
      if atoms[i].getAppFn == patExpr.getAppFn then
        let s ← Lean.Meta.saveState
        let ok ← Lean.Meta.withReducible <| Lean.Meta.isDefEq atoms[i] patExpr
        s.restore
        if ok then
          foundIdx := some i
  let some idx := foundIdx
    | throwError "nf_pull: no LHS conjunct matches {patExpr} in\n{lhs}"
  let target := atoms[idx]!
  let rest := atoms.eraseIdx idx
  let mid := Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) target (mkSepConjList rest)
  let permTy := Lean.mkApp2 (Lean.mkConst ``AtomSep.Entails) lhs mid
  let permMVar ← Lean.Meta.mkFreshExprMVar permTy
  let contTy := Lean.mkApp2 (Lean.mkConst ``AtomSep.Entails) mid rhs
  let contMVar ← Lean.Meta.mkFreshExprMVar contTy
  g.assign (Lean.mkApp5 (Lean.mkConst ``AtomSep.Entails.trans) lhs mid rhs permMVar contMVar)
  Lean.Elab.Tactic.setGoals [permMVar.mvarId!]
  Lean.Elab.Tactic.evalTactic (← `(tactic| sep_perm))
  Lean.Elab.Tactic.setGoals [contMVar.mvarId!]

theorem sepList_pos_split {α : Type} (f : α → SepProp) (xs : List α) {i : Nat} (hi : i < xs.length) (v : α) :
    sepList f xs = (f (xs[i]'hi) ∗ sepList f (Pure.eraseAt xs i)) ∧
    (f v ∗ sepList f (Pure.eraseAt xs i)) = sepList f (xs.set i v) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero => simp [Pure.eraseAt]
    | succ j =>
      obtain ⟨h1, h2⟩ := ih (Nat.lt_of_succ_lt_succ hi)
      simp only [List.getElem_cons_succ, Pure.eraseAt_succ, List.set_cons_succ, sepList_cons]
      exact ⟨by rw [h1]; ac_rfl, by rw [← h2]; ac_rfl⟩

private def freeMetaPushFrameSep (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState) (physBudget slotsBudget : Nat) : SepProp :=
  let c := pl.atomAddr malloc_contextAtomId
  ptsToU64 c .full st.secret ∗ ptsToU32 (c + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗ ptsToU32 (c + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  ptsTo (c + 0x18#64) .full (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  ptsTo (c + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
  ptsToU64 (c + 0x38#64) .full st.metaAreaHead ∗ ptsToU64 (c + 0x40#64) .full st.metaAreaTail ∗ ptsToU64 (c + 0x48#64) .full st.availMetaAreaBrk ∗
  mallocCtxArraysSep c st ∗ ptsToU64 (c + 0x398#64) .full st.ctxBrk ∗ brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗ sepList (metaAreaSep st.secret) st.metaAreas ∗ physMem physBudget ∗ vaSlotsAt vg slotsBudget
private theorem allocMetaStateSep_eq_pushFrame {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) (physBudget slotsBudget : Nat) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget = (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗ freeMetaPushFrameSep vg pl st physBudget slotsBudget) := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  unfold allocMetaStateSepAt freeMetaPushFrameSep; rw [mallocCtxSep_eq_arrays, hmca]; dsimp only; sep_perm
private theorem freeMetaPushFrameSep_push {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) (m : BitVec 64) (physBudget slotsBudget : Nat) :
    freeMetaPushFrameSep vg pl (Pure.pushFreeMetaState st m) physBudget slotsBudget = freeMetaPushFrameSep vg pl st physBudget slotsBudget := by
  unfold freeMetaPushFrameSep Pure.pushFreeMetaState; dsimp only
  rw [mallocCtxArraysSep_congr _ (st := st) (st' := { st with freeMetaRing := st.freeMetaRing ++ [m] }) rfl rfl rfl rfl rfl rfl]
attribute [irreducible] freeMetaPushFrameSep
private theorem groupMetaOnlySep_as_pairs (g : Pure.GroupDesc) (hm_lim : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT) :
    groupMetaOnlySep g = (ptsTo g.metaAddr .full (leBytes64 g.prevMeta ++ leBytes64 g.nextMeta) ∗
      ptsTo (g.metaAddr + 16#64) .full (leBytes64 g.groupAddr ++ (leBytes32 g.availMask ++ leBytes32 g.freedMask)) ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm16 : (g.metaAddr + 16#64).toNat = g.metaAddr.toNat + 16 := by rw [BitVec.toNat_add]; change (g.metaAddr.toNat + 16) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hm24 : (g.metaAddr + 24#64).toNat = g.metaAddr.toNat + 24 := by rw [BitVec.toNat_add]; change (g.metaAddr.toNat + 24) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hp32 : ptsTo (g.metaAddr + 24#64) .full (leBytes32 g.availMask ++ leBytes32 g.freedMask) =
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask) := by
    unfold ptsToU32
    rw [ptsTo_append (by simp), show (g.metaAddr + 24#64) + BitVec.ofNat 64 (leBytes32 g.availMask).length = g.metaAddr + 28#64 by simp [BitVec.add_assoc]]
  have hp16 : ptsTo (g.metaAddr + 16#64) .full (leBytes64 g.groupAddr ++ (leBytes32 g.availMask ++ leBytes32 g.freedMask)) =
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsTo (g.metaAddr + 24#64) .full (leBytes32 g.availMask ++ leBytes32 g.freedMask)) := by
    unfold ptsToU64
    rw [ptsTo_append (by simp), show (g.metaAddr + 16#64) + BitVec.ofNat 64 (leBytes64 g.groupAddr).length = g.metaAddr + 24#64 by simp [BitVec.add_assoc]]
  unfold groupMetaOnlySep; rw [ptsTo_pair64 g.metaAddr .full g.prevMeta g.nextMeta, hp16, hp32]; ac_rfl
private theorem collapse_meta_tail24 (m : BitVec 64) (hm_lim : m.toNat + 40 ≤ USER_VA_LIMIT) :
    (ptsTo (m + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ ptsToU64 (m + 32#64) .full 0#64) ⊢ |==> ptsToUninit (m + 16#64) 24 := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm16 : (m + 16#64).toNat = m.toNat + 16 := by rw [BitVec.toNat_add]; change (m.toNat + 16) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  refine Entails.trans (bupd_both_u (ptsTo_uninit_of_full (m + 16#64) _) (ptsTo_uninit_of_full (m + 32#64) (leBytes64 0#64))) (bupd_mono ?_)
  change (ptsToUninit (m + 16#64) 16 ∗ ptsToUninit (m + 32#64) 8) ⊢ _
  rw [show m + 32#64 = (m + 16#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (by omega)]; exact Entails.rfl
private theorem exists_mid_last {α : Type} (x : α) (xs : List α) : ∃ (mid : List α) (last : α), x :: xs = mid ++ [last] := by
  induction xs generalizing x with
  | nil => exact ⟨[], x, rfl⟩
  | cons y ys ih => obtain ⟨mid, last, h⟩ := ih y; exact ⟨x :: mid, last, by rw [h]; rfl⟩
private theorem sepList_freeMeta_mid_append (h : BitVec 64) (mid : List (BitVec 64)) (last m : BitVec 64) :
    ∀ (sfx : List (BitVec 64)) (k : Nat), k + sfx.length = mid.length →
      sepList (freeMetaNodeSep ((h :: (mid ++ [last])) ++ [m])) (sfx.zipIdx (k + 1)) = sepList (freeMetaNodeSep (h :: (mid ++ [last]))) (sfx.zipIdx (k + 1)) := by
  intro sfx; induction sfx with
  | nil => intro _ _; rw [List.zipIdx_nil, sepList_nil, sepList_nil]
  | cons x xs ih =>
    intro k hlen; rw [List.zipIdx_cons, sepList_cons, sepList_cons]
    have hne : (h :: (mid ++ [last])) ≠ [] := by simp
    have hk_lt : k + 1 < (h :: (mid ++ [last])).length := by simp at hlen ⊢; omega
    have hk_ne : (k + 1) + 1 ≠ (h :: (mid ++ [last])).length := by simp at hlen ⊢; omega
    have hnode : freeMetaNodeSep ((h :: (mid ++ [last])) ++ [m]) (x, k + 1) = freeMetaNodeSep (h :: (mid ++ [last])) (x, k + 1) := by
      simp only [freeMetaNodeSep, Pure.ringPrev_append_old hne hk_lt, Pure.ringNext_append_old hne hk_lt,
          Nat.add_one_ne_zero, ↓reduceIte, ite_eq_right_iff.mpr (fun h1 => absurd h1 hk_ne)]
    rw [hnode, show k + 1 + 1 = (k + 1) + 1 from rfl, ih (k + 1) (by simp at hlen; omega)]
private theorem freeMeta_append_ge2 (h : BitVec 64) (mid : List (BitVec 64)) (last m : BitVec 64) :
    let ring := h :: (mid ++ [last]); let ring' := ring ++ [m]
    (sepList (freeMetaNodeSep ring) ring.zipIdx =
      (ptsToU64 h .full last ∗ ptsToU64 (h + 8#64) .full (Pure.ringNext ring 0) ∗ ptsToUninit (h + 16#64) 24 ∗
       sepList (freeMetaNodeSep ring) (mid.zipIdx 1) ∗ ptsToU64 last .full (Pure.ringPrev ring (mid.length + 1)) ∗ ptsToU64 (last + 8#64) .full h ∗ ptsToUninit (last + 16#64) 24)) ∧
    ((ptsToU64 h .full m ∗ ptsToU64 (h + 8#64) .full (Pure.ringNext ring 0) ∗ ptsToUninit (h + 16#64) 24 ∗
      sepList (freeMetaNodeSep ring) (mid.zipIdx 1) ∗ ptsToU64 last .full (Pure.ringPrev ring (mid.length + 1)) ∗ ptsToU64 (last + 8#64) .full m ∗ ptsToUninit (last + 16#64) 24 ∗
      ptsToU64 m .full last ∗ ptsToU64 (m + 8#64) .full h ∗ ptsToUninit (m + 16#64) 24) = sepList (freeMetaNodeSep ring') ring'.zipIdx) := by
  intro ring ring'; have hne : ring ≠ [] := by simp [ring]
  have hz1 : ring.zipIdx = (h, 0) :: (mid.zipIdx 1 ++ [(last, mid.length + 1)]) := by dsimp only [ring]; rw [List.zipIdx_cons, List.zipIdx_append]; simp [Nat.add_comm]
  have hz2 : ring'.zipIdx = (h, 0) :: (mid.zipIdx 1 ++ [(last, mid.length + 1), (m, mid.length + 2)]) := by
    rw [show ring' = h :: (mid ++ [last, m]) by simp [ring', ring], List.zipIdx_cons, List.zipIdx_append]
    simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add]
    rw [show 1 + mid.length = mid.length + 1 by omega, show mid.length + 1 + 1 = mid.length + 2 by omega]
  have Happ : ((h :: mid) ++ [last])[mid.length + 1]? = some last := by rw [List.getElem?_append_right (by simp)]; simp
  have hp0 : Pure.ringPrev ring 0 = last := by
    change Pure.ringPrev (h :: (mid ++ [last])) 0 = last; unfold Pure.ringPrev
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_append, List.length_nil, Nat.zero_add]
    rw [show (mid.length + 1 + 1 - 1) % (mid.length + 1 + 1) = mid.length + 1 from Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD]
    change Option.getD (((h :: mid) ++ [last])[mid.length + 1]?) 0#64 = last; rw [Happ]; rfl
  have hn_last : Pure.ringNext ring (mid.length + 1) = h := by
    change Pure.ringNext (h :: (mid ++ [last])) (mid.length + 1) = h; unfold Pure.ringNext
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_append, List.length_nil, Nat.zero_add]
    rw [show (mid.length + 1 + 1) % (mid.length + 1 + 1) = 0 from Nat.mod_self _]; simp
  refine ⟨by rw [hz1, sepList_cons, sepList_append, sepList_cons, sepList_nil, sepConj_emp]; unfold freeMetaNodeSep; dsimp only; rw [hp0, hn_last]; simp only [sepConj_assoc], ?_⟩
  rw [hz2, sepList_cons, sepList_append, sepList_cons, sepList_cons, sepList_nil, sepConj_emp, sepList_freeMeta_mid_append h mid last m mid 0 (by simp)]
  unfold freeMetaNodeSep; dsimp only [ring', Nat.zero_add]
  rw [Pure.ringPrev_append_old hne (by simp [ring]), Pure.ringNext_append_old hne (by simp [ring]),
      Pure.ringPrev_append_old hne (by simp [ring]), Pure.ringNext_append_old hne (by simp [ring]),
      show mid.length + 2 = ring.length by simp [ring], Pure.ringPrev_append_new, Pure.ringNext_append_new]
  have hgd_last : ring.getD (ring.length - 1) 0#64 = last := by
    rw [List.getD_eq_getElem?_getD, show ring.length - 1 = mid.length + 1 by simp [ring]]
    change Option.getD (((h :: mid) ++ [last])[mid.length + 1]?) 0#64 = last; rw [Happ]; rfl
  simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add,
      show ¬(0 + 1 = ring.length) by simp [ring],
      show ¬(mid.length + 1 = 0) by omega, show ¬(ring.isEmpty = true) by simp [ring],
      hgd_last, show ring.getD 0 0#64 = h by simp [ring]]
  dsimp only [ring]; simp only [sepConj_assoc]
theorem meta_off16_32_align {m : BitVec 64} (hm_al : m.toNat % 8 = 0) (hm_lim : m.toNat + 40 ≤ USER_VA_LIMIT) :
    ((m + 16#64).toNat % 8 = 0 ∧ (m + 16#64).toNat + 16 ≤ 2 ^ 64) ∧ ((m + 32#64).toNat % 8 = 0 ∧ (m + 32#64).toNat + 8 ≤ 2 ^ 64) := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have h16 : (m + 16#64).toNat = m.toNat + 16 := by rw [BitVec.toNat_add]; change (m.toNat + 16) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have h32 : (m + 32#64).toNat = m.toNat + 32 := by rw [BitVec.toNat_add]; change (m.toNat + 32) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨⟨by rw [h16]; omega, by rw [h16]; omega⟩, ⟨by rw [h32]; omega, by rw [h32]; omega⟩⟩

/-- V4 cut-point `blk 34` (`+0x224 .. +0x254` / `+0x418 .. +0x420` -> `blk 78`):
    zeroes `[m..m+40)` and appends `m` onto `freeMetaRing`. -/
theorem nf_v4_push_meta_blk34 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {pl : LinkPlacement} {st : Pure.MallocngState} {g : Pure.GroupDesc}
    {physBudget slotsBudget : Nat} {x0 x1 : BitVec 64}
    (henv : NfEnvOk pl envCtx)
    (hinv : Pure.MallocngStateInv st) (hinit1 : st.initDone = 1) (hm_ne : g.metaAddr ≠ 0#64)
    (hma : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hnot_free : g.metaAddr ∉ st.freeMetaRing) (hnot_grp : g.metaAddr ∉ st.groups.map Pure.GroupDesc.metaAddr)
    (h_epilogue :
      let st' := Pure.pushFreeMetaState st g.metaAddr
      Pure.MallocngStateInv st' → st'.allocTable = st.allocTable → st'.metaAreas = st.metaAreas →
      (st'.groups.map Pure.GroupDesc.physBytes).sum = (st.groups.map Pure.GroupDesc.physBytes).sum →
      (allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups ∗ F) ⊢
        post [.int .w64 x0, .int .w64 x1]) :
    (groupMetaOnlySep g ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 34
        [.int .w64 x0, .int .w64 x1, .int .w64 g.metaAddr,
         .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)] := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  have ⟨ma0, hma0_mem, k0, hk0_lt, hma0_eq⟩ := hma
  have hma0_wf := inv_metaAreas_wf hinv ma0 hma0_mem
  have hgeom := Pure.carvedSlot_geometry hma0_wf.2.1 hma0_wf.2.2.1 hma0_wf.2.2.2.1 (Nat.lt_of_lt_of_le hk0_lt hma0_wf.2.2.2.2)
  have hm_lim : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT := hma0_eq ▸ hgeom.2.2.2.2
  have hsym1 : arm64V4Arch.symAddr envCtx 1 = ctxAddr := henv.ctx_addr
  have hctx_eq : (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64) + (arm64V4Arch.symAddr envCtx 1 &&& 0xfff#64) = ctxAddr := by
    rw [hsym1]; exact bv64_hi52_add_lo12 ctxAddr
  have hm24_eq : (g.metaAddr + 16#64) + 8#64 = g.metaAddr + 24#64 := by bv_omega
  obtain ⟨hinv', htbl', hphys'⟩ := Pure.pushFreeMeta_inv hinv hinit1 hm_ne hma hnot_free hnot_grp
  let st' := Pure.pushFreeMetaState st g.metaAddr
  have hm_geom : ∀ x ∈ st.freeMetaRing, x ≠ 0#64 := fun x hx => by
    rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfwf, _⟩
    exact (hfwf x hx).1
  have htail24 : (ptsToU64 (g.metaAddr + 16#64) .full 0#64 ∗ ptsTo (g.metaAddr + 24#64) .full (leBytes64 0#64) ∗
      ptsToU64 (g.metaAddr + 32#64) .full 0#64) ⊢ |==> ptsToUninit (g.metaAddr + 16#64) 24 := by
    have hp : (ptsToU64 (g.metaAddr + 16#64) .full 0#64 ∗ ptsTo (g.metaAddr + 24#64) .full (leBytes64 0#64)) =
        ptsTo (g.metaAddr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) := by
      unfold ptsToU64; rw [ptsTo_append (by simp), show (g.metaAddr + 16#64) + BitVec.ofNat 64 (leBytes64 0#64).length = g.metaAddr + 24#64 by simp [hm24_eq]]
    rw [← sepConj_assoc, hp]; exact collapse_meta_tail24 g.metaAddr hm_lim
  have hp32_len : (leBytes32 g.availMask ++ leBytes32 g.freedMask).length = 8 := by simp
  have hp32_eq : (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask) =
      ptsTo (g.metaAddr + 24#64) .full (leBytes32 g.availMask ++ leBytes32 g.freedMask) := by
    unfold ptsToU32; rw [ptsTo_append (by simp), show (g.metaAddr + 24#64) + BitVec.ofNat 64 (leBytes32 g.availMask).length = g.metaAddr + 28#64 by simp [BitVec.add_assoc]]
  rw [allocMetaStateSep_eq_pushFrame pl st physBudget slotsBudget]
  unfold groupMetaOnlySep
  rw [show (ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) =
      (ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsTo (g.metaAddr + 24#64) .full (leBytes32 g.availMask ++ leBytes32 g.freedMask) ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) by
    rw [← hp32_eq]; sep_perm]
  wp_erased_enter
  wp_erased_pure
  nf_pull (ptsToU64 g.metaAddr _ _)
  refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr) (newV := 0#64) rfl rfl ?_
  wp_erased_pure
  nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
  refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr + 8#64) (newV := 0#64) rfl rfl ?_
  wp_erased_pure
  nf_pull (ptsToU64 (g.metaAddr + 16#64) _ _)
  refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr + 16#64) (newV := 0#64) rfl rfl ?_
  wp_erased_pure
  nf_pull (ptsTo (g.metaAddr + 24#64) _ _)
  refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_store_full_erased _ _ _ _ .w64 _ _ _ _ _ _ (g.metaAddr + 24#64) _
    (by simp [envGet, hm24_eq]) hp32_len ?_
  dsimp only [Val.encodeLE, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  wp_erased_pure
  rw [← hmca]
  nf_pull (ptsToU64 (ctxAddr + 16#64) _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + 16#64) (by simp [envGet, hctx_eq]) ?_
  wp_erased_pure
  nf_pull (ptsToU64 (g.metaAddr + 32#64) _ _)
  refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr + 32#64) (newV := 0#64) rfl rfl ?_
  wp_erased_pure
  rcases hring : st.freeMetaRing with _ | ⟨h, tail⟩
  · refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
      (wpTerm_condBr_true_eq (args' := [.int .w64 x0, .int .w64 x1, .int .w64 g.metaAddr, .int .w64 ctxAddr])
        (by simp [envGet, Val.asBool]) (by simp [envGetList, envGet, hctx_eq]) ?_)
    wp_erased_enter
    nf_pull (ptsToU64 g.metaAddr _ _)
    refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr) (newV := g.metaAddr) rfl rfl ?_
    wp_erased_pure
    nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
    refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr + 8#64) (newV := g.metaAddr) rfl rfl ?_
    wp_erased_pure
    refine wpOps_bupd_store_w64 (addr := ctxAddr + 16#64) (oldV := 0#64) (newV := g.metaAddr) rfl rfl
      (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (g.metaAddr + 16#64) .full 0#64 ∗ ptsTo (g.metaAddr + 24#64) .full (leBytes64 0#64) ∗ ptsToU64 (g.metaAddr + 32#64) .full 0#64) ∗ _)
        (Entails.trans (bupd_left_u htail24) (bupd_mono (by sep_perm)))) ?_
    wp_erased_term
    refine nf_v4_blk78 ?_
    refine Entails.trans ?_ (h_epilogue hinv' htbl' rfl hphys')
    have hst'_r : st'.freeMetaRing = [g.metaAddr] := by simp [st', Pure.pushFreeMetaState, hring]
    rw [allocMetaStateSep_eq_pushFrame pl st' physBudget slotsBudget, freeMetaPushFrameSep_push, hst'_r]
    dsimp only [List.headD, List.zipIdx, sepList, freeMetaNodeSep, ctxAddr]
    rw [show Pure.ringPrev [g.metaAddr] 0 = g.metaAddr by simp [Pure.ringPrev],
        show Pure.ringNext [g.metaAddr] 0 = g.metaAddr by simp [Pure.ringNext], ← hmca]
    sep_perm
  · have hh_ne : h ≠ 0#64 := hm_geom h (by rw [hring]; exact List.mem_cons_self)
    refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
      (wpTerm_condBr_false_eq (args' := [.int .w64 x0, .int .w64 x1, .int .w64 h, .int .w64 g.metaAddr])
        (by simp [envGet, Val.asBool, hh_ne]) rfl ?_)
    wp_erased_enter
    wp_erased_pure
    nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
    refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr + 8#64) (newV := h) rfl rfl ?_
    rcases tail with _ | ⟨m1, rest⟩
    · dsimp only [List.zipIdx, sepList, freeMetaNodeSep]
      rw [show Pure.ringPrev [h] 0 = h by simp [Pure.ringPrev], show Pure.ringNext [h] 0 = h by simp [Pure.ringNext]]
      nf_pull (ptsToU64 h _ _)
      refine ShallowHelpers.wpOps_load_u64_erased (addr := h) rfl ?_
      nf_pull (ptsToU64 g.metaAddr _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr) (newV := h) rfl rfl ?_
      wp_erased_pure
      nf_pull (ptsToU64 (h + 8#64) _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := h + 8#64) (newV := g.metaAddr) rfl rfl ?_
      wp_erased_pure
      nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
      refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 8#64) rfl ?_
      refine wpOps_bupd_store_w64 (addr := h) (oldV := h) (newV := g.metaAddr) rfl rfl
        (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (g.metaAddr + 16#64) .full 0#64 ∗ ptsTo (g.metaAddr + 24#64) .full (leBytes64 0#64) ∗ ptsToU64 (g.metaAddr + 32#64) .full 0#64) ∗ _)
          (Entails.trans (bupd_left_u htail24) (bupd_mono (by sep_perm)))) ?_
      wp_erased_term
      refine nf_v4_blk78 ?_
      refine Entails.trans ?_ (h_epilogue hinv' htbl' rfl hphys')
      have hst'_r : st'.freeMetaRing = [h, g.metaAddr] := by simp [st', Pure.pushFreeMetaState, hring]
      rw [allocMetaStateSep_eq_pushFrame pl st' physBudget slotsBudget, freeMetaPushFrameSep_push, hst'_r]
      dsimp only [List.headD, List.zipIdx, sepList, freeMetaNodeSep, ctxAddr]
      rw [show Pure.ringPrev [h, g.metaAddr] 0 = g.metaAddr by simp [Pure.ringPrev],
          show Pure.ringNext [h, g.metaAddr] 0 = g.metaAddr by simp [Pure.ringNext],
          show Pure.ringPrev [h, g.metaAddr] 1 = h by simp [Pure.ringPrev],
          show Pure.ringNext [h, g.metaAddr] 1 = h by simp [Pure.ringNext], ← hmca]
      sep_perm
    · obtain ⟨mid, last, hml⟩ := exists_mid_last m1 rest; rw [hml]
      obtain ⟨hpre_ge2, hpost_ge2⟩ := freeMeta_append_ge2 h mid last g.metaAddr
      rw [hpre_ge2]
      nf_pull (ptsToU64 h _ _)
      refine ShallowHelpers.wpOps_load_u64_erased (addr := h) rfl ?_
      nf_pull (ptsToU64 g.metaAddr _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := g.metaAddr) (newV := last) rfl rfl ?_
      wp_erased_pure
      nf_pull (ptsToU64 (last + 8#64) _ _)
      refine ShallowHelpers.wpOps_store_u64_erased (addr := last + 8#64) (newV := g.metaAddr) rfl rfl ?_
      wp_erased_pure
      nf_pull (ptsToU64 (g.metaAddr + 8#64) _ _)
      refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 8#64) rfl ?_
      refine wpOps_bupd_store_w64 (addr := h) (oldV := last) (newV := g.metaAddr) rfl rfl
        (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (g.metaAddr + 16#64) .full 0#64 ∗ ptsTo (g.metaAddr + 24#64) .full (leBytes64 0#64) ∗ ptsToU64 (g.metaAddr + 32#64) .full 0#64) ∗ _)
          (Entails.trans (bupd_left_u htail24) (bupd_mono (by sep_perm)))) ?_
      wp_erased_term
      refine nf_v4_blk78 ?_
      refine Entails.trans ?_ (h_epilogue hinv' htbl' rfl hphys')
      have hst'_r : st'.freeMetaRing = (h :: (mid ++ [last])) ++ [g.metaAddr] := by simp [st', Pure.pushFreeMetaState, hring, hml]
      rw [allocMetaStateSep_eq_pushFrame pl st' physBudget slotsBudget, freeMetaPushFrameSep_push, hst'_r, ← hpost_ge2]
      dsimp only [List.cons_append, List.headD, ctxAddr]; rw [← hmca]
      sep_perm

/-! ## 3. Mmap-Group Spatial Collapse & `unmap_seq` Counter Update (`+0x1e0 .. +0x220`, `+0x2dc .. +0x300`) -/
private def unmapSeqFrameSep (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState) (physBudget slotsBudget : Nat) : SepProp :=
  let c := pl.atomAddr malloc_contextAtom.id
  mallocCtxHeadSep c st ∗ ptsToU32 (c + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗ mallocCtxMidSep c st ∗
  mallocCtxActiveSep c st ∗ mallocCtxUsageSep c st ∗ mallocCtxBouncesSep c st ∗ mallocCtxTailSepAt vg c st physBudget slotsBudget
private theorem allocMetaStateSep_eq_unmapSeq {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) (physBudget slotsBudget : Nat) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget = (mallocCtxUnmapSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsTo (pl.atomAddr malloc_contextAtom.id + 0x390#64) .full [st.seq] ∗ unmapSeqFrameSep vg pl st physBudget slotsBudget) := by
  rw [allocMetaStateSep_eq_slotFields]; unfold unmapSeqFrameSep; dsimp only
  generalize pl.atomAddr malloc_contextAtom.id = c; ac_rfl
private theorem unmapSeqFrameSep_congr {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState)
    (us' : List (BitVec 8)) (seq' : BitVec 8) (physBudget slotsBudget : Nat) :
    unmapSeqFrameSep vg pl { st with unmapSeq := us', seq := seq' } physBudget slotsBudget = unmapSeqFrameSep vg pl st physBudget slotsBudget := by
  let st' : Pure.MallocngState := { st with unmapSeq := us', seq := seq' }; unfold unmapSeqFrameSep; dsimp only
  rw [mallocCtxHeadSep_congr _ (st := st') (st' := st) rfl rfl, mallocCtxMidSep_congr _ (st := st') (st' := st) rfl rfl rfl rfl rfl rfl rfl rfl,
      mallocCtxActiveSep_congr _ (st := st') (st' := st) rfl rfl, mallocCtxUsageSep_congr _ (st := st') (st' := st) rfl,
      mallocCtxBouncesSep_congr _ (st := st') (st' := st) rfl, mallocCtxTailSep_congr _ (st := st') (st' := st) rfl rfl rfl rfl rfl rfl rfl rfl]
attribute [irreducible] unmapSeqFrameSep
private theorem mallocCtxUnmapSep_set (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {idx : Nat} (hidx : idx < 32) (hlen : st.unmapSeq.length = 32) (v : BitVec 8) :
    (ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + idx)) .full [v] ∗ mallocCtxUnmapRestSep ctxAddr st idx) =
      mallocCtxUnmapSep ctxAddr { st with unmapSeq := st.unmapSeq.set idx v } := by
  let st' : Pure.MallocngState := { st with unmapSeq := st.unmapSeq.set idx v }
  have hi_u : idx < st.unmapSeq.length := by omega
  rw [mallocCtxUnmapSep_extract ctxAddr st' hidx, show st'.unmapSeq.getD idx 0#8 = v by simp [st', List.getD_eq_getElem?_getD, List.getElem?_set_self hi_u]]
  congr 1; unfold mallocCtxUnmapRestSep
  have hcongr : ∀ l : List Nat, idx ∉ l →
      sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full [st.unmapSeq.getD i 0#8]) l =
      sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full [st'.unmapSeq.getD i 0#8]) l := by
    intro l hnot; induction l with
    | nil => rw [sepList_nil, sepList_nil]
    | cons x xs ih =>
      have hne : idx ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
      simp only [sepList_cons, show st'.unmapSeq.getD x 0#8 = st.unmapSeq.getD x 0#8 by simp [st', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne],
        ih (fun hm => hnot (List.mem_cons_of_mem x hm))]
  refine hcongr _ fun hmem => ?_
  rcases List.mem_append.mp hmem with ht | hd <;> (obtain ⟨j, hj, heq⟩ := List.getElem_of_mem ‹_›; simp at hj heq; omega)
theorem packMetaFlags_mask_hi52 (lastIdx : Nat) (freeable : Bool) (sc mapPages : Nat) (hmp : mapPages * 4096 < 2 ^ 64) :
    Pure.packMetaFlags lastIdx freeable sc mapPages &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (mapPages * 4096) := by
  have hl : ∀ i : Fin 32, BitVec.ofNat 64 i.val &&& 0xfffffffffffff000#64 = 0#64 := by decide
  have hf : ∀ b : Bool, (if b then 0x20#64 else 0#64) &&& 0xfffffffffffff000#64 = 0#64 := by decide
  have hs : ∀ s : Fin 64, (BitVec.ofNat 64 s.val <<< 6) &&& 0xfffffffffffff000#64 = 0#64 := by decide
  have hhi : ∀ x : BitVec 64, (x <<< 12) &&& 0xfffffffffffff000#64 = x <<< 12 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases h12 : i < 12
    · simp [hi, h12]
    · simp [hi, h12, (show ∀ k : Fin 64, ¬(k.val < 12) → (0xfffffffffffff000#64).getLsbD k.val = true by decide) ⟨i, hi⟩ h12]
  unfold Pure.packMetaFlags; rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
    hl ⟨lastIdx % 32, Nat.mod_lt _ (by decide)⟩, hf freeable, hs ⟨sc % 64, Nat.mod_lt _ (by decide)⟩, hhi]; simp only [BitVec.zero_or]
  have hmp1 : mapPages < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 12 = 4096 by decide,
    Nat.mod_eq_of_lt hmp1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp]
private theorem sc_sub7_cases {sc : Nat} (hsc : sc < 48 ∨ sc = Pure.MMAP_SC) :
    (BitVec.truncate 32 (BitVec.ofNat 64 sc) - BitVec.truncate 32 7#64 ≤ BitVec.truncate 32 0x1f#64 ∧
      7 ≤ sc ∧ sc < 39 ∧ BitVec.truncate 32 (BitVec.ofNat 64 sc) - BitVec.truncate 32 7#64 = BitVec.ofNat 32 (sc - 7)) ∨
    (¬(BitVec.truncate 32 (BitVec.ofNat 64 sc) - BitVec.truncate 32 7#64 ≤ BitVec.truncate 32 0x1f#64) ∧ (sc < 7 ∨ 39 ≤ sc)) := by
  rcases hsc with h48 | rfl
  · exact (show ∀ k : Fin 48, (BitVec.truncate 32 (BitVec.ofNat 64 k.val) - BitVec.truncate 32 7#64 ≤ BitVec.truncate 32 0x1f#64 ∧ 7 ≤ k.val ∧ k.val < 39 ∧
      BitVec.truncate 32 (BitVec.ofNat 64 k.val) - BitVec.truncate 32 7#64 = BitVec.ofNat 32 (k.val - 7)) ∨
      (¬(BitVec.truncate 32 (BitVec.ofNat 64 k.val) - BitVec.truncate 32 7#64 ≤ BitVec.truncate 32 0x1f#64) ∧ (k.val < 7 ∨ 39 ≤ k.val)) by decide) ⟨sc, h48⟩
  · exact Or.inr ⟨by decide, Or.inr (by decide)⟩
private theorem nf_v4_zero_unmap_seq_blk47 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {pl : LinkPlacement} {st : Pure.MallocngState}
    {sc64 mAddr x20 : BitVec 64} (hpl : MallocngPlacement pl) :
    ∀ (rem idx : Nat), idx + rem = 32 → 1 ≤ rem → ∀ (F : SepProp),
      ((sepList (fun j => ptsTo (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + j)) .full [0#8]) (List.range' idx rem) ∗ F) ⊢
        nfBlk envCtx cfg ab onExit post 48 [.int .w64 sc64, .int .w64 mAddr, .int .w64 x20]) →
      (sepList (fun j => ptsTo (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + j)) .full [st.unmapSeq.getD j 0#8]) (List.range' idx rem) ∗ F) ⊢
        nfBlk envCtx cfg ab onExit post 47
          [.int .w64 sc64, .int .w64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + idx)),
           .int .w64 (pl.atomAddr malloc_contextAtom.id + 0x370#64), .int .w64 mAddr, .int .w64 x20] := by
  intro rem; induction rem with
  | zero => intro _ _ h0; omega
  | succ r ih =>
    intro idx hsum _ F hcont
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    have hc_bnd := hpl.ctx_bound; have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
    cases r with
    | zero =>
      have hidx31 : idx = 31 := by omega
      subst hidx31; dsimp only [List.range', sepList] at hcont ⊢
      wp_erased_enter
      wp_erased_pure
      nf_pull (ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + 31)) _ _)
      refine ShallowHelpers.wpOps_store_u8_erased (addr := ctxAddr + BitVec.ofNat 64 (0x350 + 31)) (newV := 0#8) rfl rfl ?_
      wp_erased_pure
      have hdone : ((ctxAddr + 0x370#64) - ((ctxAddr + BitVec.ofNat 64 (0x350 + 31)) + 1#64)) = 0#64 := by bv_omega
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
        (wpTerm_condBr_false_eq (args' := [.int .w64 sc64, .int .w64 mAddr, .int .w64 x20])
          (by simp [envGet, Val.asBool]) rfl ?_)
      exact Entails.trans (by sep_perm) hcont
    | succ r' =>
      rw [List.range'_succ, sepList_cons] at hcont ⊢
      wp_erased_enter
      wp_erased_pure
      nf_pull (ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + idx)) _ _)
      refine ShallowHelpers.wpOps_store_u8_erased (addr := ctxAddr + BitVec.ofNat 64 (0x350 + idx)) (newV := 0#8) rfl rfl ?_
      wp_erased_pure
      have hstep : (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + idx)) + 1#64 = pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + (idx + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 0x350 + idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x350 + (idx + 1) < 2 ^ 64)]; omega
      have hne_sub : (pl.atomAddr malloc_contextAtom.id + 0x370#64) - (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + (idx + 1))) ≠ 0#64 := by
        have hlt32 : idx + 1 < 32 := by omega
        bv_omega
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
        (wpTerm_condBr_true_eq
          (args' := [.int .w64 sc64, .int .w64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + (idx + 1))),
            .int .w64 (pl.atomAddr malloc_contextAtom.id + 0x370#64), .int .w64 mAddr, .int .w64 x20])
          (by simp [envGet, Val.asBool, hstep, hne_sub])
          (by simp [envGetList, envGet, hstep]) ?_)
      refine Entails.trans (by sep_perm) (ih (idx + 1) (by omega) (by omega)
        (ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + idx)) .full [0#8] ∗ F) ?_)
      exact Entails.trans (by sep_perm) hcont

/-- V4 cut-point `blk 29` (`+0x1e0 .. +0x220` + `+0x2dc .. +0x300` -> `blk 34` -> `blk 78`):
    updates `ctx.seq` and `ctx.unmap_seq`, collapses the `mmap` group, and chains to `nf_v4_push_meta_blk34`. -/
theorem nf_v4_mmap_collapse_blk29 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {pl : LinkPlacement} {st1 : Pure.MallocngState} {g : Pure.GroupDesc}
    {physBudget slotsBudget : Nat}
    (hpl : MallocngPlacement pl) (henv : NfEnvOk pl envCtx)
    (hinv1 : Pure.MallocngStateInv st1) (hinit1 : st1.initDone = 1)
    (hm_ne : g.metaAddr ≠ 0#64) (hma : ∃ ma ∈ st1.metaAreas, ∃ k < ma.carvedSlots, g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hnot_free : g.metaAddr ∉ st1.freeMetaRing) (hnot_grp : g.metaAddr ∉ st1.groups.map Pure.GroupDesc.metaAddr)
    (hmap : 0 < g.mapPages) (hfit : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096) (h4 : 4 ≤ g.stride)
    (hg_ne : g.groupAddr ≠ 0#64) (hg_al : g.groupAddr.toNat % 4096 = 0) (hg_lim : g.groupAddr.toNat + g.mapPages * 4096 ≤ USER_VA_LIMIT)
    (hsl_len : g.slots.length = g.lastIdx + 1) (hfree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3)
    (hsc_cases : g.sc < 48 ∨ g.sc = Pure.MMAP_SC)
    (h_epilogue : ∀ (st' : Pure.MallocngState),
      Pure.MallocngStateInv st' → st'.allocTable = st1.allocTable → st'.metaAreas = st1.metaAreas →
      st'.groups = st1.groups → st'.freeMetaRing = st1.freeMetaRing ++ [g.metaAddr] →
      st'.nextGroupId = st1.nextGroupId → st'.availMetaCount = st1.availMetaCount →
      (∀ k, Pure.PoolStructInvWithInFlight st1 (k + 1) → Pure.PoolStructInvWithInFlight st' k) →
      (st'.groups.map Pure.GroupDesc.physBytes).sum = (st1.groups.map Pure.GroupDesc.physBytes).sum →
      (nontrivialFreeUnmapPayloadAt vg g.mapPages g.groupAddr (BitVec.ofNat 64 (g.mapPages * 4096)) ∗
        allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups ∗ F) ⊢
        post [.int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 (g.mapPages * 4096))]) :
    (groupSepAt vg g ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗ sepList (groupSepAt vg) st1.groups ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 29 [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr] := by
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hsym1 : arm64V4Arch.symAddr envCtx 1 = ctxAddr := henv.ctx_addr
  have hctx_eq : ctxPage + (arm64V4Arch.symAddr envCtx 1 &&& 0xfff#64) = ctxAddr := by
    dsimp only [ctxPage]; rw [hsym1]; exact bv64_hi52_add_lo12 ctxAddr
  have hctx_eq' : (arm64V4Arch.symAddr envCtx 1 &&& 0xfffffffffffff000#64) + (arm64V4Arch.symAddr envCtx 1 &&& 0xfff#64) = ctxAddr := by
    rw [bv64_hi52_add_lo12, hsym1]
  have hcol := collapseAllFreeMmapGroup_sep (vg := vg) g hmap hfit h4 (by omega) hsl_len hfree
  have h_from_31 : ∀ (us2 : List (BitVec 8)) (seq2 : BitVec 8), us2.length = 32 →
      (groupMetaOnlySep g ∗ ptsToUninit g.groupAddr (g.mapPages * 4096) ∗ anonRange g.groupAddr (g.mapPages * 4096) ∗
        vmaTokenAt vg g.groupAddr (g.mapPages * 4096) ∗
        mallocCtxUnmapSep ctxAddr { st1 with unmapSeq := us2, seq := seq2 } ∗ ptsTo (ctxAddr + 0x390#64) .full [seq2] ∗
        unmapSeqFrameSep vg pl st1 physBudget slotsBudget ∗ sepList (groupSepAt vg) st1.groups ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 31
        [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage] := by
    intro us2 seq2 hus2
    let st2 : Pure.MallocngState := { st1 with unmapSeq := us2, seq := seq2 }
    have h_from_33 : ∀ (us3 : List (BitVec 8)), us3.length = 32 →
        (groupMetaOnlySep g ∗ ptsToUninit g.groupAddr (g.mapPages * 4096) ∗ anonRange g.groupAddr (g.mapPages * 4096) ∗
          vmaTokenAt vg g.groupAddr (g.mapPages * 4096) ∗
          mallocCtxUnmapSep ctxAddr { st1 with unmapSeq := us3, seq := seq2 } ∗ ptsTo (ctxAddr + 0x390#64) .full [seq2] ∗
          unmapSeqFrameSep vg pl st1 physBudget slotsBudget ∗ sepList (groupSepAt vg) st1.groups ∗ F) ⊢
        nfBlk envCtx cfg ab onExit post 33 [.int .w64 g.metaAddr, .int .w64 ctxPage] := by
      intro us3 hus3
      let st3 : Pure.MallocngState := { st1 with unmapSeq := us3, seq := seq2 }
      obtain ⟨hinv3, htbl3, hphys3⟩ := Pure.updateFreeCounters_inv hinv1 hinv1.2.2.2.2.1 hus3 (seq' := seq2)
      wp_erased_enter
      wp_erased_pure
      unfold groupMetaOnlySep
      wp_erased_load
      wp_erased_pure
      wp_erased_load
      wp_erased_pure
      have hhi := packMetaFlags_mask_hi52 g.lastIdx g.freeable g.sc g.mapPages (by omega)
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
        (wpTerm_br_eq
          (args' := [.int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 (g.mapPages * 4096)), .int .w64 g.metaAddr, .int .w64 ctxPage])
          (by simp [envGetList, envGet, hhi]) ?_)
      have hpay : (ptsToUninit g.groupAddr (g.mapPages * 4096) ∗ anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaTokenAt vg g.groupAddr (g.mapPages * 4096)) ⊢
          nontrivialFreeUnmapPayloadAt vg g.mapPages g.groupAddr (BitVec.ofNat 64 (g.mapPages * 4096)) := by
        unfold nontrivialFreeUnmapPayloadAt; rw [beq_eq_false_iff_ne.mpr (by omega : g.mapPages ≠ 0)]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨trivial, hg_ne, hg_al, hg_lim, by omega⟩ Entails.rfl
      refine Entails.trans ?_ (nf_v4_push_meta_blk34 (vg := vg) (physBudget := physBudget) (slotsBudget := slotsBudget)
        (F := nontrivialFreeUnmapPayloadAt vg g.mapPages g.groupAddr (BitVec.ofNat 64 (g.mapPages * 4096)) ∗ F)
        (st := st3) (x0 := g.groupAddr) (x1 := BitVec.ofNat 64 (g.mapPages * 4096))
        henv hinv3 hinit1 hm_ne hma hnot_free hnot_grp fun hinv5 htbl5 hma5 hphys5 =>
          Entails.trans (by sep_perm) (h_epilogue _ hinv5 (htbl5.trans htbl3) hma5 rfl rfl rfl rfl
            (fun k hp1 => (Pure.PoolStructInvWithInFlight_returnFreeMeta g.metaAddr
              (Pure.PoolStructInvWithInFlight_of_aux_eq (st' := st3) hp1 rfl rfl rfl rfl rfl rfl).1).1)
            (hphys5.trans hphys3)))
      rw [allocMetaStateSep_eq_unmapSeq pl st3, unmapSeqFrameSep_congr pl st1 us3 seq2]
      unfold groupMetaOnlySep; dsimp only [st3, ctxAddr]
      exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hpay Entails.rfl) (by sep_perm))
    wp_erased_enter
    wp_erased_pure
    rcases sc_sub7_cases hsc_cases with ⟨hle, _, _, hsub_eq⟩ | ⟨hnule, _⟩
    · have hbr_f : ((31#32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32))) &&
          !((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32)) - 31#32) == 0#32)) = false := by
        rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32)) = BitVec.ofNat 32 (g.sc - 7) by
          rw [show BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32 = BitVec.ofNat 32 (g.sc - 7) from hsub_eq]; bv_omega]
        have hlt : g.sc - 7 < 32 := by omega
        exact (show ∀ k : Fin 32, ((31#32).ule (BitVec.ofNat 32 k.val) && !((BitVec.ofNat 32 k.val - 31#32) == 0#32)) = false by decide) ⟨g.sc - 7, hlt⟩
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
        (wpTerm_condBr_false_eq (by simpa [envGet, Val.asBool] using hbr_f) rfl ?_)
      wp_erased_enter
      wp_erased_pure
      have hidx_lt : g.sc - 7 < 32 := by omega
      have hsext : BitVec.signExtend 64 (BitVec.ofNat 32 g.sc - 7#32) = BitVec.ofNat 64 (g.sc - 7) := by
        have htr : BitVec.ofNat 32 g.sc - 7#32 = BitVec.ofNat 32 (g.sc - 7) := by bv_omega
        rw [htr]
        exact (show ∀ k : Fin 32, BitVec.signExtend 64 (BitVec.ofNat 32 k.val) = BitVec.ofNat 64 k.val by decide) ⟨g.sc - 7, hidx_lt⟩
      have hadj350 : (ctxAddr + BitVec.ofNat 64 (g.sc - 7)) + 0x350#64 = ctxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7)) := by
        rw [BitVec.add_assoc, (by decide : ∀ m : Fin 32, BitVec.ofNat 64 m.val + 0x350#64 = BitVec.ofNat 64 (0x350 + m.val)) ⟨g.sc - 7, hidx_lt⟩]
      rw [mallocCtxUnmapSep_extract ctxAddr st2 hidx_lt]
      nf_pull (ptsTo (ctxAddr + 0x390#64) _ _)
      refine wpOps_load_byte (addr := ctxAddr + 0x390#64) (by simp [envGet, hctx_eq]) ?_
      wp_erased_pure
      nf_pull (ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7))) _ _)
      refine wpOps_store_byte (addr := ctxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7))) (newV := seq2)
        (by simp [envGet, hctx_eq, hsext, hadj350, Val.as64]) (by simp [envGet]) ?_
      wp_erased_term
      refine Entails.trans ?_ (h_from_33 (us2.set (g.sc - 7) seq2) (by simp [hus2]))
      have hset := mallocCtxUnmapSep_set ctxAddr st2 hidx_lt hus2 seq2; dsimp only [st2] at hset ⊢; rw [← hset]; sep_perm
    · have hbr_t : ((31#32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32))) &&
          !((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32)) - 31#32) == 0#32)) = true := by
        have hlt_w : ¬(BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32 ≤ 31#32) := hnule
        have h1 : 31 < (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32).toNat := by
          have : ¬((BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32).toNat ≤ 31) := fun h => hlt_w (BitVec.le_def.mpr h)
          omega
        have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32)) =
            BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32 := by bv_omega
        rw [htr, Bool.and_eq_true, BitVec.ule_iff_le, BitVec.le_def]
        refine ⟨show (31#32).toNat ≤ _ by simp only [BitVec.toNat_ofNat]; omega, ?_⟩
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro h0
        have : (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 7#32).toNat = 31 := by bv_omega
        omega
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
        (wpTerm_condBr_true_eq (by simpa [envGet, Val.asBool] using hbr_t) rfl ?_)
      exact h_from_33 us2 hus2
  rw [allocMetaStateSep_eq_unmapSeq pl st1 physBudget slotsBudget]
  wp_erased_enter
  wp_erased_pure
  nf_pull (ptsTo (ctxAddr + 0x390#64) _ _)
  refine wpOps_load_byte (addr := ctxAddr + 0x390#64) (by simp [envGet, hctx_eq']) ?_
  wp_erased_pure
  by_cases hseq : st1.seq = 0xff#8
  · refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
      (wpTerm_condBr_true_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ctxAddr, .int .w64 g.metaAddr, .int .w64 ctxPage])
        (by simp [envGet, Val.asBool, hseq])
        (by simp [envGetList, envGet, hsym1, bv64_hi52_add_lo12, ctxPage]) ?_)
    wp_erased_enter
    wp_erased_pure
    have h848 : ((arm64V4Arch.symAddr envCtx 1 + 848#64) &&& 0xfffffffffffff000#64) +
        ((arm64V4Arch.symAddr envCtx 1 + 848#64) &&& 0xfff#64) = ctxAddr + BitVec.ofNat 64 (0x350 + 0) := by
      rw [bv64_hi52_add_lo12, hsym1]
    refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
      (wpTerm_br_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (ctxAddr + BitVec.ofNat 64 (0x350 + 0)),
          .int .w64 (ctxAddr + 0x370#64), .int .w64 g.metaAddr, .int .w64 ctxPage])
        (by simp [envGetList, envGet, h848]) ?_)
    unfold mallocCtxUnmapSep; rw [show List.range 32 = List.range' 0 32 by decide]
    refine Entails.trans (by sep_perm : _ ⊢ sepList _ _ ∗ _) (nf_v4_zero_unmap_seq_blk47 (st := st1) hpl 32 0 rfl (by decide) _ ?_)
    wp_erased_enter
    wp_erased_pure
    refine wpOps_bupd_store_w8 (addr := ctxAddr + 0x390#64) (oldV := st1.seq) (newV := 1#8)
      (by simp [envGet, hctx_eq]) rfl
      (Entails.trans (by sep_perm : _ ⊢ groupSepAt vg g ∗ _)
        (Entails.trans (bupd_left_u hcol) (bupd_mono (by sep_perm)))) ?_
    wp_erased_term
    refine Entails.trans ?_ (h_from_31 (List.replicate 32 0#8) 1#8 (by simp))
    unfold mallocCtxUnmapSep; dsimp only; rw [show List.range 32 = List.range' 0 32 by decide]
    have hg : ∀ i, (List.replicate 32 0#8).getD i 0#8 = 0#8 := fun i => by
      by_cases h : i < 32
      · exact (show ∀ k : Fin 32, (List.replicate 32 0#8).getD k.val 0#8 = 0#8 by decide) ⟨i, h⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    simp only [hg]; sep_perm
  · refine ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
      (wpTerm_condBr_false_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (BitVec.zeroExtend 64 st1.seq),
          .int .w64 ctxAddr, .int .w64 g.metaAddr, .int .w64 ctxPage])
        (by simp [envGet, Val.asBool]; bv_omega)
        (by simp [envGetList, envGet, hsym1, bv64_hi52_add_lo12, ctxPage]) ?_)
    wp_erased_enter
    wp_erased_pure
    refine wpOps_bupd_store_w8 (addr := ctxAddr + 0x390#64) (oldV := st1.seq) (newV := st1.seq + 1#8)
      rfl (by simp [envGet]; bv_omega)
      (Entails.trans (by sep_perm : _ ⊢ groupSepAt vg g ∗ _)
        (Entails.trans (bupd_left_u hcol) (bupd_mono (by sep_perm)))) ?_
    wp_erased_term
    exact Entails.trans (by sep_perm) (h_from_31 st1.unmapSeq (st1.seq + 1#8) hinv1.2.2.2.2.2.1)

end VerifiedLibraries.Mallocng
end

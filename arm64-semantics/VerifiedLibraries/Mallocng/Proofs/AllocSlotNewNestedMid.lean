/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNestedBase
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Nested Carving Mid-Stage Helpers & Steppers (`AllocSlotNewNestedMid`)

Provides spatial slot helpers (`slotSep_free_to_uninit`, `nestedSlot_reassemble`,
`activeHeadMetaAddr_insertNested`), the V4 child-slot canary initialization loop
(`step_child_slot_canaries_v4`, `blk 110`), and the V4 post-`bl` parent lookup & stride stepper
(`step_parent_lookup_v4`, `blk 92..93, 98 -> blk 99`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 VerifiedLibraries.MuslRust

/-! ## 1. Slot Spatial & `activeHeadMetaAddr` Helpers -/

theorem slotSep_free_to_uninit (g : Pure.GroupDesc) (idx : Nat)
    (hdr3 : Option (BitVec 8 × BitVec 16)) :
    slotSep g (.free hdr3, idx) ⊢
      |==> (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗ ptsToUninit (g.slotAddr idx - 3#64) 1 ∗
            ptsToUninit (g.slotAddr idx - 2#64) 2 ∗ ptsToUninit (g.slotAddr idx) (g.stride - 4)) := by
  have hsub3 : (g.slotAddr idx - 4#64) + 1#64 = g.slotAddr idx - 3#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsub2 : (g.slotAddr idx - 3#64) + 1#64 = g.slotAddr idx - 2#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hu3 : ptsToUninit (g.slotAddr idx - 3#64) 3 =
      (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit (g.slotAddr idx - 2#64) 2) := by
    rw [show (3 : Nat) = 1 + 2 from rfl, ptsToUninit_add (by decide)]
    change (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit ((g.slotAddr idx - 3#64) + 1#64) 2) = _
    rw [hsub2]
  cases hdr3 with
  | none => unfold slotSep; dsimp only; rw [hu3, sepConj_assoc]; exact bupd_intro _
  | some p =>
    rcases p with ⟨b3, off16⟩; unfold slotSep; dsimp only
    have happ := ptsTo_append (addr := g.slotAddr idx - 4#64) (dq := .full)
      (bs1 := [0#8]) (bs2 := [b3] ++ leBytes16 off16) (by simp [leBytes16])
    change (ptsTo (g.slotAddr idx - 4#64) .full ([0#8] ++ ([b3] ++ leBytes16 off16)) ∗ _) ⊢ _
    rw [happ, sepConj_assoc]
    change (ptsTo _ .full [0#8] ∗ ptsTo ((g.slotAddr idx - 4#64) + 1#64) .full _ ∗ _) ⊢ _
    rw [hsub3]
    have hbu : ptsTo (g.slotAddr idx - 3#64) .full ([b3] ++ leBytes16 off16) ⊢
        |==> ptsToUninit (g.slotAddr idx - 3#64) 3 := by
      have hl : ([b3] ++ leBytes16 off16).length = 3 := by simp [leBytes16]
      rw [← hl]; exact ptsTo_uninit_of_full _ _
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hbu) (bupd_frame_r _ _))) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_); rw [hu3]; sep_perm

theorem nestedSlot_reassemble (g : Pure.GroupDesc) (gid idx : Nat) :
    let slot := g.slotAddr idx
    (ptsTo (slot - 4#64) .full [0#8] ∗
     ptsTo (slot - 3#64) .full [(BitVec.ofNat 8 (idx % 32)) ||| 0xc0#8] ∗
     ptsTo (slot - 2#64) .full (leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16))))) =
    slotSep g (.nestedGroup gid (g.stride - 4) 0, idx) := by
  let slot := g.slotAddr idx
  have hsub3 : (slot - 4#64) + 1#64 = slot - 3#64 := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsub2 : (slot - 3#64) + 1#64 = slot - 2#64 := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  unfold slotSep nestedSlotPrefixSep activeSlotSuffixSep
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.sub_self, beq_self_eq_true, ↓reduceIte, sepConj_emp]
  have ha1 := ptsTo_append (addr := slot - 4#64) (dq := .full) (bs1 := [0#8])
    (bs2 := [(BitVec.ofNat 8 (idx % 32)) ||| 0xc0#8] ++ leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16))))
    (by simp [leBytes16])
  have ha2 := ptsTo_append (addr := slot - 3#64) (dq := .full)
    (bs1 := [(BitVec.ofNat 8 (idx % 32)) ||| 0xc0#8])
    (bs2 := leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16)))) (by simp [leBytes16])
  change _ = ptsTo (slot - 4#64) .full
    ([0#8] ++ ([(BitVec.ofNat 8 (idx % 32)) ||| 0xc0#8] ++ leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16)))))
  rw [ha1]; change _ = ptsTo (slot - 4#64) .full [0#8] ∗ ptsTo ((slot - 4#64) + 1#64) .full _
  rw [hsub3, ha2]; change _ = _ ∗ (ptsTo (slot - 3#64) .full _ ∗ ptsTo ((slot - 3#64) + 1#64) .full _)
  rw [hsub2]

private theorem find_set_eq_some_of_some (gs : List Pure.GroupDesc) (pos : Nat) (g' g0 : Pure.GroupDesc)
    (hpos : pos < gs.length) (hgid : g'.groupId = (gs[pos]'hpos).groupId)
    (hma : g'.metaAddr = (gs[pos]'hpos).metaAddr) (id : Nat)
    (hf : gs.find? (fun x => x.groupId == id) = some g0) :
    ∃ g1, (gs.set pos g').find? (fun x => x.groupId == id) = some g1 ∧ g1.metaAddr = g0.metaAddr := by
  induction gs generalizing pos with
  | nil => simp at hf
  | cons hd tl ih =>
    cases pos with
    | zero =>
      simp only [List.getElem_cons_zero] at hgid hma
      simp only [List.set_cons_zero, List.find?_cons, hgid] at hf ⊢
      cases h : hd.groupId == id <;> rw [h] at hf
      · exact ⟨g0, hf, rfl⟩
      · injection hf with heq; subst heq; exact ⟨g', rfl, hma⟩
    | succ p' =>
      simp only [List.set_cons_succ, List.find?_cons] at hf ⊢
      cases h : hd.groupId == id <;> rw [h] at hf
      · exact ih p' (Nat.lt_of_succ_lt_succ hpos) hgid hma hf
      · injection hf with heq; subst heq; exact ⟨hd, rfl, rfl⟩

theorem activeHeadMetaAddr_insertNested {st : Pure.MallocngState} {pPos sc : Nat}
    {pg' childG : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st) (hpPos : pPos < st.groups.length)
    (hsc : sc < 48) (hpg_id : pg'.groupId = (st.groups[pPos]'hpPos).groupId)
    (hpg_ma : pg'.metaAddr = (st.groups[pPos]'hpPos).metaAddr) (hc_id : childG.groupId = st.nextGroupId) :
    let st' := Pure.insertNestedGroupState st pPos pg' sc childG
    activeHeadMetaAddr st' sc = childG.metaAddr ∧
    (∀ i, i ≠ sc → activeHeadMetaAddr st' i = activeHeadMetaAddr st i) := by
  intro st'; obtain ⟨hlen_act, hrings_wf⟩ := inv_activeRings_wf hinv
  have hwf_all := inv_groups_wf hinv
  have hnone_new : (st.groups.set pPos pg').find? (fun g => g.groupId == childG.groupId) = none := by
    rw [List.find?_eq_none]; intro g hg; simp only [beq_iff_eq]
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    have hk0 : k < st.groups.length := by simpa using hk
    by_cases hkeq : k = pPos
    · subst hkeq; simp only [List.getElem_set_self]
      have := (hwf_all (st.groups[k]'hk0) (List.getElem_mem hk0)).1; omega
    · rw [List.getElem_set_ne (Ne.symm hkeq)]
      have := (hwf_all (st.groups[k]'hk0) (List.getElem_mem hk0)).1; omega
  constructor
  · unfold activeHeadMetaAddr
    have hget : st'.activeRings.getD sc [] = [childG.groupId] := by
      dsimp only [st', Pure.insertNestedGroupState]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
    rw [hget]; dsimp only [List.head?, st', Pure.insertNestedGroupState]
    rw [List.find?_append, hnone_new]; simp
  · intro i hi_ne; unfold activeHeadMetaAddr
    have hget : st'.activeRings.getD i [] = st.activeRings.getD i [] := by
      dsimp only [st', Pure.insertNestedGroupState]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi_ne)]
    rw [hget]
    by_cases hi48 : i < 48
    · have hi_lt : i < st.activeRings.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
      cases hhd : (st.activeRings[i]'hi_lt).head? with
      | none => rfl
      | some gid =>
        obtain ⟨g0, hg0_mem, hg0_id, _⟩ := (hrings_wf i hi_lt).2.1 gid (List.mem_of_head? hhd)
        have hf0 : st.groups.find? (fun g => g.groupId == gid) = some g0 := by
          rw [← hg0_id]; exact find_gid_eq_some (inv_groups_nodup hinv).1 hg0_mem
        obtain ⟨g1, hf1, hma1⟩ := find_set_eq_some_of_some st.groups pPos pg' g0 hpPos hpg_id hpg_ma gid hf0
        dsimp only [st', Pure.insertNestedGroupState]; rw [List.find?_append, hf0, hf1]; exact hma1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-! ## 2. Child-Slot Canary Loop (`blk 110`) -/

/-- Steps `rem` iterations of the child-slot canary loop (`blk 110`, `i .. i + rem - 1`),
    turning `ptsToUninit (childG.groupAddr + 12 + i * stride) (rem * stride)` into
    `sepList (slotSep childG) ((List.replicate rem (.free none)).zipIdx i)`. -/
theorem step_child_slot_canaries_v4
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {childG : Pure.GroupDesc} {cnt : Nat}
    {x0 x19 x20 x21 x22 x23 x28 : BitVec 64}
    (hcnt31 : cnt ≤ 31) (hstr_lo : 16 ≤ childG.stride) (hstr_hi : childG.stride ≤ 2048) :
    ∀ (rem i : Nat) (F : SepProp), i + rem = cnt →
      ((sepList (slotSep childG) ((List.replicate rem (.free none)).zipIdx i) ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 110
          [.int .w64 x0, .int .w64 (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)),
            .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 (cnt + 1)),
            .int .w64 x19, .int .w64 x20, .int .w64 x21, .int .w64 x22, .int .w64 x23,
            .int .w64 (BitVec.ofNat 64 childG.stride), .int .w64 x28]) →
      (ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)) (rem * childG.stride) ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 110
          [.int .w64 x0, .int .w64 (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)),
            .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (cnt + 1)),
            .int .w64 x19, .int .w64 x20, .int .w64 x21, .int .w64 x22, .int .w64 x23,
            .int .w64 (BitVec.ofNat 64 childG.stride), .int .w64 x28] := by
  intro rem
  induction rem with
  | zero =>
    intro i F hsum hcont
    have hi_eq : i = cnt := by omega
    subst hi_eq
    simp only [Nat.zero_mul, ptsToUninit_zero, List.replicate_zero, List.zipIdx_nil, sepList_nil] at hcont ⊢
    exact hcont
  | succ r ih =>
    intro i F hsum hcont
    let cur := childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)
    have hcur_split : ptsToUninit cur ((r + 1) * childG.stride) =
        (ptsToUninit cur 1 ∗ ptsToUninit (cur + 1#64) 3 ∗
          ptsToUninit (cur + 4#64) (childG.stride - 4) ∗
          ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + (i + 1) * childG.stride)) (r * childG.stride)) := by
      have hmul_le : r * childG.stride ≤ 31 * 2048 := Nat.mul_le_mul (by omega) hstr_hi
      have hlen : (r + 1) * childG.stride = 1 + (3 + ((childG.stride - 4) + r * childG.stride)) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hlen, ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
      have ha4 : cur + 1#64 + 3#64 = cur + 4#64 := by rw [BitVec.add_assoc]; rfl
      have haNext : cur + 4#64 + BitVec.ofNat 64 (childG.stride - 4) =
          childG.groupAddr + BitVec.ofNat 64 (12 + (i + 1) * childG.stride) := by
        dsimp only [cur]
        change childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride) + BitVec.ofNat 64 4 +
            BitVec.ofNat 64 (childG.stride - 4) = _
        rw [bv64_add_ofNat_nb, bv64_add_ofNat_nb]; congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
      change ptsToUninit cur 1 ∗ (ptsToUninit (cur + 1#64) 3 ∗
        (ptsToUninit (cur + 1#64 + 3#64) (childG.stride - 4) ∗
          ptsToUninit (cur + 1#64 + 3#64 + BitVec.ofNat 64 (childG.stride - 4)) (r * childG.stride))) = _
      rw [ha4, haNext]
    have hstep_ptr : cur + BitVec.ofNat 64 childG.stride =
        childG.groupAddr + BitVec.ofNat 64 (12 + (i + 1) * childG.stride) := by
      dsimp only [cur]; rw [bv64_add_ofNat_nb]; congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
    have hi1_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i) + 1#32) =
        BitVec.ofNat 64 (i + 1) :=
      (by decide : ∀ k : Fin 32,
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val) + 1#32) =
          BitVec.ofNat 64 (k.val + 1)) ⟨i, by omega⟩
    have hne_cond :
        (!((BitVec.truncate 32 (BitVec.ofNat 64 (i + 1))) - BitVec.truncate 32 (BitVec.ofNat 64 (cnt + 1)) == 0#32)) =
        true :=
      (by decide : ∀ (k c : Fin 32), k.val < c.val →
        (!((BitVec.truncate 32 (BitVec.ofNat 64 (k.val + 1))) -
          BitVec.truncate 32 (BitVec.ofNat 64 (c.val + 1)) == 0#32)) = true) ⟨i, by omega⟩ ⟨cnt, by omega⟩ (by dsimp; omega)
    rw [hcur_split]
    -- `blk 110`: store `0#8` at `cur`, increment `i`, advance `ptr` by `stride`, loop back to `blk 110`
    wp_erased_enter
    wp_erased_pure
    rw [sepConj_assoc]
    refine ShallowHelpers.wpOps_store_uninit_u8_erased rfl rfl ?_
    wp_erased_pure
    wp_erased_term
    rw [hi1_bv, hne_cond, hstep_ptr]
    simp only [↓reduceIte]
    have hslot_i : (ptsToU8 cur .full (BitVec.truncate 8 0#64) ∗ ptsToUninit (cur + 1#64) 3 ∗
        ptsToUninit (cur + 4#64) (childG.stride - 4)) = slotSep childG (.free none, i) :=
      freeNone_slotSep_eq childG i
    refine Entails.trans (Q := ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + (i + 1) * childG.stride))
        (r * childG.stride) ∗ (slotSep childG (.free none, i) ∗ F))
      (by rw [← hslot_i]; sep_frame) ?_
    refine ih (i + 1) (slotSep childG (.free none, i) ∗ F) (by omega) ?_
    refine Entails.trans ?_ hcont
    have hrep : List.replicate (r + 1) (Pure.SlotStatus.free none) =
        .free none :: List.replicate r (.free none) := rfl
    rw [hrep, List.zipIdx_cons, sepList_cons]
    sep_frame

/-! ## 3. Post-`bl` Parent Lookup & Stride (`blk 92..93, 98 -> blk 99`) -/

private theorem blk92_sxtw_stride_bv {pSc : Nat} (hpSc : pSc ≤ 23) :
    let u := Pure.sizeClassUnits pSc
    let s := Pure.sizeClassStride pSc
    BitVec.sshiftRight (BitVec.ofNat 64 pSc <<< 32) 32 =
      BitVec.ofNat 64 pSc ∧
    BitVec.ofNat 64 pSc <<< 1 = BitVec.ofNat 64 (2 * pSc) ∧
    BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 u)) <<< 4) - 4#32) =
      BitVec.ofNat 64 (s - 4) ∧
    BitVec.sshiftRight (BitVec.ofNat 64 (s - 4) <<< 32) 32 =
      BitVec.ofNat 64 (s - 4) ∧
    ((BitVec.zeroExtend 64 (BitVec.ofNat 16 u) &&& 0xffff#64) <<< 4) = BitVec.ofNat 64 s :=
  (by decide : ∀ p : Fin 24,
    let u := Pure.sizeClassUnits p.val
    let s := Pure.sizeClassStride p.val
    BitVec.sshiftRight (BitVec.ofNat 64 p.val <<< 32) 32 =
      BitVec.ofNat 64 p.val ∧
    BitVec.ofNat 64 p.val <<< 1 = BitVec.ofNat 64 (2 * p.val) ∧
    BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 u)) <<< 4) - 4#32) =
      BitVec.ofNat 64 (s - 4) ∧
    BitVec.sshiftRight (BitVec.ofNat 64 (s - 4) <<< 32) 32 =
      BitVec.ofNat 64 (s - 4) ∧
    ((BitVec.zeroExtend 64 (BitVec.ofNat 16 u) &&& 0xffff#64) <<< 4) = BitVec.ofNat 64 s) ⟨pSc, by omega⟩

/-- Steps `alloc_slot+0x6f4 .. 0x790` (`blk 92 -> 98 | 93 -> 98 -> blk 99`) in ProofLib V4:
    loads `st3.mmapCounter`, `pg.metaAddr` (`active[pSc]`), `size_classes[pSc]`, inspects
    `pg.flags` (`lastIdx` / `mapPages`), and computes parent stride `pg.stride` (`x6`) and
    `pg.stride - 4` (`x3`, `x5`) on entry to `blk 99`. -/
theorem step_parent_lookup_v4 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {st3 : Pure.MallocngState} {pg : Pure.GroupDesc}
    {pSc pIdx physB slotsB : Nat} {x19 x20 x21 x23 x24 x28 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hsctab : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hpSc : pSc ≤ 23) (hpg_sc : pg.sc = pSc)
    (hpg_last : pg.lastIdx < 32) (hpg_mp0 : pg.lastIdx = 0 → pg.mapPages = 0)
    (hpg_str : pg.stride = Pure.sizeClassStride pSc)
    (hhead : activeHeadMetaAddr st3 pSc = pg.metaAddr)
    (hcont :
      (ctx ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗
        ptsToU64 (pg.metaAddr + 32#64) .full
          (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages) ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 99
          [.int .w64 (BitVec.ofNat 64 pIdx),
            .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 st3.mmapCounter)),
            .int .w64 (BitVec.ofNat 64 (pg.stride - 4)),
            .int .w64 (BitVec.ofNat 64 (pg.stride - 4)),
            .int .w64 (BitVec.ofNat 64 pg.stride),
            .int .w64 pg.metaAddr, .int .w64 x19, .int .w64 x20, .int .w64 x21,
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
            .int .w64 x23, .int .w64 x24, .int .w64 x28]) :
    (ctx ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗
      ptsToU64 (pg.metaAddr + 32#64) .full
        (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 92
        [.int .w64 (BitVec.ofNat 64 pIdx), .int .w64 x19, .int .w64 x20, .int .w64 x21,
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 x23, .int .w64 x24, .int .w64 (BitVec.ofNat 64 pSc),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId)), .int .w64 x28] := by
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let pf := Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages
  have hsymCtx : arm64V4Arch.symAddr envCtx 10 = ctxAddr := hSym.symCtx
  have hsymSc : arm64V4Arch.symAddr envCtx 11 = pl.atomAddr malloc_size_classesAtomId := hSym.symSc
  have hmsc_id : malloc_size_classesAtom.id = malloc_size_classesAtomId := rfl
  have hpSc48 : pSc < 48 := by omega
  obtain ⟨hsx_p, hlsl1_p, hstr_m4, hsx_m4, hstr_lsl4⟩ := blk92_sxtw_stride_bv hpSc
  have hro_u16 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc))
      .discarded (BitVec.ofNat 16 (Pure.sizeClassUnits pSc)) := by
    rw [← hmsc_id]; exact Entails.trans hsctab (roData_sizeClass_u16 hpSc48)
  -- Helper for `blk 98 -> blk 99`
  have hgo_98 :
      (ctx ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗ ptsToU64 (pg.metaAddr + 32#64) .full pf ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 98
          [.int .w64 (BitVec.ofNat 64 pIdx),
            .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 st3.mmapCounter)),
            .int .w64 (BitVec.ofNat 64 (pg.stride - 4)),
            .int .w64 (BitVec.ofNat 64 (pg.stride - 4)),
            .int .w64 pg.metaAddr, .int .w64 x19, .int .w64 x20, .int .w64 x21,
            .int .w64 (Arm64.Obj.pageOf ctxAddr), .int .w64 x23, .int .w64 x24,
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId)), .int .w64 x28] := by
    rw [ptsToU64_eq_u16_rest (pg.metaAddr + 32#64) .full pf]
    wp_erased_enter
    wp_erased_pure
    wp_erased_load
    wp_erased_pure
    rw [hsymSc, bv64_pageOf_add_lo12', packMetaFlags_lo16_ubfx6 (by omega), hpg_sc, hlsl1_p]
    refine ShallowHelpers.wpOps_load_u16_ro_erased hro_u16 rfl ?_
    wp_erased_pure
    wp_erased_term
    rw [hstr_lsl4, ← hpg_str]
    refine Entails.trans ?_ hcont
    rw [ptsToU64_eq_u16_rest (pg.metaAddr + 32#64) .full pf]
    sep_frame
  -- Split `allocMetaStateSepAt` to expose `ctxAddr + 0x0c` (`mmapCounter`) and `active[pSc]`
  have hmc_act_split : allocMetaStateSepAt vg pl st3 physB slotsB =
      (ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st3.mmapCounter) ∗
       ptsToU64 (ctxAddr + BitVec.ofNat 64 (80 + 8 * pSc)) .full pg.metaAddr ∗
       mallocCtxHeadSep ctxAddr st3 ∗ mallocCtxMidSep ctxAddr st3 ∗
       mallocCtxActiveRestSep ctxAddr st3 pSc ∗ mallocCtxUsageSep ctxAddr st3 ∗
       mallocCtxUnmapSep ctxAddr st3 ∗ mallocCtxBouncesSep ctxAddr st3 ∗
       ptsTo (ctxAddr + 0x390#64) .full [st3.seq] ∗
       mallocCtxTailSepAt vg ctxAddr st3 physB slotsB) := by
    rw [allocMetaStateSepAt_eq_active_split pl st3 hpSc48 physB slotsB, hhead]
    unfold mallocCtxNonActiveSepAt; sep_perm
  rw [hmc_act_split, ptsToU64_eq_u8_rest (pg.metaAddr + 32#64) .full pf]
  -- `blk 92`: load `mmapCounter`, `active[pSc]`, `size_classes[pSc]`, `pf[0]`
  wp_erased_enter
  wp_erased_pure
  rw [hsymCtx, hsymSc, bv64_pageOf_add_lo12', hsx_p]
  wp_erased_load
  wp_erased_pure
  rw [active_addr_lsl3 ctxAddr hpSc48]
  wp_erased_load
  wp_erased_pure
  rw [hlsl1_p, bv64_pageOf_add_lo12']
  refine ShallowHelpers.wpOps_load_u16_ro_erased hro_u16 rfl ?_
  wp_erased_pure
  refine Entails.trans
    (Q := ptsToU8 (pg.metaAddr + 32#64) .full (BitVec.truncate 8 pf) ∗
      (ctx ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗
        ptsTo (pg.metaAddr + 32#64 + 1#64) .full ((leBytes64 pf).drop 1) ∗ F))
    (by rw [hmc_act_split]; sep_frame)
    (ShallowHelpers.wpOps_load_u8_erased rfl ?_)
  wp_erased_pure
  wp_erased_term
  have htz : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := fun x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
  rw [htz, hstr_m4, hsx_m4, ← hpg_str, packMetaFlags_lo8_and1f hpg_last]
  by_cases hl0 : pg.lastIdx = 0
  · have hcond : (!(BitVec.ofNat 64 pg.lastIdx == 0#64)) = false := by rw [hl0]; rfl
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (Q := ctx ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗
        ptsToU64 (pg.metaAddr + 32#64) .full pf ∗ F)
      (by rw [ptsToU64_eq_u8_rest (pg.metaAddr + 32#64) .full pf]; sep_frame) ?_
    -- `blk 93`: load full `pf` (u64), check `pf &&& 0xfffffffffffff000 == 0` -> `true` (via `hpg_mp0`)
    wp_erased_enter
    wp_erased_pure
    wp_erased_load
    wp_erased_pure
    wp_erased_term
    have hhi0 : pf &&& 0xfffffffffffff000#64 = 0#64 := by
      dsimp only [pf]; rw [hpg_mp0 hl0]; exact packMetaFlags_and_hi52_zero
    rw [hhi0]
    simp only [beq_self_eq_true, ↓reduceIte]
    refine Entails.trans ?_ hgo_98
    sep_frame
  · have hcond : (!(BitVec.ofNat 64 pg.lastIdx == 0#64)) = true :=
      (by decide : ∀ l : Fin 32, l.val ≠ 0 → (!(BitVec.ofNat 64 l.val == 0#64)) = true) ⟨pg.lastIdx, hpg_last⟩ hl0
    simp only [hcond, ↓reduceIte]
    refine Entails.trans ?_ hgo_98
    rw [ptsToU64_eq_u8_rest (pg.metaAddr + 32#64) .full pf]
    sep_frame

end VerifiedLibraries.Mallocng

end

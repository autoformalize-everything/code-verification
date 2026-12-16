/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplSlottedCore
import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# V4 Lock Check, Size-Class Bump (`BLK 6..16`), & Granularity-Parametric Slotted Contracts (`MallocImplSlotted`)

Re-exports `MallocImplSlottedCore` and completes:
1. V4 lock check & even-to-odd size-class bump (`BLK 6 -> 7 -> 8..16 -> 17/37`) at arbitrary
   `vg : VaGranularity` (`step_slotted_blk6`).
2. V4 `malloc` 1-insn tail-call wrapper (`malloc_wrap_v4_ok`) via `malloc_lower_l2_noTpidr`.
3. Symbol-level open-state and `MallocngHeapPAt vg` / `MallocngHeapAt vg` slotted & combined
   `__libc_malloc_impl` / `malloc` contracts parameterized by `h_alloc_slot`.
-/

set_option autoImplicit false
public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers

/-! ## 1. V4 Lock Check & Size-Class Bump (`BLK 6..16`) at `vg : VaGranularity` -/

@[irreducible] private def groupSepMasksRestAt (vg : VaGranularity) (g : Pure.GroupDesc) : SepProp :=
  let cnt := g.lastIdx + 1; let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
  ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  (∃ₛ b : BitVec 8, ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗ ptsTo (g.groupAddr + 8#64) .full [b]) ∗
  ptsToUninit (g.groupAddr + 9#64) 3 ∗ sepList (slotSep g) g.slots.zipIdx ∗
  (if 0 < g.mapPages then
     ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + cnt * g.stride)) ∗
     anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
   else if 12 + cnt * g.stride < g.nestedBytes then
     ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.nestedBytes - (13 + cnt * g.stride))
   else emp)

private theorem groupSepAt_eq_masks_ro (vg : VaGranularity) (g : Pure.GroupDesc) :
    groupSepAt vg g = (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupSepMasksRestAt vg g) := by
  unfold groupSepAt groupSepMasksRestAt; dsimp only; ac_rfl

private theorem mi_evalSelect_bool {sym : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (b t e : Bool) :
    evalCorePureOp sym ab tls (.select .bool) [.bool b, .bool t, .bool e] =
      .bool (if b then t else e) := by
  cases b <;> simp [evalCorePureOp, argAt, Val.asBool, Val.ty]

local syntax "v4_pure1_b" : tactic
local macro_rules
  | `(tactic| v4_pure1_b) =>
      `(tactic| (apply mi_wpOps_pure_cons
                 conv =>
                   rhs; arg 8; arg 1
                   dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
                   try rw [mi_evalSelect_int]
                   try rw [mi_evalSelect_bool]
                   try dsimp only [evalCorePureOp, mi_argAt_zero, mi_argAt_succ, Val.asBool]
                   try simp only [mi_val_asInt_same, mi_val_as64_int, mi_val_asBool_bool,
                     mi_ofInt64_zero, BitVec.add_zero,
                     evalBinOp, evalUnOp, evalCmpPred, evalOvfPred, W.bits,
                     mi_sh64_1, mi_sh64_2, mi_sh64_3, mi_sh64_4, mi_sh64_5, mi_sh64_6,
                     mi_sh64_32, mi_sh32_1, mi_sh32_2, mi_sh32_4, mi_sh32_5, mi_sh32_8, mi_sh32_27]))

local syntax "v4_pures_b" : tactic
local macro_rules
  | `(tactic| v4_pures_b) => `(tactic| repeat v4_pure1_b)

private theorem active_off_lsl3_slotted {sc : Nat} (hsc : sc < 48) :
    (BitVec.ofNat 64 sc + 0xa#64) <<< 3 = BitVec.ofNat 64 (0x50 + 8 * sc) :=
  (by decide : ∀ j : Fin 48, (BitVec.ofNat 64 j.val + 0xa#64) <<< 3 = BitVec.ofNat 64 (0x50 + 8 * j.val)) ⟨sc, hsc⟩

private theorem usage_off_lsl3_slotted {sc : Nat} (hsc : sc < 48) :
    (BitVec.ofNat 64 sc + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * sc) :=
  (by decide : ∀ j : Fin 48, (BitVec.ofNat 64 j.val + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * j.val)) ⟨sc, hsc⟩

private theorem blk7_cond_eq (m0 : BitVec 64) {sc0 : Nat} (hsc0 : sc0 < 48) :
    ((!(if (m0 == 0#64) = true then BitVec.truncate 32 (BitVec.ofNat 64 sc0) == 3#32 else true)) &&
      !((if (m0 == 0#64) = true then (BitVec.truncate 32 (BitVec.ofNat 64 sc0) - 3#32).slt 0#32 else false) !=
        (if (m0 == 0#64) = true then
          decide ((BitVec.truncate 32 (BitVec.ofNat 64 sc0)).toInt - (3#32).toInt < -(↑(2 ^ (32 - 1)) : Int) ∨
            (↑(2 ^ (32 - 1)) : Int) ≤ (BitVec.truncate 32 (BitVec.ofNat 64 sc0)).toInt - (3#32).toInt)
         else false))) =
    ((m0 == 0#64) && decide (3 < sc0)) := by
  cases h : (m0 == 0#64)
  · rfl
  · exact (by decide : ∀ j : Fin 48,
      ((!(BitVec.truncate 32 (BitVec.ofNat 64 j.val) == 3#32)) &&
        !(((BitVec.truncate 32 (BitVec.ofNat 64 j.val) - 3#32).slt 0#32) !=
          decide ((BitVec.truncate 32 (BitVec.ofNat 64 j.val)).toInt - (3#32).toInt < -(↑(2 ^ (32 - 1)) : Int) ∨
            (↑(2 ^ (32 - 1)) : Int) ≤ (BitVec.truncate 32 (BitVec.ofNat 64 j.val)).toInt - (3#32).toInt))) =
      decide (3 < j.val)) ⟨sc0, hsc0⟩

private theorem blk8_cond_eq {sc0 : Nat} (hsc0 : sc0 < 48) :
    (if (BitVec.truncate 32 (BitVec.ofNat 64 sc0)).sle 0x1f#32 = true then
      BitVec.truncate 32 (BitVec.ofNat 64 sc0) == 6#32
    else true) = decide (31 < sc0 ∨ sc0 = 6) :=
  (by decide : ∀ j : Fin 48,
    (if (BitVec.truncate 32 (BitVec.ofNat 64 j.val)).sle 0x1f#32 = true then
      BitVec.truncate 32 (BitVec.ofNat 64 j.val) == 6#32
    else true) = decide (31 < j.val ∨ j.val = 6)) ⟨sc0, hsc0⟩

private theorem blk9_cond_eq {sc0 : Nat} (hsc0 : sc0 < 48) :
    ((BitVec.ofNat 64 sc0 &&& 1#64) != 0#64) = decide (sc0 % 2 ≠ 0) :=
  (by decide : ∀ j : Fin 48,
    ((BitVec.ofNat 64 j.val &&& 1#64) != 0#64) = decide (j.val % 2 ≠ 0)) ⟨sc0, hsc0⟩

private theorem blk11_sc1_raw_eq {sc0 : Nat} (hsc0 : sc0 < 48) (heven : sc0 % 2 = 0) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc0) ||| 1#32) =
      BitVec.ofNat 64 (sc0 + 1) :=
  (by decide : ∀ j : Fin 48, j.val % 2 = 0 →
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 j.val) ||| 1#32) =
      BitVec.ofNat 64 (j.val + 1)) ⟨sc0, hsc0⟩ heven

private theorem blk11_sc1_eq {sc0 : Nat} (hsc0 : sc0 < 48) (heven : sc0 % 2 = 0) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc0) ||| 1#32) <<< 32).sshiftRight 32 =
      BitVec.ofNat 64 (sc0 + 1) :=
  (by decide : ∀ j : Fin 48, j.val % 2 = 0 →
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 j.val) ||| 1#32) <<< 32).sshiftRight 32 =
      BitVec.ofNat 64 (j.val + 1)) ⟨sc0, hsc0⟩ heven

private theorem blk16_sc1_zext {sc1 : Nat} (hsc1 : sc1 < 48) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc1)) = BitVec.ofNat 64 sc1 :=
  (by decide : ∀ j : Fin 48,
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 j.val)) = BitVec.ofNat 64 j.val) ⟨sc1, hsc1⟩

private theorem blk15_le12_of_ugt_false {v : BitVec 64} (h : (0xc#64).ult v = false) : v.toNat ≤ 12 := by
  have h1 : decide ((0xc#64).toNat < v.toNat) = false := by simpa [BitVec.ult] using h
  have hnot : ¬ ((0xc#64).toNat < v.toNat) := of_decide_eq_false h1
  change ¬ (12 < v.toNat) at hnot
  omega

private theorem blk_sc1_props {sc0 : Nat} (hnot : ¬ (31 < sc0 ∨ sc0 = 6)) (heven : ¬ (sc0 % 2 ≠ 0)) :
    sc0 + 1 < 48 ∧ sc0 < 32 ∧ sc0 % 2 = 0 ∧ sc0 ≠ 6 := by omega

private theorem blk_u0_zero_of_ne_false {u0 : BitVec 64} (h : (u0 != 0#64) = false) : u0 = 0#64 := by
  have h1 : (u0 == 0#64) = true := by simpa [bne] using h
  exact eq_of_beq h1

private theorem blk_allocSlot_stack_le (sc : Nat) : allocSlotStackNeed sc ≤ 816 := by
  have h6 := Pure.allocSlotMaxDepth_le_6 sc
  unfold allocSlotStackNeed; omega

private theorem step_slotted_bump_blk15 {vg : VaGranularity} {ctx : SepProp} [SepPersistent ctx]
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {sc0 req physBudget slotsBudget : Nat} {fastSmall : Bool}
    {uVal : BitVec 64}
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
    (hsc0_eq : sc0 = Pure.sizeToClass req) (hsc0 : sc0 < 48) (hsc1 : sc0 + 1 < 48)
    (hch1 : SlottedSizeClassChoice req (sc0 + 1))
    (hu0 : st.usageByClass.getD sc0 0#64 = 0#64)
    (hu_ok : uVal.toNat ≤ 12 →
      (st.usageByClass.getD (sc0 + 1) 0#64).toNat ≤ 12 ∨
      (st.usageByClass.getD (sc0 + 1) 0#64 + 3#64).toNat ≤ 12) :
    (ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
    miWp (slottedEnvCtx vg pl fastSmall) cfg ab
      (slottedZeroIdPost vg γ pl st retiredIds req physBudget slotsBudget fastSmall)
      tailPost onExit 15
      [.int .w64 uVal,
       .int .w64 (BitVec.ofNat 64 req),
       .int .w64 (BitVec.ofNat 64 sc0),
       .int .w64 (pl.symAddr "__malloc_lock" &&& 0xfffffffffffff000#64),
       .int .w64 (BitVec.ofNat 64 (sc0 + 1)),
       .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64),
       .int .w64 (activeHeadMetaAddr st (sc0 + 1))] := by
  wp_erased_enter_l2
  mi_v4_pures
  apply ErasedSteps.wpOps_nil_erased
  by_cases hgt : (0xc#64).ult uVal = true
  · refine wpTerm_condBr_eq (c := true)
      (by simp only [mi_envGet_zero, Val.asBool, hgt])
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl)
      rfl ?_
    simp only [↓reduceIte]
    exact step_slotted_slow_blk37 hpl hsc_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
      hsc0 (Or.inl hsc0_eq) (SlottedBumpUsageGuard.of_eq hsc0_eq)
  · have hgt_f : (0xc#64).ult uVal = false := Bool.eq_false_iff.mpr hgt
    have hu_le : uVal.toNat ≤ 12 := blk15_le12_of_ugt_false hgt_f
    refine wpTerm_condBr_eq (c := false)
      (by simp only [mi_envGet_zero, Val.asBool, hgt_f])
      rfl
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- BLK 16: `zext32 (trunc32 (sc0 + 1))` -> BLK 17
    wp_erased_enter_l2
    mi_v4_pures
    apply ErasedSteps.wpOps_nil_erased
    have hze1 := blk16_sc1_zext hsc1
    refine mi_wpTerm_br_eq (by
      simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hze1]; rfl) ?_
    have hbump1 : SlottedBumpUsageGuard st req (sc0 + 1) := by
      subst hsc0_eq
      exact SlottedBumpUsageGuard.of_bump hinv hsc1 hu0 (hu_ok hu_le)
    exact step_slotted_at_blk17 hpl hsc_ro hdeb_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
      hsc1 hch1 hbump1

private theorem step_slotted_bump_blk14 {vg : VaGranularity} {ctx : SepProp} [SepPersistent ctx]
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {sc0 req physBudget slotsBudget : Nat} {fastSmall : Bool}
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
    (hsc0_eq : sc0 = Pure.sizeToClass req) (hsc0 : sc0 < 48) (hsc1 : sc0 + 1 < 48)
    (hch1 : SlottedSizeClassChoice req (sc0 + 1))
    (hu0 : st.usageByClass.getD sc0 0#64 = 0#64) :
    (ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
    miWp (slottedEnvCtx vg pl fastSmall) cfg ab
      (slottedZeroIdPost vg γ pl st retiredIds req physBudget slotsBudget fastSmall)
      tailPost onExit 14
      [.int .w64 (st.usageByClass.getD (sc0 + 1) 0#64),
       .int .w64 (BitVec.ofNat 64 req),
       .int .w64 (BitVec.ofNat 64 sc0),
       .int .w64 (pl.symAddr "__malloc_lock" &&& 0xfffffffffffff000#64),
       .int .w64 (BitVec.ofNat 64 (sc0 + 1)),
       .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64),
       .int .w64 (activeHeadMetaAddr st (sc0 + 1))] := by
  wp_erased_enter_l2
  mi_v4_pures
  apply ErasedSteps.wpOps_nil_erased
  refine mi_wpTerm_br_eq (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
  exact step_slotted_bump_blk15 hpl hsc_ro hdeb_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
    hsc0_eq hsc0 hsc1 hch1 hu0 (fun h => Or.inr h)

private theorem step_slotted_bump_blk11 {vg : VaGranularity} {ctx : SepProp} [SepPersistent ctx]
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {sc0 req physBudget slotsBudget : Nat} {fastSmall : Bool}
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
    (hsc0_eq : sc0 = Pure.sizeToClass req) (hsc0 : sc0 < 48) (hsc1 : sc0 + 1 < 48)
    (heven : sc0 % 2 = 0) (hch1 : SlottedSizeClassChoice req (sc0 + 1))
    (hu0 : st.usageByClass.getD sc0 0#64 = 0#64) :
    (ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
    miWp (slottedEnvCtx vg pl fastSmall) cfg ab
      (slottedZeroIdPost vg γ pl st retiredIds req physBudget slotsBudget fastSmall)
      tailPost onExit 11
      [.int .w64 (BitVec.ofNat 64 req),
       .int .w64 (BitVec.ofNat 64 sc0),
       .int .w64 (pl.symAddr "__malloc_lock" &&& 0xfffffffffffff000#64),
       .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64),
       .int .w64 (pl.atomAddr malloc_contextAtom.id)] := by
  let ctxA := pl.atomAddr malloc_contextAtom.id
  have hsc1_raw := blk11_sc1_raw_eq hsc0 heven
  have hsc1_eq := blk11_sc1_eq hsc0 heven
  have hact1 := active_off_lsl3_slotted hsc1
  have husg1 := usage_off_lsl3_slotted hsc1
  wp_erased_enter_l2
  mi_v4_pures
  let r11m1 : SepProp :=
    ptsToU64 (ctxA + BitVec.ofNat 64 (0x1d0 + 8 * (sc0 + 1))) .full (st.usageByClass.getD (sc0 + 1) 0#64) ∗
    ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
    mallocCtxHeadSep ctxA st ∗ ptsToU32 (ctxA + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    mallocCtxMidSep ctxA st ∗ mallocCtxActiveRestSep ctxA st (sc0 + 1) ∗
    mallocCtxUsageRestSep ctxA st (sc0 + 1) ∗ mallocCtxUnmapSep ctxA st ∗
    mallocCtxBouncesSep ctxA st ∗ ptsTo (ctxA + 0x390#64) .full [st.seq] ∗
    mallocCtxTailSepAt vg ctxA st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups
  refine Entails.trans (Q := ptsToU64 (ctxA + BitVec.ofNat 64 (0x50 + 8 * (sc0 + 1))) .full
      (activeHeadMetaAddr st (sc0 + 1)) ∗ r11m1)
    (by
      rw [allocMetaStateSep_eq_slotFields (vg := vg) pl st physBudget slotsBudget,
        mallocCtxActiveSep_extract ctxA st hsc1, mallocCtxUsageSep_extract ctxA st hsc1]
      unfold r11m1; sep_perm) ?_
  refine wpOps_load_u64_erased (P := r11m1) (addr := ctxA + BitVec.ofNat 64 (0x50 + 8 * (sc0 + 1)))
    (by simp only [mi_envGet_zero, hsc1_eq, hact1]; rfl) ?_
  mi_v4_pures
  let r11u1 : SepProp :=
    ptsToU64 (ctxA + BitVec.ofNat 64 (0x50 + 8 * (sc0 + 1))) .full (activeHeadMetaAddr st (sc0 + 1)) ∗
    ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
    mallocCtxHeadSep ctxA st ∗ ptsToU32 (ctxA + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    mallocCtxMidSep ctxA st ∗ mallocCtxActiveRestSep ctxA st (sc0 + 1) ∗
    mallocCtxUsageRestSep ctxA st (sc0 + 1) ∗ mallocCtxUnmapSep ctxA st ∗
    mallocCtxBouncesSep ctxA st ∗ ptsTo (ctxA + 0x390#64) .full [st.seq] ∗
    mallocCtxTailSepAt vg ctxA st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups
  refine Entails.trans (Q := ptsToU64 (ctxA + BitVec.ofNat 64 (0x1d0 + 8 * (sc0 + 1))) .full
      (st.usageByClass.getD (sc0 + 1) 0#64) ∗ r11u1)
    (by unfold r11m1 r11u1; sep_perm) ?_
  refine wpOps_load_u64_erased (P := r11u1) (addr := ctxA + BitVec.ofNat 64 (0x1d0 + 8 * (sc0 + 1)))
    (by simp only [mi_envGet_zero, hsc1_eq, husg1]; rfl) ?_
  mi_v4_pures
  apply ErasedSteps.wpOps_nil_erased
  have hrestore : (ptsToU64 (ctxA + BitVec.ofNat 64 (0x1d0 + 8 * (sc0 + 1))) .full
        (st.usageByClass.getD (sc0 + 1) 0#64) ∗ r11u1) ⊢
      (ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) := by
    rw [allocMetaStateSep_eq_slotFields (vg := vg) pl st physBudget slotsBudget,
      mallocCtxActiveSep_extract ctxA st hsc1, mallocCtxUsageSep_extract ctxA st hsc1]
    unfold r11u1; sep_perm
  rcases activeHead_of_inv hinv hsc1 with hm1_zero | ⟨gPos1, hgPos1, hm1_eq, _, hm1_nz, _, _⟩
  · -- m1 == 0 -> BLK 14
    refine wpTerm_condBr_eq (c := true)
      (by simp only [mi_envGet_zero, Val.asBool, hm1_zero]; rfl)
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hsc1_raw]; rfl)
      rfl ?_
    simp only [↓reduceIte]
    exact Entails.trans hrestore
      (step_slotted_bump_blk14 hpl hsc_ro hdeb_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
        hsc0_eq hsc0 hsc1 hch1 hu0)
  · -- m1 = g1.metaAddr ≠ 0 -> BLK 12 -> (15 | 13 -> (15 | 14))
    let g1 := st.groups[gPos1]'hgPos1
    have hm1_f : (activeHeadMetaAddr st (sc0 + 1) == 0#64) = false := by
      rw [hm1_eq]; exact beq_false_of_ne hm1_nz
    refine wpTerm_condBr_eq (c := false)
      (by simp only [mi_envGet_zero, Val.asBool, hm1_f])
      rfl
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hsc1_raw]; rfl) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans hrestore ?_
    wp_erased_enter_l2
    mi_v4_pures
    let r12 : SepProp :=
      ptsToU32 (g1.metaAddr + 28#64) .full g1.freedMask ∗
      ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
      groupSepMasksRestAt vg g1 ∗
      sepList (groupSepAt vg) (st.groups.take gPos1 ++ st.groups.drop (gPos1 + 1))
    refine Entails.trans (Q := ptsToU32 (g1.metaAddr + 24#64) .full g1.availMask ∗ r12)
      (by
        rw [sepList_extract (groupSepAt vg) st.groups gPos1 hgPos1, groupSepAt_eq_masks_ro vg g1]
        unfold r12; sep_perm) ?_
    refine wpOps_load_u32_erased (P := r12) (addr := g1.metaAddr + 24#64)
      (by simp only [mi_envGet_zero, hm1_eq]; rfl) ?_
    mi_v4_pures
    apply ErasedSteps.wpOps_nil_erased
    have hrestore_g1 : (ptsToU32 (g1.metaAddr + 24#64) .full g1.availMask ∗ r12) ⊢
        (ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) := by
      rw [sepList_extract (groupSepAt vg) st.groups gPos1 hgPos1, groupSepAt_eq_masks_ro vg g1]
      unfold r12; sep_perm
    by_cases hav1 : (g1.availMask != 0#32) = true
    · refine wpTerm_condBr_eq (c := true)
        (by simp only [mi_envGet_zero, Val.asBool, hav1])
        (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl)
        rfl ?_
      simp only [↓reduceIte]
      exact Entails.trans hrestore_g1
        (step_slotted_bump_blk15 hpl hsc_ro hdeb_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
          hsc0_eq hsc0 hsc1 hch1 hu0 (fun h => Or.inl h))
    · have hav1_f : (g1.availMask != 0#32) = false := Bool.eq_false_iff.mpr hav1
      refine wpTerm_condBr_eq (c := false)
        (by simp only [mi_envGet_zero, Val.asBool, hav1_f])
        rfl
        (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- BLK 13: load `g1.freedMask`
      wp_erased_enter_l2
      mi_v4_pures
      let r13 : SepProp :=
        ptsToU32 (g1.metaAddr + 24#64) .full g1.availMask ∗
        ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        groupSepMasksRestAt vg g1 ∗
        sepList (groupSepAt vg) (st.groups.take gPos1 ++ st.groups.drop (gPos1 + 1))
      refine Entails.trans (Q := ptsToU32 (g1.metaAddr + 28#64) .full g1.freedMask ∗ r13)
        (by unfold r12 r13; sep_perm) ?_
      refine wpOps_load_u32_erased (P := r13) (addr := g1.metaAddr + 28#64)
        (by simp only [mi_envGet_zero, hm1_eq]; rfl) ?_
      mi_v4_pures
      apply ErasedSteps.wpOps_nil_erased
      have hrestore_13 : (ptsToU32 (g1.metaAddr + 28#64) .full g1.freedMask ∗ r13) ⊢
          (ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
            allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) := by
        rw [sepList_extract (groupSepAt vg) st.groups gPos1 hgPos1, groupSepAt_eq_masks_ro vg g1]
        unfold r13; sep_perm
      by_cases hfm1 : (g1.freedMask != 0#32) = true
      · refine wpTerm_condBr_eq (c := true)
          (by simp only [mi_envGet_zero, Val.asBool, hfm1])
          (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl)
          rfl ?_
        simp only [↓reduceIte]
        exact Entails.trans hrestore_13
          (step_slotted_bump_blk15 hpl hsc_ro hdeb_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
            hsc0_eq hsc0 hsc1 hch1 hu0 (fun h => Or.inl h))
      · have hfm1_f : (g1.freedMask != 0#32) = false := Bool.eq_false_iff.mpr hfm1
        refine wpTerm_condBr_eq (c := false)
          (by simp only [mi_envGet_zero, Val.asBool, hfm1_f])
          rfl
          (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Entails.trans hrestore_13
          (step_slotted_bump_blk14 hpl hsc_ro hdeb_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
            hsc0_eq hsc0 hsc1 hch1 hu0)

/-- V4 slotted lock check + even-to-odd bump (`BLK 6 -> 7 -> 8..16 -> 17/37`). -/
private theorem step_slotted_blk6 {vg : VaGranularity} {ctx : SepProp} [SepPersistent ctx]
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {req physBudget slotsBudget : Nat} {fastSmall : Bool}
    (hpl : MallocngPlacement pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hinv : Pure.MallocngStateInv st)
    (hreq_lo : 1 ≤ req) (hreq_hi : req < Pure.MMAP_THRESHOLD)
    (hmode_pre :
      if fastSmall then
        ∀ sc', SlottedSizeClassChoice req sc' → AllocSlotFastSmallPre sc' req st physBudget slotsBudget
      else
        Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
          metaShiftGuardAt vg st 25)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg) :
    let sc0 := Pure.sizeToClass req
    (ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
    miWp (slottedEnvCtx vg pl fastSmall) cfg ab
      (slottedZeroIdPost vg γ pl st retiredIds req physBudget slotsBudget fastSmall)
      tailPost onExit 6
      [.int .w64 (BitVec.ofNat 64 req),
       .int .w64 (BitVec.ofNat 64 sc0),
       .int .w64 (BitVec.ofNat 64 sc0)] := by
  intro sc0
  have hsc0 : sc0 < 48 := Pure.sizeToClass_lt_48 hreq_hi
  let ctxA := pl.atomAddr malloc_contextAtom.id
  have hlibc_sym : (slottedEnvCtx vg pl fastSmall).symAddr miSymLibc = pl.symAddr "__libc" := rfl
  have hlock_sym : (slottedEnvCtx vg pl fastSmall).symAddr miSymMallocLock = pl.symAddr "__malloc_lock" := rfl
  have hctx_sym : (slottedEnvCtx vg pl fastSmall).symAddr miSymMallocContext = ctxA := rfl
  have hctx_add : (ctxA &&& 0xfffffffffffff000#64) + (ctxA &&& 0xfff#64) = ctxA :=
    bv64_add_page_lo12 ctxA
  have hact0 := active_off_lsl3_slotted hsc0
  have husg0 := usage_off_lsl3_slotted hsc0
  -- BLK 6: check `__libc.need_locks == 0` -> BLK 7
  wp_erased_enter_l2
  mi_v4_pures
  let r6 : SepProp := ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
    allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups
  refine Entails.trans (Q := ptsToU8 (pl.symAddr "__libc" + 3#64) .discarded 0#8 ∗ r6)
    (by
      refine Entails.trans (Q := ctx ∗ r6) (by unfold r6; sep_frame) ?_
      refine sepConj_mono_left r6 ?_
      unfold ptsToU8; exact hnl0) ?_
  refine wpOps_load_u8_erased (P := r6) (addr := pl.symAddr "__libc" + 3#64)
    (by simp only [mi_envGet_zero, hlibc_sym]) ?_
  mi_v4_pures
  apply ErasedSteps.wpOps_nil_erased
  refine wpTerm_condBr_eq (c := false)
    (by simp only [mi_envGet_zero, Val.asBool]; rfl)
    rfl
    (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hlock_sym]; rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans (Q := r6) (by sep_frame) ?_
  -- BLK 7: load `active[sc0]`, evaluate ccmp condition -> BLK 8 or BLK 17
  wp_erased_enter_l2
  mi_v4_pures
  let r7 : SepProp :=
    ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
    mallocCtxHeadSep ctxA st ∗ ptsToU32 (ctxA + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    mallocCtxMidSep ctxA st ∗ mallocCtxActiveRestSep ctxA st sc0 ∗
    mallocCtxUsageSep ctxA st ∗ mallocCtxUnmapSep ctxA st ∗
    mallocCtxBouncesSep ctxA st ∗ ptsTo (ctxA + 0x390#64) .full [st.seq] ∗
    mallocCtxTailSepAt vg ctxA st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups
  refine Entails.trans (Q := ptsToU64 (ctxA + BitVec.ofNat 64 (0x50 + 8 * sc0)) .full
      (activeHeadMetaAddr st sc0) ∗ r7)
    (by
      unfold r6 r7
      rw [allocMetaStateSep_eq_slotFields (vg := vg) pl st physBudget slotsBudget,
        mallocCtxActiveSep_extract ctxA st hsc0]
      sep_perm) ?_
  refine wpOps_load_u64_erased (P := r7) (addr := ctxA + BitVec.ofNat 64 (0x50 + 8 * sc0))
    (by simp only [mi_envGet_zero, hctx_sym, hctx_add, hact0]) ?_
  v4_pures_b
  apply ErasedSteps.wpOps_nil_erased
  have hrestore7 : (ptsToU64 (ctxA + BitVec.ofNat 64 (0x50 + 8 * sc0)) .full
        (activeHeadMetaAddr st sc0) ∗ r7) ⊢ r6 := by
    unfold r6 r7
    rw [allocMetaStateSep_eq_slotFields (vg := vg) pl st physBudget slotsBudget,
      mallocCtxActiveSep_extract ctxA st hsc0]
    sep_perm
  have hc7 := blk7_cond_eq (activeHeadMetaAddr st sc0) hsc0
  by_cases h7 : ((activeHeadMetaAddr st sc0 == 0#64) && decide (3 < sc0)) = true
  · -- active[sc0] == 0 ∧ 3 < sc0 -> BLK 8
    refine wpTerm_condBr_eq (c := true)
      (by simp only [mi_envGet_zero, Val.asBool]; exact hc7.trans h7)
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hctx_sym, hctx_add]; rfl)
      rfl ?_
    simp only [↓reduceIte]
    refine Entails.trans hrestore7 ?_
    -- BLK 8: `sc0 > 31 ∨ sc0 = 6` -> BLK 37 else BLK 9
    wp_erased_enter_l2
    v4_pures_b
    apply ErasedSteps.wpOps_nil_erased
    have hc8 := blk8_cond_eq hsc0
    by_cases h8 : 31 < sc0 ∨ sc0 = 6
    · have h8_t : decide (31 < sc0 ∨ sc0 = 6) = true := decide_eq_true h8
      refine wpTerm_condBr_eq (c := true)
        (by simp only [mi_envGet_zero, Val.asBool, hc8, h8_t])
        (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl)
        rfl ?_
      simp only [↓reduceIte]
      exact step_slotted_slow_blk37 hpl hsc_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
        hsc0 (Or.inl rfl) (SlottedBumpUsageGuard.of_eq rfl)
    · have h8_f : decide (31 < sc0 ∨ sc0 = 6) = false := decide_eq_false h8
      refine wpTerm_condBr_eq (c := false)
        (by simp only [mi_envGet_zero, Val.asBool, hc8, h8_f])
        rfl
        (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- BLK 9: `(sc0 &&& 1) != 0` -> BLK 37 else BLK 10
      wp_erased_enter_l2
      mi_v4_pures
      apply ErasedSteps.wpOps_nil_erased
      have hc9 := blk9_cond_eq hsc0
      by_cases h9 : sc0 % 2 ≠ 0
      · have h9_t : decide (sc0 % 2 ≠ 0) = true := decide_eq_true h9
        refine wpTerm_condBr_eq (c := true)
          (by simp only [mi_envGet_zero, Val.asBool, hc9, h9_t])
          (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl)
          rfl ?_
        simp only [↓reduceIte]
        exact step_slotted_slow_blk37 hpl hsc_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
          hsc0 (Or.inl rfl) (SlottedBumpUsageGuard.of_eq rfl)
      · have h9_f : decide (sc0 % 2 ≠ 0) = false := decide_eq_false h9
        have ⟨hsc1, hlt32, heven, hne6⟩ := blk_sc1_props h8 h9
        have hch1 : SlottedSizeClassChoice req (sc0 + 1) := Or.inr ⟨hlt32, heven, hne6, rfl⟩
        refine wpTerm_condBr_eq (c := false)
          (by simp only [mi_envGet_zero, Val.asBool, hc9, h9_f])
          rfl
          (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        -- BLK 10: load `usage[sc0]` -> `!= 0` to BLK 37 else BLK 11
        wp_erased_enter_l2
        mi_v4_pures
        let r10 : SepProp :=
          ctx ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
          mallocCtxHeadSep ctxA st ∗ ptsToU32 (ctxA + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
          mallocCtxMidSep ctxA st ∗ mallocCtxActiveSep ctxA st ∗
          mallocCtxUsageRestSep ctxA st sc0 ∗ mallocCtxUnmapSep ctxA st ∗
          mallocCtxBouncesSep ctxA st ∗ ptsTo (ctxA + 0x390#64) .full [st.seq] ∗
          mallocCtxTailSepAt vg ctxA st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups
        refine Entails.trans (Q := ptsToU64 (ctxA + BitVec.ofNat 64 (0x1d0 + 8 * sc0)) .full
            (st.usageByClass.getD sc0 0#64) ∗ r10)
          (by
            unfold r6 r10
            rw [allocMetaStateSep_eq_slotFields (vg := vg) pl st physBudget slotsBudget,
              mallocCtxUsageSep_extract ctxA st hsc0]
            sep_perm) ?_
        refine wpOps_load_u64_erased (P := r10) (addr := ctxA + BitVec.ofNat 64 (0x1d0 + 8 * sc0))
          (by simp only [mi_envGet_zero, husg0]) ?_
        mi_v4_pures
        apply ErasedSteps.wpOps_nil_erased
        have hrestore10 : (ptsToU64 (ctxA + BitVec.ofNat 64 (0x1d0 + 8 * sc0)) .full
              (st.usageByClass.getD sc0 0#64) ∗ r10) ⊢ r6 := by
          unfold r6 r10
          rw [allocMetaStateSep_eq_slotFields (vg := vg) pl st physBudget slotsBudget,
            mallocCtxUsageSep_extract ctxA st hsc0]
          sep_perm
        by_cases hu0_ne : (st.usageByClass.getD sc0 0#64 != 0#64) = true
        · refine wpTerm_condBr_eq (c := true)
            (by simp only [mi_envGet_zero, Val.asBool, hu0_ne])
            (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl)
            rfl ?_
          simp only [↓reduceIte]
          exact Entails.trans hrestore10
            (step_slotted_slow_blk37 hpl hsc_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
              hsc0 (Or.inl rfl) (SlottedBumpUsageGuard.of_eq rfl))
        · have hu0_f : (st.usageByClass.getD sc0 0#64 != 0#64) = false := Bool.eq_false_iff.mpr hu0_ne
          have hu0_z : st.usageByClass.getD sc0 0#64 = 0#64 := blk_u0_zero_of_ne_false hu0_f
          refine wpTerm_condBr_eq (c := false)
            (by simp only [mi_envGet_zero, Val.asBool, hu0_f])
            rfl
            (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Entails.trans hrestore10
            (step_slotted_bump_blk11 hpl hsc_ro hdeb_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
              rfl hsc0 hsc1 heven hch1 hu0_z)
  · -- ¬(active[sc0] == 0 ∧ 3 < sc0) -> BLK 17
    have h7_f : ((activeHeadMetaAddr st sc0 == 0#64) && decide (3 < sc0)) = false :=
      Bool.eq_false_iff.mpr h7
    refine wpTerm_condBr_eq (c := false)
      (by simp only [mi_envGet_zero, Val.asBool]; exact hc7.trans h7_f)
      rfl
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hctx_sym]; rfl) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Entails.trans hrestore7
      (step_slotted_at_blk17 hpl hsc_ro hdeb_ro hinv hreq_lo hreq_hi hmode_pre hphys_cap
        hsc0 (Or.inl rfl) (SlottedBumpUsageGuard.of_eq rfl))

/-! ## 2. V4 Slotted Lowering, `malloc` V4 Wrapper, & Open-State Contracts -/

private theorem slottedEnvCtx_lower {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (fastSmall : Bool)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
      ctx (slottedEnvCtx vg pl fastSmall) cc1_1 (80 + 816) .sysv
      (FrameChunksAbLayout 80 mallocImplV4Chunks) mallocImplV4L2 := by
  have hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hdeps : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  refine mallocImplV4_lower_l2_noTpidr onExit pl ctx (slottedEnvCtx vg pl fastSmall) 816 (fun _ => 816)
    hpl hcode (fun _ _ => Nat.le_refl 816) (by
      intro desc calleeCc sig spec hd hlu hsig hcall
      simp only [mallocImplV4Callees, Generated.MallocImplDecomp.mallocImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- __unlock
        rcases hcall with ⟨_, _, rfl⟩ | ⟨h, _⟩
        · have hcc : calleeCc = cc1_0 := Option.some.inj (hlu.symm.trans rfl)
          subst hcc
          have hsig_eq : sig = ABI.V2.CallSig.c 1 0 816 .sysv := by
            rw [callConvToCallSig?_cc1_0] at hsig; exact Option.some.inj hsig.symm
          subst hsig_eq
          refine ⟨rfl, ?_⟩
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact mallocLockNoop_fnSpecAt (pl.atomAddr malloc_lockAtom.id) 816
            (AbiCallOk.mono_ctx hdeps (deps.unlock_ok .full))
        · nomatch h
      · -- ___errno_location (unused)
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ <;> nomatch h
      · -- __mmap (unused)
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ <;> nomatch h
      · -- __malloc_alloc_meta (unused)
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ <;> nomatch h
      · -- __lock (unused)
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ <;> nomatch h
      · -- munmap (unused)
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ <;> nomatch h
      · -- alloc_slot
        rcases hcall with ⟨h, _⟩ | ⟨_, _, sc, req, st, pb, sb, rfl⟩
        · nomatch h
        · have hcc : calleeCc = cc2_1 := Option.some.inj (hlu.symm.trans rfl)
          subst hcc
          have hsig_eq : sig = ABI.V2.CallSig.c 2 1 816 .sysv := by
            rw [callConvToCallSig?_cc2_1] at hsig; exact Option.some.inj hsig.symm
          subst hsig_eq
          refine ⟨rfl, ?_⟩
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
          exact fnSpecAt_of_abiCallOk_v4_cc (cc := cc2_1) (stackNeed := 816)
            (callConvToCallSig?_cc2_1 816) rfl (blk_allocSlot_stack_le sc)
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (h_alloc_slot sc req st pb sb))
    rfl rfl rfl rfl rfl

private theorem libc_malloc_impl_slotted_zero_id_one_ok_at {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (fastSmall : Bool)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall))
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat)
    (hsp_need : 896 ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  rw [hpl.sym_libc_malloc_impl]
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hctx (Entails.trans (by unfold MallocngCoreCodeRodataCtx MallocngLibcAuxvCtx; sep_frame)
      need_locks_zero_of_libcCtx)
  have hLower := slottedEnvCtx_lower hpl deps hctx fastSmall h_alloc_slot
  have hthr_le_max : Pure.MMAP_THRESHOLD ≤ Pure.MAX_MALLOC_REQ := by decide
  let spec0 := mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall
  refine abiCallOk_of_ctx_in_pre ?_
  let v4Post : MachineRegs → List Val → SepProp := fun rb0 rets =>
    match rets with
    | [.int .w64 ptr] =>
      let req := rb0.x0.toNat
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
    | _ => ⌜False⌝
  refine abiCallOk_of_v4_noTpidrWith_rb (post := v4Post) (by change 896 ≤ stackNeed; exact hsp_need)
    (fun _ _ _ => Entails.rfl)
    hLower
    fun rb0 ab _hab => ?_
  dsimp only [spec0, mallocImplSlottedOpenIdZeroSpecAt, mallocImplSlottedOpenIdSpecAt,
    allocaRes, wpFnTerm]
  have halloca_emp : allocaResAux 0 mallocImplV4L2.allocas ab = emp := rfl
  simp only [halloca_emp, sepConj_emp, emp_sepConj]
  have hbx0 : BitVec.ofNat 64 rb0.x0.toNat = rb0.x0 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hargs_eq : readCallConvArgs cc1_1 rb0 = [.int .w64 (BitVec.ofNat 64 rb0.x0.toNat)] := by
    rw [hbx0]; rfl
  have hpost_eq : (fun rets => |==> v4Post rb0 rets) =
      slottedZeroIdPost vg γ pl st retiredIds rb0.x0.toNat physBudget slotsBudget fastSmall := rfl
  rw [hargs_eq, hpost_eq]
  have hrun : ∀ (hreq_lo : 1 ≤ rb0.x0.toNat) (hreq_lt : rb0.x0.toNat < Pure.MMAP_THRESHOLD)
      (hinv : Pure.MallocngStateInv st)
      (hmode_pre :
        if fastSmall then
          ∀ sc', SlottedSizeClassChoice rb0.x0.toNat sc' →
            AllocSlotFastSmallPre sc' rb0.x0.toNat st physBudget slotsBudget
        else
          Pure.mallocPhysCost rb0.x0.toNat ≤ physBudget ∧ Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsBudget ∧
            metaShiftGuardAt vg st 25)
      (hphys_cap : 4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg),
      (ctx ∗ mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget) ⊢
      miWp (slottedEnvCtx vg pl fastSmall) { tlsBase := 0#64 } ab
        (slottedZeroIdPost vg γ pl st retiredIds rb0.x0.toNat physBudget slotsBudget fastSmall)
        (slottedZeroIdPost vg γ pl st retiredIds rb0.x0.toNat physBudget slotsBudget fastSmall)
        (fun o _ => onExit o) 0 [.int .w64 (BitVec.ofNat 64 rb0.x0.toNat)] := by
    intro hreq_lo hreq_lt hinv hmode_pre hphys_cap
    refine step_prologue_blk0 hreq_lo (Nat.le_trans (Nat.le_of_lt hreq_lt) hthr_le_max)
      (fun hge => absurd hreq_lt (Nat.not_lt.mpr hge)) fun _ => ?_
    refine step_sizeToClass_blk2 (slottedEnvCtx_ok vg pl fastSmall) hdeb_ro hsc_ro hreq_lo hreq_lt ?_
    refine Entails.trans (by rw [slottedGhostGlobalsSep_eq]; unfold mmapOpenHeapSepAt; sep_perm)
      (step_slotted_blk6 hpl hsc_ro hdeb_ro hnl0 hinv hreq_lo hreq_lt hmode_pre hphys_cap)
  cases fastSmall
  · dsimp only
    refine Entails.trans (Q := ⌜1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧
        Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ physBudget ∧
        Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsBudget ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg ∧ metaShiftGuardAt vg st 25⌝ ∗
        (ctx ∗ mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hreq_lo, hreq_lt, hinv, hpc, hsc, hcap, hmg⟩ =>
      hrun hreq_lo hreq_lt hinv ⟨hpc, hsc, hmg⟩ hcap
  · dsimp only
    refine Entails.trans (Q := ⌜1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧
        Pure.MallocngStateInv st ∧
        (∀ sc, SlottedSizeClassChoice rb0.x0.toNat sc →
          AllocSlotFastSmallPre sc rb0.x0.toNat st physBudget slotsBudget) ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg⌝ ∗
        (ctx ∗ mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hreq_lo, hreq_lt, hinv, hfast, hcap⟩ =>
      hrun hreq_lo hreq_lt hinv hfast hcap

/-- Extract persistent `tpidrOwn .discarded tp` from `MallocngHeapPAt vg P γ pl pa sa` via `ErrnoOwn`. -/
theorem mallocngHeapPAt_dup_tpidr (vg : VaGranularity) (P : HeapStatePred)
    (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeapPAt vg P γ pl pa sa ⊢
      ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ MallocngHeapPAt vg P γ pl pa sa := by
  unfold MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe => sepExists_elim fun se =>
    sepExists_elim fun retiredIds => ?_
  refine Entails.trans (Q := ErrnoOwn ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun tp => ?_
  rw [sepConj_assoc]
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe)
  refine Entails.trans ?_ (sepExists_intro _ se)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  sep_perm

/-- Extract persistent `tpidrOwn .discarded tp` from `MallocngHeapAt vg γ pl pa sa` via `ErrnoOwn`. -/
theorem mallocngHeapAt_dup_tpidr (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeapAt vg γ pl pa sa ⊢
      ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ MallocngHeapAt vg γ pl pa sa := by
  rw [← MallocngHeapPAt_true_eq]
  exact mallocngHeapPAt_dup_tpidr vg (fun _ _ _ _ _ => True) γ pl pa sa

/-- ProofLib V4 1-insn `jump26` wrapper proof for `malloc` -> `__libc_malloc_impl` via
    `malloc_lower_l2_noTpidr`. -/
theorem malloc_wrap_v4_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {spec : AbiSpec} (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl)
    (hPreSplit : ∀ rb : MachineRegs, spec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ spec.pre rb)
    (hPreArg : ∀ rb : MachineRegs, spec.pre { x0 := rb.x0 } ⊢ spec.pre rb)
    (hPreArg' : ∀ rb : MachineRegs, spec.pre rb ⊢ spec.pre { x0 := rb.x0 })
    (hPostArg : ∀ rb rb' : MachineRegs, spec.post rb rb' ⊢ spec.post { x0 := rb.x0 } { x0 := rb'.x0 })
    (hPostArg' : ∀ rb rb' : MachineRegs, spec.post { x0 := rb.x0 } { x0 := rb'.x0 } ⊢ spec.post rb rb')
    (hok : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx spec) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx spec := by
  let _ := hPreSplit
  rw [hpl.sym_malloc]
  let wrapV4Spec : V4CallSpec SepProp := {
    cc := mwCcLibcMallocImpl
    pre := fun args => match args with | [.int .w64 x0] => spec.pre { x0 := x0 } | _ => ⌜False⌝
    post := fun args rets =>
      match args, rets with
      | [.int .w64 x0], [.int .w64 r0] => spec.post { x0 := x0 } { x0 := r0 }
      | _, _ => ⌜False⌝ }
  let wrapEnvCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun sym cc s => sym = mwSymLibcMallocImpl ∧ cc = mwCcLibcMallocImpl ∧ s = wrapV4Spec
    callsInd := fun _ _ _ => False }
  have hLower := malloc_lower_l2_noTpidr onExit pl ctx wrapEnvCtx spec.stackNeed hpl hcode_wrap (by
    intro s hs; rcases hs with ⟨_, _, rfl⟩
    exact fnSpecAt_of_abiCallOk_v4_cc (cc := cc1_1) (stackNeed := spec.stackNeed)
      (callConvToCallSig?_cc1_1 spec.stackNeed) rfl (Nat.le_refl _)
      (fun rb => hPreArg rb) (fun rb rb' => hPostArg rb rb') hok)
  let v4Post : MachineRegs → List Val → SepProp := fun rb0 rets =>
    match rets with
    | [.int .w64 r0] => spec.post { x0 := rb0.x0 } { x0 := r0 }
    | _ => ⌜False⌝
  refine abiCallOk_of_v4_noTpidrWith_rb (cc := cc1_1) (post := v4Post) (Nat.le_refl spec.stackNeed)
    (fun rb rb' _ => by dsimp only [v4Post, readCallConvRets, cc1_1]; exact hPostArg' rb rb')
    hLower fun rb0 ab _hab => ?_
  dsimp only [allocaRes, wpFnTerm]
  have halloca_emp : allocaResAux 0 mallocWrapV4L2.allocas ab = emp := rfl
  simp only [halloca_emp, sepConj_emp, emp_sepConj]
  wp_erased_enter_l2
  dsimp only [readCallConvArgs, cc1_1, List.reverse, List.reverseAux]
  apply ErasedSteps.wpOps_nil_erased
  refine Entails.trans (Q := wrapV4Spec.pre (envGetList [.int .w64 rb0.x0] [0]) ∗ emp)
    (by
      dsimp only [envGetList, List.map, mi_envGet_zero, wrapV4Spec]
      rw [sepConj_emp]; exact hPreArg' rb0) ?_
  refine ErasedSteps.wpTerm_tailCall_erased _ _ _ _ _ _ _ _ _ wrapV4Spec emp ⟨rfl, rfl, rfl⟩ fun rets => ?_
  dsimp only [envGetList, List.map, mi_envGet_zero, wrapV4Spec, v4Post]
  simp only [emp_sepConj]
  rcases rets with _ | ⟨r0, _ | _⟩
  · exact bupd_intro _
  · cases r0 with
    | int w v => cases w <;> exact bupd_intro _
    | _ => exact bupd_intro _
  · cases r0 with
    | int w _ => cases w <;> exact bupd_intro _
    | _ => exact bupd_intro _

/-- Zero-tracking ID-exposing symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on
    `1 ≤ req < MMAP_THRESHOLD` at `vg`. -/
theorem libc_malloc_impl_slotted_zero_id_open_with_slot_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (h_alloc_slot_fast : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget true))
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastSmall : Bool := false)
    (hsp_need : 896 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  cases fastSmall
  · exact libc_malloc_impl_slotted_zero_id_one_ok_at hpl deps hctx false h_alloc_slot
      st retiredIds physBudget slotsBudget stackNeed hsp_need
  · exact libc_malloc_impl_slotted_zero_id_one_ok_at hpl deps hctx true h_alloc_slot_fast
      st retiredIds physBudget slotsBudget stackNeed hsp_need

/-- ID-exposing symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on `1 ≤ req < MMAP_THRESHOLD` at `vg`. -/
theorem libc_malloc_impl_slotted_id_open_with_slot_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (h_alloc_slot_fast : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget true))
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastSmall : Bool := false)
    (hsp_need : 896 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  exact Reaches.bupd_post
    (Reaches.mono_post
      (slottedOpenIdZeroRetPostAt_to_id vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall)
      (libc_malloc_impl_slotted_zero_id_open_with_slot_ok_at hpl deps hctx
        h_alloc_slot h_alloc_slot_fast st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need
        rb0 stackNeed hsp0 (Nat.le_refl _)))

/-- Open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on `1 ≤ req < MMAP_THRESHOLD` at `vg`. -/
theorem libc_malloc_impl_slotted_open_with_slot_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (fastSmall : Bool)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall))
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880)
    (hsp_need : 896 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  refine AbiCallOk.conseq
    (spec := mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (mallocImplSlottedOpenIdSpecAt_post_to_open vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) ?_
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  exact Reaches.bupd_post
    (Reaches.mono_post
      (slottedOpenIdZeroRetPostAt_to_id vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall)
      (libc_malloc_impl_slotted_zero_id_one_ok_at hpl deps hctx fastSmall h_alloc_slot
        st retiredIds physBudget slotsBudget stackNeed hsp_need
        rb0 stackNeed hsp0 (Nat.le_refl _)))

theorem libc_malloc_impl_swiss_slotted_open_with_slot_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot_fast : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget true))
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880)
    (hsp_need : 896 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed true) :=
  libc_malloc_impl_slotted_open_with_slot_ok_at hpl deps hctx true h_alloc_slot_fast st retiredIds
    physBudget slotsBudget stackNeed hsp_need

/-- Fold `mmapOpenHeapSepAt vg γ pl st retiredIds (pa + pe) (sa + se)` into `MallocngHeapPAt vg Q`. -/
theorem mmapOpenHeapSepAt_to_heapPAt {vg : VaGranularity} {Q : HeapStatePred} {γ : GName}
    {pl : LinkPlacement} {st : Pure.MallocngState} {retiredIds : List Nat} {pa pe sa se : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      pa + pe ≤ maxHeapPhysInit vg)
    (hQ : Q st pa pe sa se) :
    mmapOpenHeapSepAt vg γ pl st retiredIds (pa + pe) (sa + se) ⊢
      MallocngHeapPAt vg Q γ pl pa sa := by
  unfold mmapOpenHeapSepAt allocMetaStateSepAt MallocngHeapPAt
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe)
  refine Entails.trans ?_ (sepExists_intro _ se)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  exact pure_sepConj_intro_left ⟨hinv, hcap, hQ⟩ (by sep_frame)

/-- `AbiSpec` for `malloc(req)` / `__libc_malloc_impl(req)` stepping `heapIn → heapOut` at `vg`. -/
@[expose] def mallocNonOomStepSpecAt (vg : VaGranularity) (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocNonOomSpecAt vg heapIn block physAvail slotsAvail stackNeed).pre
  post := (mallocNonOomSpecAt vg heapOut block physAvail slotsAvail stackNeed).post

/-- Symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` stepping
    `MallocngHeapPAt vg P → MallocngHeapPAt vg Q` (`fastSmall = false`, `fastOnly = false`). -/
theorem libc_malloc_impl_pq_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (req : Nat) (st : Pure.MallocngState) (pe se : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail 4880) := by
  have hmax_le : maxMallocReqAt vg ≤ Pure.MAX_MALLOC_REQ := by cases vg <;> decide
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocNonOomStepSpecAt, mallocNonOomSpecAt, mallocNonOomSpec]
  refine Reaches.assert_pure
    (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ maxMallocReqAt vg ∧
      Pure.mallocPhysCost rb0.x0.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsAvail)
    (by sep_frame) fun ⟨hreq1, hreq_hi, hpcost, hscost⟩ => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hm25 : metaShiftGuardAt vg st 25 := hmeta_guard st pe se hinv hcap hP
  by_cases hlt : rb0.x0.toNat < Pure.MMAP_THRESHOLD
  · have hopen := libc_malloc_impl_slotted_open_with_slot_ok_at (γ := γ) hpl deps hctx false h_alloc_slot
      st retiredIds (physAvail + pe) (slotsAvail + se) 4880 (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplSlottedOpenSpecAt, mallocImplSlottedOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      have hp_in : 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ physAvail + pe ∧
          Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsAvail + se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            (physAvail + pe) ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 25 :=
        ⟨hreq1, hlt, hinv, by omega, by omega, by omega, hm25⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplSlottedOpenSpecAt]
      refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have ⟨hinv'', hcap'', _, _, sc, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
      have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
      have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost hreq1 hlt hsc48 hchoice.to_or
      have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc rb0.x0.toNat hlt
      let pa' := physAvail - Pure.mallocPhysCost rb0.x0.toNat
      let sa' := slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat
      have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
      have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
      have hQ'' := hslot st st'' pe se rb0.x0.toNat physRem slotsRem hreq1 hlt
        hpcost hscost hinv hcap hP hstep
      have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt vg Q γ pl pa' sa' := by
        rw [← hp_eq, ← hs_eq]
        exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)
  · have hge : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat := Nat.le_of_not_lt hlt
    have hopen := libc_malloc_impl_mmap_core_open_ok_at (γ := γ) hpl deps hctx st retiredIds
      (physAvail + pe) (slotsAvail + se) 4880 false (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplMmapOpenSpecAt, mallocImplMmapOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      have hslot_le := maxMallocReqAt_le_mmapSlot vg
      have hreq_b : rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg (slotsAvail + se) :=
        le_maxMmapSlotReqAtBudget_of_guard (by omega)
          (hva_guard rb0.x0.toNat st pe se hge hreq_hi hpcost hscost hinv hcap hP)
      have hp_in : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat ∧
          rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg (slotsAvail + se) ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ physAvail + pe ∧
          Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsAvail + se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            (physAvail + pe) ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 0 :=
        ⟨hge, hreq_b, hinv, by omega, by omega, by omega, metaShiftGuardAt_mono hm25 (by omega)⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplMmapOpenSpecAt]
      refine sepExists_elim fun st' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have hout := Mmap63OpenStepAt.slot_outcome hstep
      have ⟨hinv', hcap', _⟩ := hstep
      have hcost_p : Pure.mallocPhysCost rb0.x0.toNat = Arm64.pageAlignUp (rb0.x0.toNat + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost rb0.x0.toNat = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hsc_le10 : vmaTokenSlotCost vg (Arm64.pageAlignUp (rb0.x0.toNat + 20)) ≤ 10 :=
        vmaTokenSlotCost_le_ten vg (Arm64.pageAlignUp (rb0.x0.toNat + 20))
      have hrem_le : physAvail - Pure.mallocPhysCost rb0.x0.toNat ≤ physRem ∧
          slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsRem := by
        rcases hout with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hpb_lo, _, hsb_lo, _⟩ <;> omega
      let pa' := physAvail - Pure.mallocPhysCost rb0.x0.toNat
      let sa' := slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat
      have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
      have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
      have hQ' := hmmap st st' newG pe se rb0.x0.toNat physRem slotsRem hge hreq_hi
        hpcost hscost hinv hcap hP hstep
      have hfold : mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt vg Q γ pl pa' sa' := by
        rw [← hp_eq, ← hs_eq]
        exact mmapOpenHeapSepAt_to_heapPAt hinv' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap') hQ'
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

/-- Symbol-level `malloc(req)` stepping `MallocngHeapPAt vg P → MallocngHeapPAt vg Q`. -/
theorem malloc_pq_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (req : Nat) (st : Pure.MallocngState) (pe se : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail 4880) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  exact malloc_wrap_v4_ok hpl hcode_wrap
    (fun rb => by
      dsimp only [mallocNonOomStepSpecAt, mallocNonOomSpecAt, mallocNonOomSpec]
      refine Entails.trans (sepConj_mono_right _ (mallocngHeapPAt_dup_tpidr vg P γ pl physAvail slotsAvail)) ?_
      rw [sepExists_sepConj_right]; exact sepExists_mono fun _ => by sep_perm)
    (fun _ => Entails.rfl) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (libc_malloc_impl_pq_with_slot_sym_ok_at hpl deps hctx h_alloc_slot physAvail slotsAvail hslot hmmap hmeta_guard hva_guard)

/-- Symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` at `vg : VaGranularity` (`mallocNonOomSpecAt`). -/
theorem libc_malloc_impl_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (req : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail 4880) := by
  have h0 := libc_malloc_impl_pq_with_slot_sym_ok_at (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True)
    (γ := γ) hpl deps hctx h_alloc_slot physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
    (fun req _ _ _ hge hhi hpc hsc _ _ _ =>
      largeVaReserveGuardAt_mono (hva_guard req hge hhi hpc hsc) (Nat.le_refl _) (Nat.le_add_right _ _))
  rw [MallocngHeapPAt_true_fn_eq vg γ pl] at h0
  exact h0

/-- Symbol-level `AbiCallOk` for `malloc(req)` at `vg : VaGranularity` (`mallocNonOomSpecAt`). -/
theorem malloc_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (req : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail 4880) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  exact malloc_wrap_v4_ok hpl hcode_wrap
    (fun rb => by
      dsimp only [mallocNonOomSpecAt, mallocNonOomSpec]
      refine Entails.trans (sepConj_mono_right _ (mallocngHeapAt_dup_tpidr vg γ pl physAvail slotsAvail)) ?_
      rw [sepExists_sepConj_right]; exact sepExists_mono fun _ => by sep_perm)
    (fun _ => Entails.rfl) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (libc_malloc_impl_with_slot_sym_ok_at hpl deps hctx h_alloc_slot physAvail slotsAvail hmeta_guard hva_guard)

/-- Amortized open-pool `malloc(req)` `AbiSpec` stepping `heapIn → heapOut` at `pa = 0, sa = 0`
    under caller request predicate `reqCond req`. -/
@[expose] def mallocOpenPoolStepSpecAt (vg : VaGranularity) (reqCond : Nat → Prop)
    (heapIn heapOut : SepProp) (block : BitVec 64 → Nat → SepProp) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜1 ≤ req ∧ req ≤ maxMallocReqAt vg ∧ reqCond req⌝ ∗ heapIn
  post := fun rb rb' =>
    let req := rb.x0.toNat; let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗ heapOut

/-- Amortized open-pool `__libc_malloc_impl(req)` contract (`pa = 0, sa = 0`, `fastSmall = false`,
    `fastOnly = false`) stepping `MallocngHeapPAt vg P γ pl 0 0 → MallocngHeapPAt vg Q γ pl 0 0`
    whenever `P` implies sufficient `(pe, se)` headroom for `req`. -/
theorem libc_malloc_impl_open_pool_step_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {reqCond : Nat → Prop}
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (hbudget : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      1 ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st → P st 0 pe 0 se →
      Pure.mallocPhysCost req ≤ pe ∧ Pure.mallocSlotsCost req ≤ se)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      SlottedOpenStepAt vg false req pe se st st'' physRem slotsRem →
      Q st'' 0 physRem 0 slotsRem)
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      Mmap63OpenStepAt vg false req pe se st st' newG physRem slotsRem →
      Q st' 0 physRem 0 slotsRem)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      1 ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) se := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocOpenPoolStepSpecAt vg reqCond (MallocngHeapPAt vg P γ pl 0 0)
        (MallocngHeapPAt vg Q γ pl 0 0) (MallocngBlock γ) 4880) := by
  have hmax_le : maxMallocReqAt vg ≤ Pure.MAX_MALLOC_REQ := by cases vg <;> decide
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocOpenPoolStepSpecAt]
  refine Reaches.assert_pure
    (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ maxMallocReqAt vg ∧ reqCond rb0.x0.toNat)
    (by sep_frame) fun ⟨hreq1, hreq_hi, hrc⟩ => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        0 + pe ≤ maxHeapPhysInit vg ∧ P st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap0, hP⟩ => ?_
  have ⟨hpcost, hscost⟩ := hbudget st pe se rb0.x0.toNat hreq1 hreq_hi hrc hinv hP
  have hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      pe ≤ maxHeapPhysInit vg := by omega
  have hm25 : metaShiftGuardAt vg st 25 :=
    hmeta_guard st pe se rb0.x0.toNat hreq1 hreq_hi hrc hinv hcap hP
  by_cases hlt : rb0.x0.toNat < Pure.MMAP_THRESHOLD
  · have hopen := libc_malloc_impl_slotted_open_with_slot_ok_at (γ := γ) hpl deps hctx false h_alloc_slot
      st retiredIds pe se 4880 (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplSlottedOpenSpecAt, mallocImplSlottedOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hp_in : 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ pe ∧
          Pure.mallocSlotsCost rb0.x0.toNat ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 25 :=
        ⟨hreq1, hlt, hinv, hpcost, hscost, hcap, hm25⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplSlottedOpenSpecAt]
      refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have hQ'' := hslot st st'' pe se rb0.x0.toNat physRem slotsRem hreq1 hlt hrc hinv hcap hP hstep
      have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt vg Q γ pl 0 0 := by
        simpa only [Nat.zero_add] using
          mmapOpenHeapSepAt_to_heapPAt (pa := 0) (pe := physRem) (sa := 0) (se := slotsRem)
            hstep.1 (by simpa only [Nat.add_zero] using hstep.2.1) hQ''
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)
  · have hge : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat := Nat.le_of_not_lt hlt
    have hopen := libc_malloc_impl_mmap_core_open_ok_at (γ := γ) hpl deps hctx st retiredIds
      pe se 4880 false (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplMmapOpenSpecAt, mallocImplMmapOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hslot_le := maxMallocReqAt_le_mmapSlot vg
      have hreq_b : rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg se :=
        le_maxMmapSlotReqAtBudget_of_guard (by omega)
          (hva_guard st pe se rb0.x0.toNat hge hreq_hi hrc hinv hcap hP)
      have hp_in : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg se ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ pe ∧
          Pure.mallocSlotsCost rb0.x0.toNat ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 0 :=
        ⟨hge, hreq_b, hinv, hpcost, hscost, hcap, metaShiftGuardAt_mono hm25 (by omega)⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplMmapOpenSpecAt]
      refine sepExists_elim fun st' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have hQ' := hmmap st st' newG pe se rb0.x0.toNat physRem slotsRem hge hreq_hi hrc hinv hcap hP hstep
      have hfold : mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt vg Q γ pl 0 0 := by
        simpa only [Nat.zero_add] using
          mmapOpenHeapSepAt_to_heapPAt (pa := 0) (pe := physRem) (sa := 0) (se := slotsRem)
            hstep.1 (by simpa only [Nat.add_zero] using hstep.2.1) hQ'
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

/-- Amortized open-pool `malloc(req)` contract (`pa = 0, sa = 0`, `fastSmall = false`, `fastOnly = false`)
    stepping `MallocngHeapPAt vg P γ pl 0 0 → MallocngHeapPAt vg Q γ pl 0 0`. -/
theorem malloc_open_pool_step_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {reqCond : Nat → Prop}
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (hbudget : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      1 ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st → P st 0 pe 0 se →
      Pure.mallocPhysCost req ≤ pe ∧ Pure.mallocSlotsCost req ≤ se)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      SlottedOpenStepAt vg false req pe se st st'' physRem slotsRem →
      Q st'' 0 physRem 0 slotsRem)
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      Mmap63OpenStepAt vg false req pe se st st' newG physRem slotsRem →
      Q st' 0 physRem 0 slotsRem)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      1 ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) se := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocOpenPoolStepSpecAt vg reqCond (MallocngHeapPAt vg P γ pl 0 0)
        (MallocngHeapPAt vg Q γ pl 0 0) (MallocngBlock γ) 4880) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  exact malloc_wrap_v4_ok hpl hcode_wrap
    (fun rb => by
      dsimp only [mallocOpenPoolStepSpecAt]
      refine Entails.trans (sepConj_mono_right _ (mallocngHeapPAt_dup_tpidr vg P γ pl 0 0)) ?_
      rw [sepExists_sepConj_right]; exact sepExists_mono fun _ => by sep_perm)
    (fun _ => Entails.rfl) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (libc_malloc_impl_open_pool_step_with_slot_sym_ok_at hpl deps hctx h_alloc_slot hbudget hslot hmmap hmeta_guard hva_guard)

end VerifiedLibraries.Mallocng

end

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocSlotActivateBase
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Slot Activation & Page-Cross `active_idx` Bump in `alloc_slot` (`AllocSlotActivate`)

ProofLib V4 verification of `alloc_slot` cut-points `0xa8 .. 0x1bc` (`blk 10 .. 21`)
matching `hcont_a8` of `allocSlot_dequeue_v4` and connecting to `step_llsc_v4`:
1. `step_bump_v4` (`blk 18 -> 20 <-> 19 -> 21 -> 14`): page-cross `active_idx` bump loop
   (`Pure.bumpActiveIdx_mask_ne_zero` with `.rodata` `malloc_size_classes` load),
2. `step_activate_c8_v4` (`blk 11 -> 14 | 12 -> 18 | 13 -> 14`) and `allocSlot_activate_v4`
   (`blk 10 -> 16 -> 17 -> 11 | 11`): `freed_mask` full-group / active-mask check and
   circular-ring rotation.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-! ## 1. Pure Bitfield & Page-Cross Loop Helpers -/

private theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  bv_omega

private theorem sizeClassUnits_lsl4_eq {sc : Nat} (hsc : sc < 48) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) <<< 4 =
      BitVec.ofNat 32 (Pure.sizeClassStride sc) := by
  have hfin : ∀ s : Fin 48,
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits s.val))) <<< 4 =
        BitVec.ofNat 32 (Pure.sizeClassStride s.val) := by decide
  exact hfin ⟨sc, hsc⟩

private theorem sizeClass_off_lsl1 {sc : Nat} (hsc : sc < 48) :
    (BitVec.ofNat 64 sc) <<< 1 = BitVec.ofNat 64 (2 * sc) := by
  have hfin : ∀ s : Fin 48, (BitVec.ofNat 64 s.val) <<< 1 = BitVec.ofNat 64 (2 * s.val) := by decide
  exact hfin ⟨sc, hsc⟩

private theorem bv32_sle_flag_equiv (a b : BitVec 32) :
    (!(!(a - b == 0#32) && !((a - b).slt 0#32 != evalOvfPred .subS .w32 a b))) =
      a.sle b := by
  have hmsb : (a - b).slt 0#32 = (a - b).msb := by
    rw [BitVec.msb_eq_toInt]
    change decide ((a - b).toInt < (0#32 : BitVec 32).toInt) = decide ((a - b).toInt < 0); rfl
  rw [hmsb, evalCmp_slt_of_flags .w32 a b]
  change (!(!(a - b == 0#32) && !a.slt b)) = a.sle b
  have heq : (a - b == 0#32) = decide (a.toInt = b.toInt) := by
    by_cases h : a.toInt = b.toInt
    · have : a = b := BitVec.eq_of_toInt_eq h; subst this; simp [BitVec.sub_self]
    · have hne : a - b ≠ 0#32 := fun h0 => h (congrArg BitVec.toInt (by bv_omega : a = b))
      simp [h, beq_eq_false_iff_ne.mpr hne]
  have hslt : a.slt b = decide (a.toInt < b.toInt) := rfl
  have hsle : a.sle b = decide (a.toInt ≤ b.toInt) := rfl
  rw [heq, hslt, hsle]
  by_cases h1 : a.toInt = b.toInt <;> by_cases h2 : a.toInt < b.toInt <;>
    by_cases h3 : a.toInt ≤ b.toInt <;> simp_all <;> omega

private theorem insertBits5_mask_eq {b : BitVec 8} {na : Nat} (hna : na < 32) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (bvInsertBits 0 5 (BitVec.truncate 32 (BitVec.zeroExtend 64 b))
          (BitVec.ofNat 32 na))) &&&
      0x1f#8 = BitVec.ofNat 8 (na % 32) := by
  have hfin : ∀ (hi lo : Fin 16) (n : Fin 32),
      let b0 : BitVec 8 := BitVec.ofNat 8 (16 * hi.val + lo.val)
      BitVec.truncate 8
        (BitVec.zeroExtend 64
          (bvInsertBits 0 5 (BitVec.truncate 32 (BitVec.zeroExtend 64 b0))
            (BitVec.ofNat 32 n.val))) &&&
        0x1f#8 = BitVec.ofNat 8 (n.val % 32) := by decide
  have hb_eq : BitVec.ofNat 8 (16 * (b.toNat / 16) + b.toNat % 16) = b := by
    apply BitVec.eq_of_toNat_eq
    have := b.isLt
    simp [Nat.mod_eq_of_lt (by omega : 16 * (b.toNat / 16) + b.toNat % 16 < 256)]
    omega
  simpa [hb_eq] using hfin ⟨b.toNat / 16, by have := b.isLt; omega⟩ ⟨b.toNat % 16, by omega⟩ ⟨na, hna⟩

private theorem bump_clamp_v4 {lo8 : BitVec 8} {lastIdx c' : Nat}
    (hlo8 : lo8.zeroExtend 64 &&& 0x1f#64 = BitVec.ofNat 64 lastIdx)
    (hlast : lastIdx < 32) (hc_lo : 2 ≤ c') (hc_hi : c' < 256) :
    let w0 := (BitVec.truncate 32 (lo8.zeroExtend 64) &&& 0x1f#32) + 1#32
    let w3 := BitVec.ofNat 32 c'
    (if w0.sle w3 = true then w0 else w3) - 1#32 =
      BitVec.ofNat 32 (Nat.min lastIdx (c' - 1)) := by
  have hlo8_tr : lo8 &&& 0x1f#8 = BitVec.ofNat 8 lastIdx := by
    have h := congrArg (BitVec.truncate 8) hlo8
    simpa using h
  have hw0 : BitVec.truncate 32 (lo8.zeroExtend 64) &&& 0x1f#32 = BitVec.ofNat 32 lastIdx := by
    have hfin : ∀ (hi lo : Fin 16) (l : Fin 32),
        let b : BitVec 8 := BitVec.ofNat 8 (16 * hi.val + lo.val)
        decide (b &&& 0x1f#8 = BitVec.ofNat 8 l.val →
          BitVec.truncate 32 (b.zeroExtend 64) &&& 0x1f#32 = BitVec.ofNat 32 l.val) = true := by decide
    have hb_split : BitVec.ofNat 8 (16 * (lo8.toNat / 16) + lo8.toNat % 16) = lo8 := by
      apply BitVec.eq_of_toNat_eq
      have := lo8.isLt
      simp [Nat.mod_eq_of_lt (by omega : 16 * (lo8.toNat / 16) + lo8.toNat % 16 < 256)]
      omega
    have h := of_decide_eq_true (hfin ⟨lo8.toNat / 16, by have := lo8.isLt; omega⟩
      ⟨lo8.toNat % 16, by omega⟩ ⟨lastIdx, hlast⟩)
    rw [hb_split] at h
    exact h hlo8_tr
  dsimp only
  rw [hw0]
  have hc_split : 16 * (c' / 16) + c' % 16 = c' := by omega
  have hfin : ∀ (l : Fin 32) (hi lo : Fin 16),
      let c := 16 * hi.val + lo.val
      let w0 := BitVec.ofNat 32 l.val + 1#32
      let w3 := BitVec.ofNat 32 c
      decide (2 ≤ c →
        (if w0.sle w3 = true then w0 else w3) - 1#32 =
          BitVec.ofNat 32 (Nat.min l.val (c - 1))) = true := by decide
  have h := of_decide_eq_true (hfin ⟨lastIdx, hlast⟩ ⟨c' / 16, by omega⟩ ⟨c' % 16, by omega⟩)
  rw [hc_split] at h
  exact h hc_lo

private theorem shift2_eq_of_lt32 {na : Nat} (hna : na < 32) :
    2#32 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 na)).toNat % 32) =
      2#32 <<< BitVec.ofNat 32 na := by
  have hfin : ∀ k : Fin 32,
      2#32 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toNat % 32) =
      2#32 <<< BitVec.ofNat 32 k.val := by decide
  exact hfin ⟨na, hna⟩

private theorem activeByte_trunc32_and31 {ab : BitVec 8} {na : Nat}
    (hna : na < 32) (hab : ab &&& 0x1f#8 = BitVec.ofNat 8 (na % 32)) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (ab.zeroExtend 64) &&& 0x1f#32) =
      BitVec.ofNat 64 na := by
  rw [Nat.mod_eq_of_lt hna] at hab
  have hfin : ∀ (hi lo : Fin 16) (n : Fin 32),
      let b : BitVec 8 := BitVec.ofNat 8 (16 * hi.val + lo.val)
      decide (b &&& 0x1f#8 = BitVec.ofNat 8 n.val →
        BitVec.zeroExtend 64 (BitVec.truncate 32 (b.zeroExtend 64) &&& 0x1f#32) =
          BitVec.ofNat 64 n.val) = true := by decide
  have hb_split : BitVec.ofNat 8 (16 * (ab.toNat / 16) + ab.toNat % 16) = ab := by
    apply BitVec.eq_of_toNat_eq
    have := ab.isLt
    simp [Nat.mod_eq_of_lt (by omega : 16 * (ab.toNat / 16) + ab.toNat % 16 < 256)]
    omega
  have h := of_decide_eq_true (hfin ⟨ab.toNat / 16, by have := ab.isLt; omega⟩
    ⟨ab.toNat % 16, by omega⟩ ⟨na, hna⟩)
  rw [hb_split] at h
  exact h hab

/-! ## 2. Page-Cross `active_idx` Bump (`blk 18 -> 20 <-> 19 -> 21 -> 14`) -/

/-- Frame-polymorphic V4 stepper for the page-cross loop `blk 20 <-> blk 19 -> blk 21`. -/
private theorem step_bump_loop_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {mAddr gAddr x21 x22 x23 x25 : BitVec 64} {stride : BitVec 32} {F : SepProp} :
    ∀ (fuel c : Nat) (w1 : BitVec 32),
      c + fuel < 2 ^ 32 →
      bumpExitsAux stride fuel w1 = true →
      (∀ c' : Nat, c ≤ c' → c' ≤ c + fuel →
        F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 21
          [.int .w64 ((BitVec.ofNat 32 c').zeroExtend 64), .int .w64 mAddr, .int .w64 gAddr,
            .int .w64 x21, .int .w64 x22, .int .w64 x23, .int .w64 x25]) →
      F ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 20
        [.int .w64 (w1.zeroExtend 64), .int .w64 ((BitVec.ofNat 32 c).zeroExtend 64),
          .int .w64 mAddr, .int .w64 gAddr, .int .w64 (stride.zeroExtend 64),
          .int .w64 x21, .int .w64 x22, .int .w64 x23, .int .w64 x25] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hexit _; simp [bumpExitsAux] at hexit
  | succ n ih =>
    intro c w1 hcf hexit hcont
    unfold bumpExitsAux at hexit; dsimp only at hexit
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    simp only [trunc32_zext64]
    rw [bv32_sle_flag_equiv]
    cases hsle : ((stride + w1 - 1#32) ^^^ w1).sle 0xfff#32
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hcont c (Nat.le_refl c) (by omega)
    · simp only [↓reduceIte]
      rw [hsle] at hexit; simp only [↓reduceIte] at hexit
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      simp only [trunc32_zext64]
      have hc1 : BitVec.ofNat 32 c + 1#32 = BitVec.ofNat 32 (c + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : c < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c + 1 < 2 ^ 32)]
      rw [BitVec.zero_or, hc1]
      exact ih (c + 1) (stride + w1) (by omega) hexit
        fun c' hlo hhi => hcont c' (by omega) (by omega)

/-- Steps `alloc_slot+0x150 .. 0x1bc` (`blk 18 -> 20 <-> 19 -> 21 -> 14`, page-cross
    `active_idx` bump) into `step_llsc_v4`. -/
theorem step_bump_v4 {vg : VaGranularity} {fastSmall : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {sc req : Nat} {st0 st1 : Pure.MallocngState}
    {gPos : Nat} {activeByte : BitVec 8} {rest : List Nat}
    {physBudget slotsBudget fuel : Nat} {x21 x23 x25 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsc_ne0 : sc ≠ 0)
    (hsc : sc < 48)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hgPos : gPos < st1.groups.length)
    (hinv1 : Pure.MallocngStateInv st1)
    (hring : st1.activeRings[sc]? = some ((st1.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (htbl : st1.allocTable = st0.allocTable)
    (hmono : Pure.AllocSlotMetaMono st0 st1)
    (hrel : AllocSlotPreActRel st0 st1)
    (hav0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hact_lt : (st1.groups[gPos]'hgPos).activeIdx < (st1.groups[gPos]'hgPos).lastIdx)
    (_hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st1.groups[gPos]'hgPos).activeIdx % 32))
    (hphys_cap : 4096 * st1.metaAreas.length +
      (st1.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget ≤ maxHeapPhysInit vg) :
    let post := allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab
    (ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
      allocSlotActGroupSepAt vg st1 gPos hgPos activeByte ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab post post onExit 18
        [.int .w64 (BitVec.ofNat 64 (st1.groups[gPos]'hgPos).activeIdx),
          .int .w64 (st1.groups[gPos]'hgPos).metaAddr,
          .int .w64 (st1.groups[gPos]'hgPos).groupAddr,
          .int .w64 x21,
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 x23, .int .w64 x25] := by
  intro post
  obtain ⟨g, hg_def⟩ : ∃ g, st1.groups[gPos]'hgPos = g := ⟨_, rfl⟩
  rw [hg_def]
  have hg_mem : g ∈ st1.groups := hg_def ▸ List.getElem_mem hgPos
  have hwf_g := inv_groups_wf hinv1 g hg_mem
  have hg_sc : g.sc = sc := hg_def ▸ group_sc_of_mem_activeRing hinv1 hgPos hring (by simp)
  have hg_last : g.lastIdx < 32 := hwf_g.2.2.2.2.2.1
  have hg_freeable : g.freeable = true := hwf_g.2.2.2.2.2.2.2.1
  have hg_virgin : ∀ idx, g.activeIdx < idx → idx ≤ g.lastIdx → g.freedMask.getLsbD idx = true :=
    hwf_g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hact_lt' : g.activeIdx < g.lastIdx := hg_def ▸ hact_lt
  have hact_lt31 : g.activeIdx < 31 := by omega
  unfold allocSlotActGroupSepAt
  simp only [hg_def, hg_freeable, hg_sc]
  let flags64 := Pure.packMetaFlags g.lastIdx true sc g.mapPages
  generalize hlo16_eq : BitVec.truncate 16 flags64 = lo16
  have hsplit16 : ptsToU64 (g.metaAddr + 32#64) .full flags64 =
      (ptsToU16 (g.metaAddr + 32#64) .full lo16 ∗
        ptsTo ((g.metaAddr + 32#64) + 2#64) .full ((leBytes64 flags64).drop 2)) := by
    rw [ptsToU64_eq_u16_rest, hlo16_eq]
  rw [hsplit16]
  -- `blk 18`: load `lo16` at `[g.metaAddr + 32]`, load `u16` from `malloc_size_classes[sc]`, jump to `blk 20`
  wp_erased_enter
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  have hubfx_sc : BitVec.zeroExtend 64 lo16 >>> 6 &&& 0x3f#64 = BitVec.ofNat 64 sc := by
    rw [← hlo16_eq]; exact packMetaFlags_lo16_sc hg_last (by omega)
  have hsymSc : arm64V4Arch.symAddr envCtx 11 = pl.atomAddr malloc_size_classesAtomId := hSym.symSc
  rw [hubfx_sc, hsymSc, sizeClass_off_lsl1 hsc]
  have hsc_id : malloc_size_classesAtom.id = malloc_size_classesAtomId := rfl
  have hro_u16 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc))
      .discarded (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) := by
    rw [← hsc_id]; exact Entails.trans hsc_ro (roData_sizeClass_u16 hsc)
  refine ShallowHelpers.wpOps_load_u16_ro_erased hro_u16 rfl ?_
  wp_erased_pure
  wp_erased_term
  let stride32 : BitVec 32 := BitVec.ofNat 32 (Pure.sizeClassStride sc)
  have hw6_eq :
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) <<< 4 =
        stride32 :=
    sizeClassUnits_lsl4_eq hsc
  have hc0_eq : BitVec.truncate 32 (BitVec.ofNat 64 g.activeIdx) + 2#32 =
      BitVec.ofNat 32 (g.activeIdx + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : g.activeIdx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : g.activeIdx + 2 < 2 ^ 32)]
  simp only [trunc32_zext64, hw6_eq, hc0_eq]
  let w1_init : BitVec 32 := BitVec.ofNat 32 (g.activeIdx + 2) * stride32 + 0x10#32
  -- `blk 20 <-> blk 19 -> blk 21` via `step_bump_loop_v4`
  refine step_bump_loop_v4 (mAddr := g.metaAddr) (gAddr := g.groupAddr) (stride := stride32)
    192 (g.activeIdx + 2) w1_init (by omega) (bumpExitsAux_192 hsc_ne0 hsc hact_lt31)
    fun c' hc_lo hc_hi => ?_
  -- Recombine `flags64` as `lo8` + rest for `blk 21`
  generalize hlo8_eq : BitVec.truncate 8 flags64 = lo8
  have hsplit8 : ptsToU64 (g.metaAddr + 32#64) .full flags64 =
      (ptsToU8 (g.metaAddr + 32#64) .full lo8 ∗
        ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags64).drop 1)) := by
    rw [ptsToU64_eq_u8_rest, hlo8_eq]
  have hrecomb :
      (ptsToU16 (g.metaAddr + 32#64) .full lo16 ∗
        ptsTo ((g.metaAddr + 32#64) + 2#64) .full ((leBytes64 flags64).drop 2)) =
      (ptsToU8 (g.metaAddr + 32#64) .full lo8 ∗
        ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags64).drop 1)) := by
    rw [← hsplit16, hsplit8]
  have hpts_ab : ptsTo (g.groupAddr + 8#64) .full [activeByte] =
      ptsToU8 (g.groupAddr + 8#64) .full activeByte := rfl
  refine Entails.trans (by
    have h1 :
        (ptsToU8 (g.metaAddr + 32#64) .full lo8 ∗
          ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags64).drop 1)) =
        (ptsToU16 (g.metaAddr + 32#64) .full lo16 ∗
          ptsTo ((g.metaAddr + 32#64) + 2#64) .full ((leBytes64 flags64).drop 2)) := hrecomb.symm
    have h2 :
        (ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
          ptsToU8 (g.metaAddr + 32#64) .full lo8 ∗
          ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags64).drop 1) ∗
          ptsToU8 (g.groupAddr + 8#64) .full activeByte ∗
          ptsToU64 g.metaAddr .full g.prevMeta ∗
          ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          groupSepActRestAt vg g ∗
          sepList (groupSepAt vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1)) ∗ F) =
        ((ptsToU8 (g.metaAddr + 32#64) .full lo8 ∗
          ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags64).drop 1)) ∗
          ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
          ptsToU8 (g.groupAddr + 8#64) .full activeByte ∗
          ptsToU64 g.metaAddr .full g.prevMeta ∗
          ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          groupSepActRestAt vg g ∗
          sepList (groupSepAt vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1)) ∗ F) := by sep_perm
    rw [h2, h1, hpts_ab]; sep_frame :
    _ ⊢ ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
      ptsToU8 (g.metaAddr + 32#64) .full lo8 ∗
      ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags64).drop 1) ∗
      ptsToU8 (g.groupAddr + 8#64) .full activeByte ∗
      ptsToU64 g.metaAddr .full g.prevMeta ∗
      ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
      groupSepActRestAt vg g ∗
      sepList (groupSepAt vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1)) ∗ F) ?_
  -- `blk 21`: load `lo8` & `activeByte`, clamp `newActive`, insert 5 bits, store `activeByte'`, jump to `blk 14`
  wp_erased_enter
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  simp only [trunc32_zext64]
  have hlo8_bits : lo8.zeroExtend 64 &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx := by
    have ⟨h, _⟩ := packMetaFlags_lo8_bits (mapPages := g.mapPages) hg_last (by omega : sc < 64)
    rw [← hlo8_eq]; exact h
  rw [bv32_sle_flag_equiv]
  have hclamp := bump_clamp_v4 hlo8_bits hg_last (by omega : 2 ≤ c') (by omega : c' < 256)
  dsimp only at hclamp
  rw [hclamp]
  wp_erased_store
  wp_erased_term
  let newActive := Nat.min g.lastIdx (c' - 1)
  have hact_lt_new : g.activeIdx < newActive := Nat.lt_min.mpr ⟨by omega, by omega⟩
  have hnew_le_last : newActive ≤ g.lastIdx := Nat.min_le_left _ _
  have hnew_lt32 : newActive < 32 := by omega
  let activeByte' : BitVec 8 := BitVec.truncate 8
    (BitVec.zeroExtend 64
      (bvInsertBits 0 5 (BitVec.truncate 32 (BitVec.zeroExtend 64 activeByte))
        (BitVec.ofNat 32 newActive)))
  have hab'_mask : activeByte' &&& 0x1f#8 = BitVec.ofNat 8 (newActive % 32) :=
    insertBits5_mask_eq hnew_lt32
  have hne_new : (Pure.fullSlotMask32 newActive &&& (st1.groups[gPos]'hgPos).freedMask) ≠ 0#32 := by
    rw [hg_def]
    exact Pure.bumpActiveIdx_mask_ne_zero hact_lt_new hnew_le_last hg_last hg_virgin
  rw [BitVec.zero_or]
  have hstep := step_llsc_v4 (vg := vg) (fastSmall := fastSmall)
    (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (ctx := ctx) (F := F) (pl := pl) (sc := sc) (req := req)
    (st0 := st0) (st1 := st1) (gPos := gPos) (newActive := newActive)
    (activeByte' := activeByte') (rest := rest)
    (physBudget := physBudget) (slotsBudget := slotsBudget) (fuel := fuel)
    (x21 := x21) (x23 := x23) (x25 := x25)
    hSym hdeb hsc hreq_sc hgPos hinv1 hring hring_lt htbl hmono hrel
    hav0 (by rw [hg_def]; omega) (by rw [hg_def]; exact hnew_le_last) hab'_mask hne_new hphys_cap
  rw [hg_def] at hstep
  refine Entails.trans ?_ hstep
  unfold allocSlotActGroupSepAt
  simp only [hg_def, hg_freeable, hg_sc]
  change _ ⊢ ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
    (ptsToU64 g.metaAddr .full g.prevMeta ∗
      ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
      ptsToU64 (g.metaAddr + 32#64) .full flags64 ∗
      ptsToU8 (g.groupAddr + 8#64) .full activeByte' ∗
      groupSepActRestAt vg g ∗
      sepList (groupSepAt vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) ∗ F
  rw [hsplit8]
  sep_frame

/-! ## 3. Circular-Ring Rotation & `allocSlot_activate_v4` (`blk 10 .. 17`) -/

private theorem wp_extract_actGroup {vg : VaGranularity}
    {P Q : SepProp} {st : Pure.MallocngState} {gPos : Nat} (hgPos : gPos < st.groups.length)
    (h : ∀ ab : BitVec 8,
      ab &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32) →
      (P ∗ allocSlotActGroupSepAt vg st gPos hgPos ab) ⊢ Q) :
    (P ∗ sepList (groupSepAt vg) st.groups) ⊢ Q := by
  let g := st.groups[gPos]'hgPos
  have h1 : sepList (groupSepAt vg) st.groups =
      (∃ₛ ab : BitVec 8,
        ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
        allocSlotActGroupSepAt vg st gPos hgPos ab) := by
    rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_eq_act g]
    unfold allocSlotActGroupSepAt; dsimp only [g]
    have hperm :
        (ptsToU64 g.metaAddr .full g.prevMeta ∗
          ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          (∃ₛ ab : BitVec 8, ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
            ptsTo (g.groupAddr + 8#64) .full [ab]) ∗
          groupSepActRestAt vg g) ∗
          sepList (groupSepAt vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) =
        (∃ₛ ab : BitVec 8, ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (g.groupAddr + 8#64) .full [ab]) ∗
        (ptsToU64 g.metaAddr .full g.prevMeta ∗
          ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          groupSepActRestAt vg g ∗
          sepList (groupSepAt vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by sep_perm
    rw [hperm, sepExists_sepConj_left]
    exact sepExists_congr fun ab => by sep_perm
  rw [h1, sepExists_sepConj_right]
  refine sepExists_elim fun ab => ?_
  have h2 : (P ∗ ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
      allocSlotActGroupSepAt vg st gPos hgPos ab) =
      (⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
        (P ∗ allocSlotActGroupSepAt vg st gPos hgPos ab)) := by sep_perm
  rw [h2]
  exact pure_sepConj_elim_left (h ab)

private theorem entails_reassemble_actGroup {vg : VaGranularity} {st : Pure.MallocngState} {gPos : Nat}
    (hgPos : gPos < st.groups.length) {ab : BitVec 8}
    (hab : ab &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32)) :
    allocSlotActGroupSepAt vg st gPos hgPos ab ⊢ sepList (groupSepAt vg) st.groups := by
  let g := st.groups[gPos]'hgPos
  rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_eq_act g]
  unfold allocSlotActGroupSepAt; dsimp only [g]
  have hex : ptsTo (g.groupAddr + 8#64) .full [ab] ⊢
      (∃ₛ b : BitVec 8, ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
        ptsTo (g.groupAddr + 8#64) .full [b]) :=
    Entails.trans (pure_sepConj_intro_left hab (Entails.refl _))
      (sepExists_intro
        (fun b : BitVec 8 => ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (g.groupAddr + 8#64) .full [b]) ab)
  refine Entails.trans ?_
    (sepConj_mono_left _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ hex))))))))
  sep_frame

/-- Steps `alloc_slot+0xc8 .. 0x104` (`blk 11 -> 14 | 12 -> 18 | 13 -> 14`) into
    `step_llsc_v4` or `step_bump_v4`. -/
theorem step_activate_c8_v4 {vg : VaGranularity} {fastSmall : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {sc req : Nat} {st0 st1 : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget fuel : Nat} {x21 x25 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsc : sc < 48)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hgPos : gPos < st1.groups.length)
    (hinv1 : Pure.MallocngStateInv st1)
    (hring : st1.activeRings[sc]? = some ((st1.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (htbl : st1.allocTable = st0.allocTable)
    (hmono : Pure.AllocSlotMetaMono st0 st1)
    (hrel : AllocSlotPreActRel st0 st1)
    (hav0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hfm_ne : (st1.groups[gPos]'hgPos).freedMask ≠ 0#32)
    (hphys_cap : 4096 * st1.metaAreas.length +
      (st1.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget ≤ maxHeapPhysInit vg) :
    let post := allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab
    (ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
      sepList (groupSepAt vg) st1.groups ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab post post onExit 11
        [.int .w64 (st1.groups[gPos]'hgPos).metaAddr,
          .int .w64 ((st1.groups[gPos]'hgPos).freedMask.zeroExtend 64),
          .int .w64 x21,
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 (BitVec.ofNat 64 sc), .int .w64 x25] := by
  intro post
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  obtain ⟨g, hg_def⟩ : ∃ g, st1.groups[gPos]'hgPos = g := ⟨_, rfl⟩
  rw [hg_def]
  have hg_mem : g ∈ st1.groups := hg_def ▸ List.getElem_mem hgPos
  have hwf_g := inv_groups_wf hinv1 g hg_mem
  have hg_sc : g.sc = sc := hg_def ▸ group_sc_of_mem_activeRing hinv1 hgPos hring List.mem_cons_self
  have hg_last : g.lastIdx < 32 := hwf_g.2.2.2.2.2.1
  have hg_act_le : g.activeIdx ≤ g.lastIdx := hwf_g.2.2.2.2.2.2.1
  have hg_act_lt32 : g.activeIdx < 32 := by omega
  have hg_fm_bnd : g.freedMask.toNat < 2 ^ (g.lastIdx + 1) :=
    hwf_g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg_uniq_act := hwf_g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine Entails.trans (by sep_frame :
    (ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
      sepList (groupSepAt vg) st1.groups ∗ F) ⊢
    (ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗ F) ∗
      sepList (groupSepAt vg) st1.groups) ?_
  refine wp_extract_actGroup hgPos fun activeByte hab_mask => ?_
  have hab_mask' : activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32) := hg_def ▸ hab_mask
  unfold allocSlotActGroupSepAt
  simp only [hg_def]
  have hpts_ab : ptsTo (g.groupAddr + 8#64) .full [activeByte] =
      ptsToU8 (g.groupAddr + 8#64) .full activeByte := rfl
  rw [hpts_ab]
  -- `blk 11`: load `groupAddr` & `activeByte`, test `(fullSlotMask32 activeIdx &&& freedMask) != 0`
  wp_erased_enter
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  wp_erased_term
  simp only [trunc32_zext64]
  rw [activeByte_ubfx5_eq hg_act_lt32 hab_mask', shift2_eq_of_lt32 hg_act_lt32,
    activeByte_trunc32_and31 hg_act_lt32 hab_mask']
  change _ ⊢ (if (!(Pure.fullSlotMask32 g.activeIdx &&& g.freedMask == 0#32)) = true then _ else _)
  by_cases hmask : (Pure.fullSlotMask32 g.activeIdx &&& g.freedMask) ≠ 0#32
  · have hcond : (!(Pure.fullSlotMask32 g.activeIdx &&& g.freedMask == 0#32)) = true := by
      simp [beq_eq_false_iff_ne.mpr hmask]
    simp only [hcond, ↓reduceIte]
    have hstep := step_llsc_v4 (vg := vg) (fastSmall := fastSmall)
      (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
      (ctx := ctx) (F := F) (pl := pl) (sc := sc) (req := req)
      (st0 := st0) (st1 := st1) (gPos := gPos) (newActive := (st1.groups[gPos]'hgPos).activeIdx)
      (activeByte' := activeByte) (rest := rest)
      (physBudget := physBudget) (slotsBudget := slotsBudget) (fuel := fuel)
      (x21 := x21) (x23 := BitVec.ofNat 64 sc) (x25 := x25)
      hSym hdeb hsc hreq_sc hgPos hinv1 hring hring_lt htbl hmono hrel
      hav0 (Nat.le_refl _) (by rw [hg_def]; exact hg_act_le) hab_mask (by rw [hg_def]; exact hmask)
      hphys_cap
    rw [hg_def] at hstep
    refine Entails.trans ?_ hstep
    unfold allocSlotActGroupSepAt; simp only [hg_def, hpts_ab]; sep_frame
  · have hand0 : Pure.fullSlotMask32 g.activeIdx &&& g.freedMask = 0#32 := Classical.not_not.mp hmask
    have hcond : (!(Pure.fullSlotMask32 g.activeIdx &&& g.freedMask == 0#32)) = false := by
      simp [hand0]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hact_lt : g.activeIdx < g.lastIdx :=
      activeIdx_lt_of_mask_and_zero hg_act_le hg_last hg_fm_bnd (hg_def ▸ hfm_ne) hand0
    obtain ⟨hlen_rings, hrings_wf⟩ := inv_activeRings_wf hinv1
    obtain ⟨hnd_gid, hnd_ma⟩ := inv_groups_nodup hinv1
    have hsc_lt : sc < st1.activeRings.length := by omega
    have hring0 : st1.activeRings[sc]? = some (g.groupId :: rest) := hg_def ▸ hring
    have hring_get : st1.activeRings[sc]'hsc_lt = g.groupId :: rest :=
      Option.some.inj ((List.getElem?_eq_getElem hsc_lt).symm.trans hring0)
    obtain ⟨hring_nd, hring_mem, hring_tail, hring_links⟩ := hrings_wf sc hsc_lt
    rw [hring_get] at hring_nd hring_mem hring_tail hring_links
    have hlinks0 := (hring_links 0 (by simp) g hg_mem rfl).2
    -- `blk 12`: load `g.nextMeta`, compare `g.metaAddr == g.nextMeta`
    wp_erased_enter
    wp_erased_pure
    wp_erased_load
    wp_erased_pure
    wp_erased_term
    cases rest with
    | nil =>
      have hnext0 : g.nextMeta = g.metaAddr := by
        simpa [Pure.ringNext, find_gid_eq_some hnd_gid hg_mem] using hlinks0
      rw [hnext0, BitVec.sub_self]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hsc_ne0 : sc ≠ 0 := by
        intro h0
        have heq := hinv1.sc0_active_eq_last g hg_mem (hg_sc.trans h0)
        omega
      have hstep := step_bump_v4 (vg := vg) (fastSmall := fastSmall)
        (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
        (ctx := ctx) (F := F) (pl := pl) (sc := sc) (req := req)
        (st0 := st0) (st1 := st1) (gPos := gPos) (activeByte := activeByte) (rest := [])
        (physBudget := physBudget) (slotsBudget := slotsBudget) (fuel := fuel)
        (x21 := x21) (x23 := BitVec.ofNat 64 sc) (x25 := x25)
        hSym hdeb hsc_ro hsc_ne0 hsc hreq_sc hgPos hinv1 hring hring_lt htbl hmono hrel
        hav0 (by rw [hg_def]; exact hact_lt) hab_mask hphys_cap
      rw [hg_def] at hstep
      refine Entails.trans ?_ hstep
      unfold allocSlotActGroupSepAt; simp only [hg_def, hnext0, hpts_ab]; sep_frame
    | cons gid1 tail =>
      obtain ⟨g1, hg1_mem, hg1_id, hg1_sc⟩ := hring_mem gid1 (by simp)
      obtain ⟨g1Pos, hg1Pos, hg1_def⟩ := List.mem_iff_getElem.mp hg1_mem
      have hne_01 : g.groupId ≠ gid1 := by
        rw [List.nodup_cons] at hring_nd
        exact fun heq => hring_nd.1 (heq ▸ List.mem_cons_self)
      have hne_pos : gPos ≠ g1Pos := fun hp => by
        subst hp; rw [hg_def] at hg1_def; exact hne_01 (hg1_def ▸ hg1_id)
      have hne_ma : g.metaAddr ≠ g1.metaAddr := fun hma =>
        hne_pos (Pure.nodup_map_getElem_eq hnd_ma hgPos hg1Pos (by rw [hg_def, hg1_def]; exact hma))
      have hnext0 : g.nextMeta = g1.metaAddr := by
        have hfind1 : st1.groups.find? (fun x => x.groupId == gid1) = some g1 := by
          rw [← hg1_id]; exact find_gid_eq_some hnd_gid hg1_mem
        simpa [Pure.ringNext, hfind1] using hlinks0
      have hne_cond : (g.metaAddr - g.nextMeta == 0#64) = false := by
        rw [hnext0]
        refine beq_eq_false_iff_ne.mpr fun hsub => hne_ma (by bv_omega)
      simp only [hne_cond, Bool.false_eq_true, ↓reduceIte]
      -- `blk 13`: store `g1.metaAddr` into `ctx.active[sc]`, jump to `blk 14` on `g1`
      have hact0 : activeHeadMetaAddr st1 sc = g.metaAddr :=
        activeHeadMetaAddr_of_head hinv1 hring0 hg_mem rfl
      have hctx_pre :
          allocMetaStateSepAt vg pl st1 physBudget slotsBudget =
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full g.metaAddr ∗
            mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget slotsBudget) := by
        rw [allocMetaStateSepAt_eq_active_split pl st1 hsc physBudget slotsBudget,
          hact0, ← active_addr_lsl3 ctxAddr hsc]
      rw [hctx_pre]
      wp_erased_enter
      wp_erased_pure
      have hsym10 : arm64V4Arch.symAddr envCtx 10 = ctxAddr := hSym.symCtx
      rw [hsym10, bv64_pageOf_add_lo12']
      wp_erased_store
      wp_erased_term
      rw [BitVec.zero_or, hnext0]
      -- Build rotated state `st2`
      have hhead_masks : ∀ gx ∈ st1.groups, gx.groupId = g.groupId →
          gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32 := by
        intro gx hgx hgid_eq
        obtain ⟨k1, hk1, rfl⟩ := List.mem_iff_getElem.mp hgx
        have hk_eq : k1 = gPos :=
          Pure.nodup_map_getElem_eq hnd_gid hk1 hgPos
            (hgid_eq.trans (congrArg Pure.GroupDesc.groupId hg_def.symm))
        subst hk_eq; rw [hg_def]; exact ⟨hg_def ▸ hav0, hg_def ▸ hfm_ne⟩
      have ⟨hinv2, htbl2, hgrps2⟩ := Pure.rotateActiveRing_inv hinv1 hsc hring0 hhead_masks
      let st2 := Pure.rotateActiveRingState st1 sc g.groupId (gid1 :: tail)
      have hring2 : st2.activeRings[sc]? = some (gid1 :: (tail ++ [g.groupId])) := by
        dsimp only [st2, Pure.rotateActiveRingState]; rw [List.getElem?_set_self hsc_lt]; rfl
      have hring_lt2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
        dsimp only [st2, Pure.rotateActiveRingState]
        rw [List.getElem?_set_ne (by omega)]; exact hring_lt k hk
      have hrest_act2 : ∀ i, i ≠ sc → activeHeadMetaAddr st2 i = activeHeadMetaAddr st1 i := by
        intro i hi; unfold activeHeadMetaAddr; dsimp only [st2, Pure.rotateActiveRingState]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]
      have hnon_act2 :
          mallocCtxNonActiveSepAt vg ctxAddr st2 sc physBudget slotsBudget =
          mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget slotsBudget :=
        mallocCtxNonActiveSepAt_congr_ring ctxAddr physBudget slotsBudget
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hrest_act2
      have hact2 : activeHeadMetaAddr st2 sc = g1.metaAddr :=
        activeHeadMetaAddr_of_head hinv2 hring2 (hgrps2 ▸ hg1_mem) hg1_id
      have hctx_post2 :
          allocMetaStateSepAt vg pl st2 physBudget slotsBudget =
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full g1.metaAddr ∗
            mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget slotsBudget) := by
        rw [allocMetaStateSepAt_eq_active_split pl st2 hsc physBudget slotsBudget,
          hact2, hnon_act2, active_addr_lsl3 ctxAddr hsc]
      obtain ⟨hav1, hfm1⟩ := hring_tail gid1 (by simp) g1 hg1_mem hg1_id
      have hwf_g1 := inv_groups_wf hinv1 g1 hg1_mem
      have hg1_last : g1.lastIdx < 32 := hwf_g1.2.2.2.2.2.1
      have hg1_act_le : g1.activeIdx ≤ g1.lastIdx := hwf_g1.2.2.2.2.2.2.1
      have hg1_fm_bnd : g1.freedMask.toNat < 2 ^ (g1.lastIdx + 1) :=
        hwf_g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hg1_act_eq : g1.activeIdx = g1.lastIdx := by
        have hnot_lt : ¬ (g1.activeIdx < g1.lastIdx) := fun hlt =>
          hne_01 ((hg_uniq_act (hg_sc ▸ hsc) hact_lt g1 hg1_mem (hg1_sc.trans hg_sc.symm) hlt).symm.trans hg1_id)
        omega
      have hg1_mask_ne : (Pure.fullSlotMask32 g1.activeIdx &&& g1.freedMask) ≠ 0#32 := by
        rw [hg1_act_eq, fullSlotMask32_and_eq_self hg1_last hg1_fm_bnd]; exact hfm1
      have hg1Pos2 : g1Pos < st2.groups.length := hgrps2 ▸ hg1Pos
      have hg1_st2 : st2.groups[g1Pos]'hg1Pos2 = g1 := hg1_def
      refine Entails.trans
        (Q := (ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st2 physBudget slotsBudget ∗ F) ∗
          sepList (groupSepAt vg) st2.groups) ?_ ?_
      · rw [hctx_post2, hgrps2]
        have hreasm := entails_reassemble_actGroup (vg := vg) hgPos hab_mask
        unfold allocSlotActGroupSepAt at hreasm; simp only [hg_def, hpts_ab] at hreasm
        refine Entails.trans ?_ (sepConj_mono_right _ hreasm)
        rw [hnext0]; sep_frame
      · refine wp_extract_actGroup hg1Pos2 fun ab1 hab1 => ?_
        have hstep := step_llsc_v4 (vg := vg) (fastSmall := fastSmall)
          (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
          (ctx := ctx) (F := F) (pl := pl) (sc := sc) (req := req)
          (st0 := st0) (st1 := st2) (gPos := g1Pos)
          (newActive := (st2.groups[g1Pos]'hg1Pos2).activeIdx) (activeByte' := ab1)
          (rest := tail ++ [g.groupId])
          (physBudget := physBudget) (slotsBudget := slotsBudget) (fuel := fuel)
          (x21 := x21) (x23 := BitVec.ofNat 64 sc) (x25 := x25)
          hSym hdeb hsc hreq_sc hg1Pos2 hinv2 (by rw [hg1_st2, hg1_id]; exact hring2)
          hring_lt2 (htbl2.trans htbl) (allocSlotMetaMono_of_metaAreas_eq hmono rfl)
          (AllocSlotPreActRel_rotate hrel hsc_lt hring0)
          (by rw [hg1_st2]; exact hav1) (Nat.le_refl _) (by rw [hg1_st2]; exact hg1_act_le) hab1
          (by rw [hg1_st2]; exact hg1_mask_ne)
          (by dsimp only [st2, Pure.rotateActiveRingState]; exact hphys_cap)
        rw [hg1_st2] at hstep
        exact Entails.trans (by sep_frame) hstep

/-- Main activation entry `alloc_slot+0xa8 .. 0x204` (`blk 10 -> 16 -> 17 -> 11 | 11`)
    matching `hcont_a8` of `allocSlot_dequeue_v4`. -/
theorem allocSlot_activate_v4 {vg : VaGranularity} {fastSmall : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {sc req : Nat} {st0 st1 : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget fuel : Nat} {x21 x25 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsc : sc < 48)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hgPos : gPos < st1.groups.length)
    (hinv1 : Pure.MallocngStateInv st1)
    (hring : st1.activeRings[sc]? = some ((st1.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (htbl : st1.allocTable = st0.allocTable)
    (hmono : Pure.AllocSlotMetaMono st0 st1)
    (hrel : AllocSlotPreActRel st0 st1)
    (hav0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hfm_ne : (st1.groups[gPos]'hgPos).freedMask ≠ 0#32)
    (hphys_cap : 4096 * st1.metaAreas.length +
      (st1.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget ≤ maxHeapPhysInit vg) :
    let post := allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab
    (ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
      sepList (groupSepAt vg) st1.groups ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab post post onExit 10
        [.int .w64 (st1.groups[gPos]'hgPos).metaAddr,
          .int .w64 x21,
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 (BitVec.ofNat 64 sc), .int .w64 x25] := by
  intro post
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  obtain ⟨g, hg_def⟩ : ∃ g, st1.groups[gPos]'hgPos = g := ⟨_, rfl⟩
  rw [hg_def]
  have hg_mem : g ∈ st1.groups := hg_def ▸ List.getElem_mem hgPos
  have hwf_g := inv_groups_wf hinv1 g hg_mem
  have hg_sc : g.sc = sc := hg_def ▸ group_sc_of_mem_activeRing hinv1 hgPos hring List.mem_cons_self
  have hg_last : g.lastIdx < 32 := hwf_g.2.2.2.2.2.1
  have hg_freeable : g.freeable = true := hwf_g.2.2.2.2.2.2.2.1
  refine Entails.trans (by sep_frame :
    (ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
      sepList (groupSepAt vg) st1.groups ∗ F) ⊢
    (ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗ F) ∗
      sepList (groupSepAt vg) st1.groups) ?_
  refine wp_extract_actGroup hgPos fun activeByte hab_mask => ?_
  unfold allocSlotActGroupSepAt
  simp only [hg_def, hg_freeable, hg_sc]
  let flags64 := Pure.packMetaFlags g.lastIdx true sc g.mapPages
  generalize hlo8_eq : BitVec.truncate 8 flags64 = lo8
  have hsplit8 : ptsToU64 (g.metaAddr + 32#64) .full flags64 =
      (ptsToU8 (g.metaAddr + 32#64) .full lo8 ∗
        ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags64).drop 1)) := by
    rw [ptsToU64_eq_u8_rest, hlo8_eq]
  rw [hsplit8]
  have ⟨hlo8_last, hlo8_bit5⟩ :
      lo8.zeroExtend 64 &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx ∧ lo8.getLsbD 5 = true := by
    rw [← hlo8_eq]; exact packMetaFlags_lo8_bits (mapPages := g.mapPages) hg_last (by omega)
  -- `blk 10`: load `lo8` & `freedMask`, check `freedMask == fullSlotMask32 lastIdx`
  wp_erased_enter
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  wp_erased_term
  simp only [trunc32_zext64]
  rw [hlo8_last, shift2_eq_of_lt32 hg_last]
  by_cases hfull : (g.freedMask - (2#32 <<< BitVec.ofNat 32 g.lastIdx - 1#32) == 0#32) = true
  · simp only [hfull, ↓reduceIte]
    -- `blk 16`: `tbz w1, #5, 0xc8` — impossible since `lo8.getLsbD 5 = true`
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    have hbit5_nz : (lo8.zeroExtend 64 &&& 0x20#64 == 0#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun h0 => ?_
      have h5 : (lo8.zeroExtend 64 &&& 0x20#64).getLsbD 5 = true := by
        rw [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
        simp [hlo8_bit5]
      rw [h0] at h5; cases h5
    simp only [hbit5_nz, Bool.false_eq_true, ↓reduceIte]
    -- `blk 17`: rotate `ctx.active[sc] := g.nextMeta`, load `g2.freedMask`, jump to `blk 11`
    obtain ⟨hlen_rings, hrings_wf⟩ := inv_activeRings_wf hinv1
    obtain ⟨hnd_gid, _⟩ := inv_groups_nodup hinv1
    have hsc_lt : sc < st1.activeRings.length := by omega
    have hring0 : st1.activeRings[sc]? = some (g.groupId :: rest) := hg_def ▸ hring
    have hring_get : st1.activeRings[sc]'hsc_lt = g.groupId :: rest :=
      Option.some.inj ((List.getElem?_eq_getElem hsc_lt).symm.trans hring0)
    obtain ⟨_, hring_mem, hring_tail, hring_links⟩ := hrings_wf sc hsc_lt
    rw [hring_get] at hring_mem hring_tail hring_links
    have hlinks0 := (hring_links 0 (by simp) g hg_mem rfl).2
    have hact0 : activeHeadMetaAddr st1 sc = g.metaAddr :=
      activeHeadMetaAddr_of_head hinv1 hring0 hg_mem rfl
    have hctx_pre :
        allocMetaStateSepAt vg pl st1 physBudget slotsBudget =
        (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full g.metaAddr ∗
          mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget slotsBudget) := by
      rw [allocMetaStateSepAt_eq_active_split pl st1 hsc physBudget slotsBudget,
        hact0, ← active_addr_lsl3 ctxAddr hsc]
    rw [hctx_pre]
    wp_erased_enter
    wp_erased_pure
    wp_erased_load
    wp_erased_pure
    have hsym10 : arm64V4Arch.symAddr envCtx 10 = ctxAddr := hSym.symCtx
    rw [hsym10, bv64_pageOf_add_lo12']
    wp_erased_store
    wp_erased_pure
    -- Build rotated state `st2`
    have hhead_masks : ∀ gx ∈ st1.groups, gx.groupId = g.groupId →
        gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32 := by
      intro gx hgx hgid_eq
      obtain ⟨k1, hk1, rfl⟩ := List.mem_iff_getElem.mp hgx
      have hk_eq : k1 = gPos :=
        Pure.nodup_map_getElem_eq hnd_gid hk1 hgPos
          (hgid_eq.trans (congrArg Pure.GroupDesc.groupId hg_def.symm))
      subst hk_eq; rw [hg_def]; exact ⟨hg_def ▸ hav0, hg_def ▸ hfm_ne⟩
    have ⟨hinv2, htbl2, hgrps2⟩ := Pure.rotateActiveRing_inv hinv1 hsc hring0 hhead_masks
    let st2 := Pure.rotateActiveRingState st1 sc g.groupId rest
    have hring_lt2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
      dsimp only [st2, Pure.rotateActiveRingState]
      rw [List.getElem?_set_ne (by omega)]; exact hring_lt k hk
    have hrest_act2 : ∀ i, i ≠ sc → activeHeadMetaAddr st2 i = activeHeadMetaAddr st1 i := by
      intro i hi; unfold activeHeadMetaAddr; dsimp only [st2, Pure.rotateActiveRingState]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]
    have hnon_act2 :
        mallocCtxNonActiveSepAt vg ctxAddr st2 sc physBudget slotsBudget =
        mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget slotsBudget :=
      mallocCtxNonActiveSepAt_congr_ring ctxAddr physBudget slotsBudget
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hrest_act2
    obtain ⟨g2Pos, hg2Pos, rest2, hring2, hnext_eq, hav2, hfm2⟩ :
        ∃ (g2Pos : Nat) (hg2Pos : g2Pos < st2.groups.length) (rest2 : List Nat),
          st2.activeRings[sc]? = some ((st2.groups[g2Pos]'hg2Pos).groupId :: rest2) ∧
          g.nextMeta = (st2.groups[g2Pos]'hg2Pos).metaAddr ∧
          (st2.groups[g2Pos]'hg2Pos).availMask = 0#32 ∧
          (st2.groups[g2Pos]'hg2Pos).freedMask ≠ 0#32 := by
      cases rest with
      | nil =>
        have hgPos2 : gPos < st2.groups.length := hgrps2 ▸ hgPos
        have hget2 : st2.groups[gPos]'hgPos2 = g := hg_def
        refine ⟨gPos, hgPos2, [], ?_, ?_, hget2 ▸ hg_def ▸ hav0, hget2 ▸ hg_def ▸ hfm_ne⟩
        · rw [hget2]; dsimp only [st2, Pure.rotateActiveRingState]
          rw [List.getElem?_set_self hsc_lt]; rfl
        · rw [hget2]; simpa [Pure.ringNext, find_gid_eq_some hnd_gid hg_mem] using hlinks0
      | cons gid1 tail =>
        obtain ⟨g1, hg1_mem, hg1_id, _⟩ := hring_mem gid1 (by simp)
        obtain ⟨g1Pos, hg1Pos, hg1_def⟩ := List.mem_iff_getElem.mp hg1_mem
        obtain ⟨hav1, hfm1⟩ := hring_tail gid1 (by simp) g1 hg1_mem hg1_id
        have hg1Pos2 : g1Pos < st2.groups.length := hgrps2 ▸ hg1Pos
        have hget2 : st2.groups[g1Pos]'hg1Pos2 = g1 := hg1_def
        refine ⟨g1Pos, hg1Pos2, tail ++ [g.groupId], ?_, ?_, hget2 ▸ hav1, hget2 ▸ hfm1⟩
        · rw [hget2, hg1_id]; dsimp only [st2, Pure.rotateActiveRingState]
          rw [List.getElem?_set_self hsc_lt]; rfl
        · rw [hget2]
          have hfind1 : st1.groups.find? (fun x => x.groupId == gid1) = some g1 := by
            rw [← hg1_id]; exact find_gid_eq_some hnd_gid hg1_mem
          simpa [Pure.ringNext, hfind1] using hlinks0
    have hact2 : activeHeadMetaAddr st2 sc = g.nextMeta := by
      rw [hnext_eq]
      exact activeHeadMetaAddr_of_head hinv2 hring2 (List.getElem_mem hg2Pos) rfl
    have hctx_post2 :
        allocMetaStateSepAt vg pl st2 physBudget slotsBudget =
        (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full g.nextMeta ∗
          mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget slotsBudget) := by
      rw [allocMetaStateSepAt_eq_active_split pl st2 hsc physBudget slotsBudget,
        hact2, hnon_act2, active_addr_lsl3 ctxAddr hsc]
    obtain ⟨g2, hg2_def⟩ : ∃ g2, st2.groups[g2Pos]'hg2Pos = g2 := ⟨_, rfl⟩
    have hg2_mem : g2 ∈ st2.groups := hg2_def ▸ List.getElem_mem hg2Pos
    have hnd2_gid := (inv_groups_nodup hinv2).1
    have hreasm := entails_reassemble_actGroup (vg := vg) hgPos hab_mask
    unfold allocSlotActGroupSepAt at hreasm
    simp only [hg_def, hg_freeable, hg_sc] at hreasm
    rw [show Pure.packMetaFlags g.lastIdx true sc g.mapPages = flags64 from rfl, hsplit8] at hreasm
    refine Entails.trans
      (Q := ctx ∗ exclFuel fuel ∗ allocMetaStateSepAt vg pl st2 physBudget slotsBudget ∗
        ((ptsToU64 g2.metaAddr .full g2.prevMeta ∗
          ptsToU64 (g2.metaAddr + 8#64) .full g2.nextMeta ∗
          ptsToU32 (g2.metaAddr + 28#64) .full g2.freedMask ∗
          groupSepLinksRestAt vg g2) ∗
          sepList (groupSepAt vg) (st2.groups.filter (fun gx => !(gx.groupId == g2.groupId)))) ∗ F)
      ?_ ?_
    · rw [← groupSepAt_eq_links g2, ← sepList_extract_gid (groupSepAt vg) hnd2_gid hg2_mem rfl,
        hctx_post2, hgrps2]
      refine Entails.trans ?_
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ hreasm))))
      sep_frame
    · rw [hnext_eq, hg2_def]
      wp_erased_load
      wp_erased_pure
      wp_erased_term
      have hstep := step_activate_c8_v4 (vg := vg) (fastSmall := fastSmall)
        (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
        (ctx := ctx) (F := F) (pl := pl) (sc := sc) (req := req)
        (st0 := st0) (st1 := st2) (gPos := g2Pos) (rest := rest2)
        (physBudget := physBudget) (slotsBudget := slotsBudget) (fuel := fuel)
        (x21 := x21) (x25 := x25)
        hSym hdeb hsc_ro hsc hreq_sc hg2Pos hinv2 hring2 hring_lt2 (htbl2.trans htbl)
        (allocSlotMetaMono_of_metaAreas_eq hmono rfl)
        (AllocSlotPreActRel_rotate hrel hsc_lt hring0) hav2 hfm2
        (by dsimp only [st2, Pure.rotateActiveRingState]; exact hphys_cap)
      rw [hg2_def] at hstep
      refine Entails.trans ?_ hstep
      rw [sepList_extract_gid (groupSepAt vg) hnd2_gid hg2_mem rfl, groupSepAt_eq_links g2]
      sep_frame
  · have hfull_f : (g.freedMask - (2#32 <<< BitVec.ofNat 32 g.lastIdx - 1#32) == 0#32) = false := by
      cases h : (g.freedMask - (2#32 <<< BitVec.ofNat 32 g.lastIdx - 1#32) == 0#32) <;> simp_all
    simp only [hfull_f, Bool.false_eq_true, ↓reduceIte]
    have hstep := step_activate_c8_v4 (vg := vg) (fastSmall := fastSmall)
      (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
      (ctx := ctx) (F := F) (pl := pl) (sc := sc) (req := req)
      (st0 := st0) (st1 := st1) (gPos := gPos) (rest := rest)
      (physBudget := physBudget) (slotsBudget := slotsBudget) (fuel := fuel)
      (x21 := x21) (x25 := x25)
      hSym hdeb hsc_ro hsc hreq_sc hgPos hinv1 hring hring_lt htbl hmono hrel hav0 hfm_ne hphys_cap
    rw [hg_def] at hstep
    refine Entails.trans ?_ hstep
    have hreasm := entails_reassemble_actGroup (vg := vg) hgPos hab_mask
    unfold allocSlotActGroupSepAt at hreasm
    simp only [hg_def, hg_freeable, hg_sc] at hreasm
    rw [show Pure.packMetaFlags g.lastIdx true sc g.mapPages = flags64 from rfl, hsplit8] at hreasm
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ hreasm))))
    sep_frame

end VerifiedLibraries.Mallocng

end

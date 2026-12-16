/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import CaseStudies.Hashbrown.Proofs.V2.SimdStep
public import CaseStudies.Hashbrown.Proofs.V2.ReserveRehashV2Base
import ProofLib.VDec.IR.SimdLib

/-!
# VDec V2 `rehash_in_place` Branch (`CaseStudies.Hashbrown.Proofs.ReserveRehashInPlace`)

Verifies the tombstone-stripping `rehash_in_place` branch (Blocks `4..26`, `49`, `50`) of
`reserveRehashAtom` over `ReserveRehashDecomp.hbReserveRehashIR`, exporting
`rehash_in_place_branch_wp`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Generated.ReserveRehashDecomp
open VDec.IR VDec.V2

/-! ## 2. VDec V2 `rehash_in_place` Branch (Blocks `4..26`, `49`, `50`) -/

/-- Block 6 loop: converts `rem` 8-byte control chunks (`[done .. done + 8 * rem)`) in place via
    `CMLT V.8B, #0; ORR V.8B, #0x80` (`Pure.rehashCtrlByte`), exiting to Block 7. -/
private theorem rehash_convert_loop_wp {onExit : ProcessOutcome → Prop}
    {cfg : VDec.V2.CallCfg} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    (ctrl bucketsBv mapPtr maskBv fcBv itemsBv : BitVec 64)
    (bs : List (BitVec 8)) :
    ∀ (rem done : Nat) (curBs : List (BitVec 8)),
      1 ≤ rem →
      done + 8 * rem ≤ bs.length →
      bs.length < 2 ^ 64 →
      curBs = (bs.take done).map Pure.rehashCtrlByte ++ bs.drop done →
      (ptsTo ctrl .full curBs ∗
        (ptsTo ctrl .full
          ((bs.take (done + 8 * rem)).map Pure.rehashCtrlByte ++ bs.drop (done + 8 * rem)) -∗
          VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 7
            [.i64 bucketsBv, .i64 mapPtr, .i64 ctrl, .i64 maskBv, .i64 fcBv, .i64 itemsBv]
            tailPost)) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 6
        [.i64 (ctrl + BitVec.ofNat 64 done), .i64 (BitVec.ofNat 64 rem),
         .v128 0x8080808080808080#128, .i64 bucketsBv, .i64 mapPtr, .i64 ctrl,
         .i64 maskBv, .i64 fcBv, .i64 itemsBv] tailPost
  | 0, _, _, hrem1, _, _, _ => by omega
  | rem' + 1, done, curBs, _, hlen_bnd, hbs64, hcur => by
    have hcur_len : curBs.length = bs.length := by
      rw [hcur, List.length_append, List.length_map, List.length_take, List.length_drop]; omega
    ipm enter as [hctrl, hcont]
    ipm have [hgrp, hback] consuming hctrl by ptsTo_slice done 8
    wp_steps
    have hslice_eq : (curBs.drop done).take 8 = (bs.drop done).take 8 := by
      rw [hcur]
      have hlen_t : ((bs.take done).map Pure.rehashCtrlByte).length = done := by
        rw [List.length_map, List.length_take]; omega
      rw [List.drop_append, hlen_t,
          List.drop_of_length_le (by rw [hlen_t]; exact Nat.le_refl _), Nat.sub_self,
          List.nil_append, List.drop_zero]
    have hword_eq :
        AsmCore.word64OfBytesLE ((curBs.drop done).take 8) 0 = Pure.leWord64 bs done := by
      rw [hslice_eq]
      exact rr_asmWord64_take_drop (by omega)
    let newChunk := ((bs.drop done).take 8).map Pure.rehashCtrlByte
    have hnewChunk_len : newChunk.length = 8 := by
      dsimp only [newChunk]; rw [List.length_map, List.length_take, List.length_drop]; omega
    have hrew_store :
        Arm64.leBytes64
          ((VDec.IR.evalSimdThreeSameVal false false 2#2 3#5
              (VDec.IR.evalCmltZero8b
                ((AsmCore.word64OfBytesLE ((curBs.drop done).take 8) 0).zeroExtend 128))
              0x8080808080808080#128 0#128).truncate 64) = newChunk := by
      rw [evalSimdThreeSameVal_orr_d, rr_evalCmltZero8b_eq_pure, Pure.truncate64_zeroExtend128,
          hword_eq]
      have htr_or :
          ((Pure.pureCmltZero8b ((Pure.leWord64 bs done).zeroExtend 128) |||
              0x8080808080808080#128).truncate 64) =
            ((Pure.pureCmltZero8b ((Pure.leWord64 bs done).zeroExtend 128)).truncate 64) |||
              Pure.BITMASK_MASK := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [Pure.BITMASK_MASK, hi]
      rw [htr_or, Pure.rehashCtrlWord64_leBytes64]
      dsimp only [newChunk]
      congr 1
      exact AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := done) (by omega)
    rw [hrew_store]
    ipm have hctrl' from hyp hback with [val newChunk, proof hnewChunk_len, hyp hgrp]
    have hcur'_eq :
        curBs.take done ++ newChunk ++ curBs.drop (done + 8) =
          (bs.take (done + 8)).map Pure.rehashCtrlByte ++ bs.drop (done + 8) := by
      rw [hcur]
      have hlen_t : ((bs.take done).map Pure.rehashCtrlByte).length = done := by
        rw [List.length_map, List.length_take]; omega
      have htk :
          ((bs.take done).map Pure.rehashCtrlByte ++ bs.drop done).take done =
            (bs.take done).map Pure.rehashCtrlByte := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdr :
          ((bs.take done).map Pure.rehashCtrlByte ++ bs.drop done).drop (done + 8) =
            bs.drop (done + 8) := by
        rw [List.drop_append, hlen_t, List.drop_of_length_le (by rw [hlen_t]; omega),
            List.nil_append, show done + 8 - done = 8 by omega, List.drop_drop]
      have htake8 : bs.take (done + 8) = bs.take done ++ (bs.drop done).take 8 := by
        rw [← List.take_append_drop done (bs.take (done + 8)), List.take_take,
            Nat.min_eq_left (by omega), List.drop_take, show done + 8 - done = 8 by omega]
      rw [htk, hdr, htake8, List.map_append, List.append_assoc]
    rw [hcur'_eq]
    have hsub1 : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
      apply BitVec.eq_of_toNat_eq
      have hle : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (rem' + 1) := by
        rw [BitVec.le_def, BitVec.toNat_ofNat]
        change 1 ≤ (rem' + 1) % 2 ^ 64
        omega
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hne_cond :
        ConditionHolds .NE (subPState (BitVec.ofNat 64 (rem' + 1)) 1#64) = decide (rem' ≠ 0) := by
      rw [conditionHolds_NE_subPState]
      by_cases hz : rem' = 0
      · subst hz; simp
      · have hne : BitVec.ofNat 64 (rem' + 1) ≠ 1#64 := fun heq => by
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change rem' + 1 = 1 at this
          omega
        simp [hne, hz]
    wp_branch hne
    · rw [hne_cond] at hne
      have hrem'_pos : 1 ≤ rem' := by
        have : rem' ≠ 0 := of_decide_eq_true hne
        omega
      rw [hsub1]
      have hstep_eq : done + 8 + 8 * rem' = done + 8 * (rem' + 1) := by omega
      ipm goal apply by rehash_convert_loop_wp ctrl bucketsBv mapPtr maskBv fcBv itemsBv bs
        rem' (done + 8) ((bs.take (done + 8)).map Pure.rehashCtrlByte ++ bs.drop (done + 8))
        hrem'_pos (by omega) hbs64 rfl
      ipm frame [hctrl']
      rw [hstep_eq]
      ipm goal exact hcont
    · rw [hne_cond] at hne
      have hrem'0 : rem' = 0 := by
        have := of_decide_eq_false hne; omega
      subst hrem'0
      rw [show done + 8 * (0 + 1) = done + 8 by omega]
      ipm goal apply hyp hcont
      ipm goal exact hctrl'

/-- Blocks 17–18 triangular probe loop inside `rehash_in_place`: scans from `(step, pos)` with
    `stride = 8 * (step + 1)` until hitting a group containing a special byte (`cmltZero8b ≠ 0`),
    entering Block 12 with `(tgtM8, tgtPos)`. -/
private theorem rehash_probe_loop_wp {onExit : ProcessOutcome → Prop}
    {cfg : VDec.V2.CallCfg} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    {Frame : SepProp}
    (ctrl mapPtr fcBv itemsBv slotPtr slotBase key : BitVec 64)
    (k scanIdx targetStep : Nat) (ctrlEntries : List Pure.BucketEntry)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : ctrlEntries.length = 2 ^ k)
    (htgt_lt : targetStep < 2 ^ k)
    (htgt_some : ∃ lane < 8,
      (Pure.groupLaneByte ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) targetStep) lane).getLsbD 7 = true)
    (htgt_prev : ∀ s l : Nat, s < targetStep → l < 8 →
      (Pure.groupLaneByte ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) s) l).getLsbD 7 = false) :
    ∀ (rem step : Nat),
      step + rem + 1 = targetStep →
      let pos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) step
      let h1Pos := (Pure.fxHash key).toNat % 2 ^ k
      let maskBv := BitVec.ofNat 64 (2 ^ k - 1)
      let ctrlBs := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)
      let tgtPos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) targetStep
      let tgtM8 := rrGroupSpecialMask ctrlEntries tgtPos
      (ptsTo ctrl .full ctrlBs ∗ Frame ∗
        (ptsTo ctrl .full ctrlBs ∗ Frame -∗
          VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 12
            [.i64 (Pure.expandByteMask tgtM8), .i64 (BitVec.ofNat 64 tgtPos),
             .i64 maskBv, .i64 ctrl, .i64 (BitVec.ofNat 64 scanIdx),
             .i64 (BitVec.ofNat 64 h1Pos), .i64 (key * Pure.FX_SEED), .i64 0xff#64,
             .i64 slotPtr, .i64 fcBv, .i64 itemsBv, .i64 mapPtr,
             .i64 slotBase, .i64 Pure.FX_SEED] tailPost)) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 17
        [.i64 (BitVec.ofNat 64 pos), .i64 (BitVec.ofNat 64 (8 * (step + 1))),
         .i64 maskBv, .i64 ctrl, .i64 (BitVec.ofNat 64 scanIdx),
         .i64 (BitVec.ofNat 64 h1Pos), .i64 (key * Pure.FX_SEED), .i64 0xff#64,
         .i64 slotPtr, .i64 fcBv, .i64 itemsBv, .i64 mapPtr,
         .i64 slotBase, .i64 Pure.FX_SEED] tailPost
  | rem, step, hrem => by
    have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
    have hstep1_lt : step + 1 < 2 ^ k := by omega
    have hstep_lt : step < 2 ^ k := by omega
    let step' := step + 1
    let pos' := Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) step'
    have hpos'_lt : pos' < 2 ^ k := by
      dsimp only [pos', Pure.probeGroupPos]
      exact Nat.mod_lt _ (Nat.two_pow_pos k)
    have hpos'_bv :
        (BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) step) +
            BitVec.ofNat 64 (8 * (step + 1))) &&&
          BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 pos' := by
      apply BitVec.eq_of_toNat_eq
      rw [Pure.probeGroupPos_succ_bv (Pure.fxHash key) hk30 hstep_lt,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcb_len :
        (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).length =
          2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)
    ipm enter as [hctrl, hF, hcont]
    wp_steps
    rw [hpos'_bv]
    ipm have [hgrp, hback] consuming hctrl by ptsTo_slice_ro pos' 8
    wp_step
    ipm have hctrl from hyp hback with [hyp hgrp]
    wp_steps
    have hword_eq :
        AsmCore.word64OfBytesLE
          (((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).drop pos').take 8) 0 =
          Pure.leWord64 (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) pos' :=
      rr_asmWord64_take_drop (by omega)
    rw [hword_eq, rr_evalCmltZero8b_eq_pure, rr_cmlt_mirrorCtrlBytes_eq hk2 hlen hpos'_lt]
    cases rem with
    | zero =>
      have hst_eq : step' = targetStep := by omega
      have hm8_ne : rrGroupSpecialMask ctrlEntries pos' ≠ 0#8 := by
        obtain ⟨l, hl, hbit⟩ := htgt_some
        intro hz
        have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
        unfold rrGroupSpecialMask at hget
        rw [Pure.packMask8_getLsbD _ hl] at hget
        dsimp only [pos'] at hget
        rw [hst_eq, hbit] at hget
        simp at hget
      have hexp_ne : Pure.expandByteMask (rrGroupSpecialMask ctrlEntries pos') ≠ 0#64 := by
        intro hz
        exact hm8_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
      wp_branch hne
      · dsimp only [pos']; rw [hst_eq]
        ipm goal apply hyp hcont
        ipm frame!
      · exfalso
        exact hexp_ne (by simpa [bne_iff_ne] using hne)
    | succ rem' =>
      have hst_lt : step' < targetStep := by omega
      have hm8_eq0 : rrGroupSpecialMask ctrlEntries pos' = 0#8 := by
        apply BitVec.eq_of_getLsbD_eq; intro l hl
        unfold rrGroupSpecialMask
        rw [Pure.packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
        exact htgt_prev step' l hst_lt hl
      have hexp0 : Pure.expandByteMask (rrGroupSpecialMask ctrlEntries pos') = 0#64 := by
        rw [hm8_eq0]; rfl
      wp_branch hne
      · exfalso
        rw [hexp0] at hne
        simp at hne
      · wp_steps
        wp_jump
        have hstr_eq :
            BitVec.ofNat 64 (8 * (step + 1)) + 8#64 = BitVec.ofNat 64 (8 * (step' + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          dsimp only [step']
          omega
        rw [hstr_eq]
        ipm goal apply by rehash_probe_loop_wp (Frame := Frame) ctrl mapPtr fcBv itemsBv slotPtr slotBase key
          k scanIdx targetStep ctrlEntries hk2 hk30 hlen htgt_lt htgt_some htgt_prev
          rem' step' (by omega)
        ipm frame!

/-- Blocks 13, 20, 14, 24, 15 of `rehash_in_place` (non-recursive): decides same-group vs
    move-to-empty vs swap-with-deleted, exiting via `hdone` (Block 21) or `hswap` (Block 10). -/
private theorem rehash_blk13_wp {onExit : ProcessOutcome → Prop}
    {cfg : VDec.V2.CallCfg} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    {Frame : SepProp}
    (ctrl mapPtr fcBv itemsBv key val : BitVec 64)
    (k scanIdx newIdx tgtStep : Nat) (mapM : Pure.AssocMap)
    (ctrlEntries : List Pure.BucketEntry)
    (slots : List (Option (BitVec 64 × BitVec 64)))
    (hinv : Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM)
    (hscan : scanIdx < 2 ^ k) (hnew_lt : newIdx < 2 ^ k)
    (hdel_scan : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = .deleted)
    (hslot_kv : slots[scanIdx]'(by have := hinv.2.2.2.1; omega) = some (key, val))
    (hnew_spec : (ctrlEntries[newIdx]'(by have := hinv.2.2.1; omega)).isSpecial = true)
    (htgt_lt : tgtStep < 2 ^ k)
    (htgt_prev : ∀ s l : Nat, s < tgtStep → l < 8 →
      (Pure.groupLaneByte ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) s) l).getLsbD 7 = false)
    (hreach_or :
      k = 2 ∨
      ∃ lane < 8,
        (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) tgtStep + lane) % 2 ^ k = newIdx)
    (hdone : ∀ (ctrlEntries' : List Pure.BucketEntry) (slots' : List (Option (BitVec 64 × BitVec 64))),
      Pure.RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM →
      (ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map Pure.BucketEntry.ctrlByte)) ∗
        TableOptSlotsOwn ctrl slots' ∗ Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 21
        [.i64 (BitVec.ofNat 64 scanIdx), .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 fcBv, .i64 itemsBv,
         .i64 mapPtr, .i64 ctrl, .i64 Pure.FX_SEED, .i64 0xff#64] tailPost)
    (hswap : ∀ (ctrlEntries' : List Pure.BucketEntry) (slots' : List (Option (BitVec 64 × BitVec 64))),
      Pure.RehashInPlaceInv k ctrlEntries' slots' scanIdx mapM →
      ctrlEntries'[scanIdx]?.getD .empty = .deleted →
      ctrlEntries'.countP Pure.BucketEntry.isDeleted + 1 =
        ctrlEntries.countP Pure.BucketEntry.isDeleted →
      (ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map Pure.BucketEntry.ctrlByte)) ∗
        TableOptSlotsOwn ctrl slots' ∗ Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 10
        [.i64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4)), .i64 Pure.FX_SEED,
         .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl,
         .i64 (BitVec.ofNat 64 scanIdx), .i64 0xff#64, .i64 (bucketSlotAddr ctrl scanIdx),
         .i64 fcBv, .i64 itemsBv, .i64 mapPtr] tailPost) :
    let hash := Pure.fxHash key
    let h1Pos := hash.toNat % 2 ^ k
    let maskBv := BitVec.ofNat 64 (2 ^ k - 1)
    let slotBase := ctrl - (BitVec.ofNat 64 scanIdx <<< 4)
    let slotPtr := bucketSlotAddr ctrl scanIdx
    let ctrlBs := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)
    (ptsTo ctrl .full ctrlBs ∗ TableOptSlotsOwn ctrl slots ∗ Frame) ⊢
    VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 13
      [.i64 (BitVec.ofNat 64 scanIdx), .i64 (BitVec.ofNat 64 h1Pos),
       .i64 (BitVec.ofNat 64 newIdx), .i64 maskBv,
       .i64 (key * Pure.FX_SEED), .i64 ctrl, .i64 0xff#64,
       .i64 slotPtr, .i64 fcBv, .i64 itemsBv,
       .i64 mapPtr, .i64 slotBase, .i64 Pure.FX_SEED] tailPost := by
  have hk2 : 2 ≤ k := hinv.1
  have hk30 : k ≤ 30 := hinv.2.1
  have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
  have hls : slots.length = 2 ^ k := hinv.2.2.2.1
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
  have hcb_len :
      (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).length =
        2 ^ k + 8 :=
    mirrorCtrlBytes_length (by simp [hlc]) (pow2_ge4_cases hk2)
  let hash := Pure.fxHash key
  let h1Pos := hash.toNat % 2 ^ k
  have htag_b : ((key * Pure.FX_SEED) >>> 57).truncate 8 = Pure.h2Tag key :=
    rr_mul_fxSeed_shr57_trunc8 key
  ipm enter as [hctrl, hslots, hF]
  wp_steps
  wp_branch hcc
  · -- Same probe group -> Block 20 (write `h2Tag key` at `scanIdx` + mirror -> Block 21)
    have hsame : Pure.rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx = true := by
      simp only [conditionHolds_CC_subPState, decide_eq_true_eq] at hcc
      rw [BitVec.xor_comm] at hcc
      exact (rr_rehashSameGroupTest_hw (k := k)).mp hcc
    have hreach :
        k = 2 ∨
        ∃ step lane : Nat, step < 2 ^ k ∧ lane < 8 ∧
          (Pure.probeGroupPos hash (2 ^ k) step + lane) % 2 ^ k = newIdx ∧
          (∀ s l : Nat, s < step → l < 8 →
            (Pure.groupLaneByte ctrlEntries (Pure.probeGroupPos hash (2 ^ k) s) l).getLsbD 7 = false) := by
      rcases hreach_or with hk2_eq | ⟨lane, hlane, hmod⟩
      · exact Or.inl hk2_eq
      · exact Or.inr ⟨tgtStep, lane, htgt_lt, hlane, hmod, htgt_prev⟩
    have ⟨hinv', hmir'⟩ :=
      Pure.RehashInPlaceInv_step_sameGroup hinv hscan hnew_lt hdel_scan hslot_kv hsame hreach
    wp_steps
    ipm have [hb1, hback1] consuming hctrl by ptsTo_slice scanIdx 1
    wp_step
    rw [htag_b]
    ipm have hctrl from hyp hback1 with [val [Pure.h2Tag key], proof rfl, hyp hb1]
    wp_steps
    rw [rr_mirror_write_addr_eq ctrl hk30]
    have hmir_lt : Pure.mirrorWriteOffset (2 ^ k) scanIdx < 2 ^ k + 8 :=
      Pure.mirrorWriteOffset_lt hk30
    have hset1 :
        (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).take scanIdx ++
          [Pure.h2Tag key] ++
          (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).drop (scanIdx + 1) =
          (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).set scanIdx
            (Pure.h2Tag key) :=
      rr_list_take_cons_drop_eq_set _ _ (by omega)
    rw [hset1]
    have hset1_len :
        ((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).set scanIdx
          (Pure.h2Tag key)).length = 2 ^ k + 8 := by rw [List.length_set, hcb_len]
    ipm have [hb2, hback2] consuming hctrl by ptsTo_slice (Pure.mirrorWriteOffset (2 ^ k) scanIdx) 1
    wp_step
    rw [htag_b]
    ipm have hctrl from hyp hback2 with [val [Pure.h2Tag key], proof rfl, hyp hb2]
    have hset2 :
        (((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).set scanIdx
            (Pure.h2Tag key)).take (Pure.mirrorWriteOffset (2 ^ k) scanIdx) ++
          [Pure.h2Tag key] ++
          ((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).set scanIdx
            (Pure.h2Tag key)).drop (Pure.mirrorWriteOffset (2 ^ k) scanIdx + 1)) =
          Pure.mirrorCtrlBytes (2 ^ k) ((ctrlEntries.set scanIdx (.full key val)).map Pure.BucketEntry.ctrlByte) := by
      rw [rr_list_take_cons_drop_eq_set _ _ (by omega), ← hmir']
    rw [hset2]
    wp_jump
    ipm goal apply by hdone (ctrlEntries.set scanIdx (.full key val)) slots hinv'
    ipm frame [hctrl, hslots, hF]
  · -- Different probe group -> Block 14 (move to empty or swap with deleted)
    have hdiff : Pure.rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx = false := by
      simp only [conditionHolds_CC_subPState, decide_eq_false_iff_not] at hcc
      cases hst : Pure.rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx
      · rfl
      · have hlt := (rr_rehashSameGroupTest_hw (k := k)).mpr hst
        rw [BitVec.xor_comm] at hlt
        exact False.elim (hcc hlt)
    have ⟨hk3, hne_ns⟩ := Pure.rehashSameGroupTest_false_ne hk2 hdiff
    obtain ⟨lane, hlane, hmod⟩ :
        ∃ lane < 8, (Pure.probeGroupPos hash (2 ^ k) tgtStep + lane) % 2 ^ k = newIdx := by
      rcases hreach_or with hk2_eq | h
      · omega
      · exact h
    wp_steps
    ipm have [hbn, hbackn] consuming hctrl by ptsTo_slice_ro newIdx 1
    wp_step
    ipm have hctrl from hyp hbackn with [hyp hbn]
    wp_steps
    ipm have [hbn1, hbackn1] consuming hctrl by ptsTo_slice newIdx 1
    wp_step
    rw [htag_b]
    ipm have hctrl from hyp hbackn1 with [val [Pure.h2Tag key], proof rfl, hyp hbn1]
    wp_steps
    rw [rr_mirror_write_addr_eq ctrl hk30]
    have hmir_n_lt : Pure.mirrorWriteOffset (2 ^ k) newIdx < 2 ^ k + 8 :=
      Pure.mirrorWriteOffset_lt hk30
    have hsetn1 :
        (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).take newIdx ++
          [Pure.h2Tag key] ++
          (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).drop (newIdx + 1) =
          (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).set newIdx
            (Pure.h2Tag key) :=
      rr_list_take_cons_drop_eq_set _ _ (by omega)
    rw [hsetn1]
    have hsetn1_len :
        ((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).set newIdx
          (Pure.h2Tag key)).length = 2 ^ k + 8 := by rw [List.length_set, hcb_len]
    ipm have [hbn2, hbackn2] consuming hctrl by ptsTo_slice (Pure.mirrorWriteOffset (2 ^ k) newIdx) 1
    wp_step
    rw [htag_b]
    ipm have hctrl from hyp hbackn2 with [val [Pure.h2Tag key], proof rfl, hyp hbn2]
    let ctrlEntries1 := ctrlEntries.set newIdx (.full key val)
    have hlc1 : ctrlEntries1.length = 2 ^ k := by dsimp only [ctrlEntries1]; rw [List.length_set, hlc]
    have hcb1_eq :
        (((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).set newIdx
            (Pure.h2Tag key)).take (Pure.mirrorWriteOffset (2 ^ k) newIdx) ++
          [Pure.h2Tag key] ++
          ((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).set newIdx
            (Pure.h2Tag key)).drop (Pure.mirrorWriteOffset (2 ^ k) newIdx + 1)) =
          Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map Pure.BucketEntry.ctrlByte) := by
      rw [rr_list_take_cons_drop_eq_set _ _ (by omega)]
      exact rr_mirrorCtrlBytes_set_entry (.full key val) hk2 hk30 hlc hnew_lt
    rw [hcb1_eq]
    have hold_byte_eq :
        (((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).drop newIdx).take 1).headD 0#8 =
          (ctrlEntries[newIdx]'(by omega)).ctrlByte := by
      rw [rr_list_take1_drop_headD _ (by omega)]
      exact rr_mirrorCtrlBytes_getElem_primary hk2 hlc hnew_lt
    rw [hold_byte_eq]
    cases hce_new : ctrlEntries[newIdx]'(by omega) with
    | full _ _ =>
      rw [hce_new] at hnew_spec; exact Bool.noConfusion hnew_spec
    | empty =>
      have heq_ff :
          ConditionHolds .EQ (subPState (Pure.BucketEntry.empty.ctrlByte.zeroExtend 32) 0xff#32) = true := by
        decide
      wp_branch heq
      · -- Block 24: write `TAG_EMPTY` at `scanIdx` + mirror, copy 16B `scanIdx -> newIdx`, jump Block 21
        have hinv_move :=
          Pure.RehashInPlaceInv_step_moveEmpty hinv hscan hnew_lt hdel_scan hslot_kv
            hdiff hce_new htgt_lt hlane hmod htgt_prev
        have hcb1_len :
            (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map Pure.BucketEntry.ctrlByte)).length =
              2 ^ k + 8 :=
          mirrorCtrlBytes_length (by simp [hlc1]) (pow2_ge4_cases hk2)
        wp_steps
        ipm have [hbs1, hbacks1] consuming hctrl by ptsTo_slice scanIdx 1
        wp_step
        ipm have hctrl from hyp hbacks1 with [val [Pure.TAG_EMPTY], proof rfl, hyp hbs1]
        wp_steps
        rw [rr_mirror_write_addr_eq ctrl hk30]
        have hmir_s_lt : Pure.mirrorWriteOffset (2 ^ k) scanIdx < 2 ^ k + 8 :=
          Pure.mirrorWriteOffset_lt hk30
        have hsets1 :
            (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map Pure.BucketEntry.ctrlByte)).take scanIdx ++
              [Pure.TAG_EMPTY] ++
              (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map Pure.BucketEntry.ctrlByte)).drop (scanIdx + 1) =
              (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map Pure.BucketEntry.ctrlByte)).set scanIdx
                Pure.TAG_EMPTY :=
          rr_list_take_cons_drop_eq_set _ _ (by omega)
        rw [hsets1]
        have hsets1_len :
            ((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map Pure.BucketEntry.ctrlByte)).set scanIdx
              Pure.TAG_EMPTY).length = 2 ^ k + 8 := by rw [List.length_set, hcb1_len]
        ipm have [hbs2, hbacks2] consuming hctrl by ptsTo_slice (Pure.mirrorWriteOffset (2 ^ k) scanIdx) 1
        wp_step
        ipm have hctrl from hyp hbacks2 with [val [Pure.TAG_EMPTY], proof rfl, hyp hbs2]
        let ctrlEntries2 := ctrlEntries1.set scanIdx .empty
        have hcb2_eq :
            (((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map Pure.BucketEntry.ctrlByte)).set scanIdx
                Pure.TAG_EMPTY).take (Pure.mirrorWriteOffset (2 ^ k) scanIdx) ++
              [Pure.TAG_EMPTY] ++
              ((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map Pure.BucketEntry.ctrlByte)).set scanIdx
                Pure.TAG_EMPTY).drop (Pure.mirrorWriteOffset (2 ^ k) scanIdx + 1)) =
              Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries2.map Pure.BucketEntry.ctrlByte) := by
          rw [rr_list_take_cons_drop_eq_set _ _ (by omega)]
          exact rr_mirrorCtrlBytes_set_entry .empty hk2 hk30 hlc1 hscan
        rw [hcb2_eq]
        have hslot_new_none : slots[newIdx]'(by omega) = none := by
          have hcls := hinv.2.2.2.2.2.2.2.2.2 newIdx (by omega) (by omega)
          rw [hce_new] at hcls
          exact hcls
        have hfoc2 := tableOptSlotsOwn_focus2 ctrl slots (i := scanIdx) (j := newIdx)
          (by omega) (by omega) (fun h => hne_ns h.symm)
        ipm have [hsScan, hsNew, hhole2] consuming hslots by Entails.of_eq hfoc2
        rw [hslot_kv, hslot_new_none]
        dsimp only [optToBucketEntry, BucketSlotOwn]
        rw [rr_slot_addr_sub16_eq ctrl (by omega)]
        wp_steps
        rw [rr_leBytes128_pair]
        ipm update hsScanU consuming hsScan by
          ptsTo_to_uninit (bucketSlotAddr ctrl scanIdx) (leBytes64 key ++ leBytes64 val)
        rw [show (leBytes64 key ++ leBytes64 val).length = 16 by simp]
        have hunf2 := tableOptSlotsOwn_unfocus2 ctrl slots (i := scanIdx) (j := newIdx)
          (by omega) (by omega) (fun h => hne_ns h.symm) none (some (key, val))
        rw [List.set_comm _ _ (fun h => hne_ns h.symm)] at hunf2
        dsimp only [optToBucketEntry, BucketSlotOwn] at hunf2
        ipm have hslots' consuming [hsScanU, hsNew, hhole2] by Entails.of_eq hunf2
        wp_jump
        ipm goal apply by hdone ctrlEntries2 ((slots.set newIdx (some (key, val))).set scanIdx none) hinv_move
        ipm frame [hctrl, hslots', hF]
      · exfalso; rw [heq_ff] at heq; exact Bool.noConfusion heq
    | deleted =>
      have hne_ff :
          ConditionHolds .EQ (subPState (Pure.BucketEntry.deleted.ctrlByte.zeroExtend 32) 0xff#32) = false := by
        decide
      wp_branch heq
      · exfalso; rw [hne_ff] at heq; exact Bool.noConfusion heq
      · -- Block 15: swap 16B slots `scanIdx` and `newIdx`, exit via `hswap` (Block 10)
        have hslot_new_some : ∃ key₂ val₂, slots[newIdx]'(by omega) = some (key₂, val₂) := by
          have hcls := hinv.2.2.2.2.2.2.2.2.2 newIdx (by omega) (by omega)
          rw [hce_new] at hcls
          cases h : slots[newIdx]'(by omega) with
          | none => rw [h] at hcls; simp at hcls
          | some p => exact ⟨p.1, p.2, rfl⟩
        obtain ⟨key₂, val₂, hslot_kv2⟩ := hslot_new_some
        have ⟨hinv_swap, hdel_dec⟩ :=
          Pure.RehashInPlaceInv_step_swapDeleted hinv hscan hnew_lt hdel_scan hslot_kv
            hdiff hce_new hslot_kv2 htgt_lt hlane hmod htgt_prev
        have hfoc2 := tableOptSlotsOwn_focus2 ctrl slots (i := scanIdx) (j := newIdx)
          (by omega) (by omega) (fun h => hne_ns h.symm)
        ipm have [hsScan, hsNew, hhole2] consuming hslots by Entails.of_eq hfoc2
        rw [hslot_kv, hslot_kv2]
        dsimp only [optToBucketEntry, BucketSlotOwn]
        ipm have [hsk, hsv] consuming hsScan by
          Entails.of_eq (rr_ptsTo16_split_u64_pair (bucketSlotAddr ctrl scanIdx) key val)
        ipm have [hnk, hnv] consuming hsNew by
          Entails.of_eq (rr_ptsTo16_split_u64_pair (bucketSlotAddr ctrl newIdx) key₂ val₂)
        rw [rr_slot_addr_sub16_eq ctrl (by omega)]
        wp_steps
        ipm have hsScan' consuming [hsk, hsv] by
          Entails.of_eq (rr_ptsTo16_split_u64_pair (bucketSlotAddr ctrl scanIdx) key₂ val₂).symm
        ipm have hsNew' consuming [hnk, hnv] by
          Entails.of_eq (rr_ptsTo16_split_u64_pair (bucketSlotAddr ctrl newIdx) key val).symm
        have hunf2 := tableOptSlotsOwn_unfocus2 ctrl slots (i := scanIdx) (j := newIdx)
          (by omega) (by omega) (fun h => hne_ns h.symm) (some (key₂, val₂)) (some (key, val))
        dsimp only [optToBucketEntry, BucketSlotOwn] at hunf2
        ipm have hslots' consuming [hsScan', hsNew', hhole2] by Entails.of_eq hunf2
        wp_jump
        have hdel_scan' : ctrlEntries1[scanIdx]?.getD .empty = .deleted := by
          dsimp only [ctrlEntries1]
          rw [List.getElem?_eq_getElem (by rw [List.length_set]; omega),
              List.getElem_set_ne hne_ns, hdel_scan]; rfl
        ipm goal apply by hswap ctrlEntries1
          ((slots.set scanIdx (some (key₂, val₂))).set newIdx (some (key, val)))
          hinv_swap hdel_scan' hdel_dec
        ipm frame [hctrl, hslots', hF]

/-- Blocks 12 & 19 of `rehash_in_place` (non-recursive): extracts the lowest special lane from
    `tgtM8`, runs the `buckets = 4` Block 19 fallback if needed, and delegates to `rehash_blk13_wp`. -/
private theorem rehash_blk12_wp {onExit : ProcessOutcome → Prop}
    {cfg : VDec.V2.CallCfg} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    {Frame : SepProp}
    (ctrl mapPtr fcBv itemsBv key val : BitVec 64)
    (k scanIdx tgtStep : Nat) (mapM : Pure.AssocMap)
    (ctrlEntries : List Pure.BucketEntry)
    (slots : List (Option (BitVec 64 × BitVec 64)))
    (hinv : Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM)
    (hscan : scanIdx < 2 ^ k)
    (hdel_scan : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = .deleted)
    (hslot_kv : slots[scanIdx]'(by have := hinv.2.2.2.1; omega) = some (key, val))
    (htgt_lt : tgtStep < 2 ^ k)
    (htgtM8_ne : rrGroupSpecialMask ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) tgtStep) ≠ 0#8)
    (htgt_prev : ∀ s l : Nat, s < tgtStep → l < 8 →
      (Pure.groupLaneByte ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) s) l).getLsbD 7 = false)
    (hdone : ∀ (ctrlEntries' : List Pure.BucketEntry) (slots' : List (Option (BitVec 64 × BitVec 64))),
      Pure.RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM →
      (ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map Pure.BucketEntry.ctrlByte)) ∗
        TableOptSlotsOwn ctrl slots' ∗ Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 21
        [.i64 (BitVec.ofNat 64 scanIdx), .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 fcBv, .i64 itemsBv,
         .i64 mapPtr, .i64 ctrl, .i64 Pure.FX_SEED, .i64 0xff#64] tailPost)
    (hswap : ∀ (ctrlEntries' : List Pure.BucketEntry) (slots' : List (Option (BitVec 64 × BitVec 64))),
      Pure.RehashInPlaceInv k ctrlEntries' slots' scanIdx mapM →
      ctrlEntries'[scanIdx]?.getD .empty = .deleted →
      ctrlEntries'.countP Pure.BucketEntry.isDeleted + 1 =
        ctrlEntries.countP Pure.BucketEntry.isDeleted →
      (ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map Pure.BucketEntry.ctrlByte)) ∗
        TableOptSlotsOwn ctrl slots' ∗ Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 10
        [.i64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4)), .i64 Pure.FX_SEED,
         .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl,
         .i64 (BitVec.ofNat 64 scanIdx), .i64 0xff#64, .i64 (bucketSlotAddr ctrl scanIdx),
         .i64 fcBv, .i64 itemsBv, .i64 mapPtr] tailPost) :
    let hash := Pure.fxHash key
    let h1Pos := hash.toNat % 2 ^ k
    let tgtPos := Pure.probeGroupPos hash (2 ^ k) tgtStep
    let tgtM8 := rrGroupSpecialMask ctrlEntries tgtPos
    let maskBv := BitVec.ofNat 64 (2 ^ k - 1)
    let slotBase := ctrl - (BitVec.ofNat 64 scanIdx <<< 4)
    let slotPtr := bucketSlotAddr ctrl scanIdx
    let ctrlBs := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)
    (ptsTo ctrl .full ctrlBs ∗ TableOptSlotsOwn ctrl slots ∗ Frame) ⊢
    VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 12
      [.i64 (Pure.expandByteMask tgtM8), .i64 (BitVec.ofNat 64 tgtPos),
       .i64 maskBv, .i64 ctrl, .i64 (BitVec.ofNat 64 scanIdx),
       .i64 (BitVec.ofNat 64 h1Pos), .i64 (key * Pure.FX_SEED), .i64 0xff#64,
       .i64 slotPtr, .i64 fcBv, .i64 itemsBv, .i64 mapPtr,
       .i64 slotBase, .i64 Pure.FX_SEED] tailPost := by
  have hk2 : 2 ≤ k := hinv.1
  have hk30 : k ≤ 30 := hinv.2.1
  have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
  have hcb_len :
      (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).length =
        2 ^ k + 8 :=
    mirrorCtrlBytes_length (by simp [hlc]) (pow2_ge4_cases hk2)
  let hash := Pure.fxHash key
  let tgtPos := Pure.probeGroupPos hash (2 ^ k) tgtStep
  have htgtPos_lt : tgtPos < 2 ^ k := by
    dsimp only [tgtPos, Pure.probeGroupPos]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  let tgtM8 := rrGroupSpecialMask ctrlEntries tgtPos
  obtain ⟨hlane_lt, hlane_bit, _⟩ := Pure.lowestSetBit8_spec htgtM8_ne
  let lane := Pure.lowestSetBit8 tgtM8
  let candIdx := (tgtPos + lane) % 2 ^ k
  have hcand_lt : candIdx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  ipm enter as [hctrl, hslots, hF]
  wp_steps
  have hlane_bv :
      BitVec.ofNat 64 (countLeadingZeros (reverseBits (Pure.expandByteMask tgtM8))) >>> 3 =
        BitVec.ofNat 64 lane := by
    rw [rr_reverseBits_eq_rbit64, rr_countLeadingZeros_eq_clz64,
        Pure.clz64_rbit64_expandByteMask_shr3]
  have hcand_bv :
      (BitVec.ofNat 64 tgtPos +
          (BitVec.ofNat 64 (countLeadingZeros (reverseBits (Pure.expandByteMask tgtM8))) >>> 3)) &&&
        BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 candIdx := by
    rw [hlane_bv, rr_and_mask_eq _ hk30]
    have hlane8 : lane < 8 := hlane_lt
    have htgt_ub : tgtPos < 2 ^ k := htgtPos_lt
    have hadd : (BitVec.ofNat 64 tgtPos + BitVec.ofNat 64 lane).toNat = tgtPos + lane := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [hadd]
  rw [hcand_bv]
  ipm have [hbc, hbackc] consuming hctrl by ptsTo_slice_ro candIdx 1
  wp_step
  ipm have hctrl from hyp hbackc with [hyp hbc]
  wp_steps
  have hbyte_c :
      (((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).drop candIdx).take 1).headD 0#8 =
        (ctrlEntries[candIdx]'(by omega)).ctrlByte := by
    rw [rr_list_take1_drop_headD _ (by omega)]
    exact rr_mirrorCtrlBytes_getElem_primary hk2 hlc hcand_lt
  rw [hbyte_c]
  have hbit31 :
      ((((ctrlEntries[candIdx]'(by omega)).ctrlByte.signExtend 32).zeroExtend 64).getLsbD 31) =
        (ctrlEntries[candIdx]'(by omega)).isSpecial := by
    rw [Pure.signExtend32_zeroExtend64_getLsbD_31, Pure.ctrlByte_getLsbD_7]
  wp_branch htbz
  · -- Bit 31 is 0 -> Block 19 (`buckets = 4` padding fallback!)
    have hnot_spec : (ctrlEntries[candIdx]'(by omega)).isSpecial = false := by
      have hb : ((((ctrlEntries[candIdx]'(by omega)).ctrlByte.signExtend 32).zeroExtend 64).getLsbD 31) = false := by
        simpa [BitVec.getLsbD] using htbz
      rw [← hbit31]; exact hb
    have hk_eq2 : k = 2 := by
      rcases pow2_ge4_cases hk2 with h4 | h8
      · exact rr_pow2_inj h4
      · exfalso
        have hgl : (Pure.groupLaneByte ctrlEntries tgtPos lane).getLsbD 7 = true := by
          have hbit' : (Pure.packMask8 (fun l => (Pure.groupLaneByte ctrlEntries tgtPos l).getLsbD 7)).getLsbD lane = true :=
            hlane_bit
          rw [Pure.packMask8_getLsbD _ hlane_lt] at hbit'
          exact hbit'
        rw [Pure.groupLaneByte_of_ge_eight (by omega)] at hgl
        have hget_eq :
            ctrlEntries[(tgtPos + lane) % ctrlEntries.length]'(Nat.mod_lt _ (by omega)) =
              ctrlEntries[candIdx]'(by omega) := by
          congr 1; simp [candIdx, hlc]
        rw [hget_eq, Pure.ctrlByte_getLsbD_7, hnot_spec] at hgl
        exact Bool.noConfusion hgl
    subst hk_eq2
    wp_steps
    ipm have [hgrp0, hback0] consuming hctrl by ptsTo_slice_ro0 8
    wp_step
    ipm have hctrl from hyp hback0 with [hyp hgrp0]
    wp_steps
    have hword0 :
        AsmCore.word64OfBytesLE
          ((Pure.mirrorCtrlBytes (2 ^ 2) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).take 8) 0 =
          Pure.leWord64 (Pure.mirrorCtrlBytes (2 ^ 2) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) 0 := by
      have h := rr_asmWord64_take_drop
        (bs := Pure.mirrorCtrlBytes (2 ^ 2) (ctrlEntries.map Pure.BucketEntry.ctrlByte))
        (off := 0) (by omega)
      rwa [List.drop_zero] at h
    rw [hword0, rr_evalCmltZero8b_eq_pure, rr_cmlt_mirrorCtrlBytes_eq (by decide) hlc (by decide)]
    obtain ⟨hfb_lt, hfb_spec⟩ := Pure.RehashInPlaceInv_four_fallback hinv
    rw [rr_reverseBits_eq_rbit64, rr_countLeadingZeros_eq_clz64,
        Pure.clz64_rbit64_expandByteMask_shr3]
    wp_jump
    ipm goal apply by rehash_blk13_wp (Frame := Frame) ctrl mapPtr fcBv itemsBv key val 2 scanIdx
      (Pure.lowestSetBit8 (rrGroupSpecialMask ctrlEntries 0)) tgtStep mapM ctrlEntries slots
      hinv hscan hfb_lt hdel_scan hslot_kv hfb_spec htgt_lt htgt_prev (Or.inl rfl) hdone hswap
    ipm frame [hctrl, hslots, hF]
  · -- Bit 31 is 1 -> Block 13 directly with `candIdx`
    have hcand_spec : (ctrlEntries[candIdx]'(by omega)).isSpecial = true := by
      have hb : ((((ctrlEntries[candIdx]'(by omega)).ctrlByte.signExtend 32).zeroExtend 64).getLsbD 31) ≠ false := by
        simpa [BitVec.getLsbD] using htbz
      rw [hbit31] at hb
      cases hsp : (ctrlEntries[candIdx]'(by omega)).isSpecial
      · exact False.elim (hb hsp)
      · rfl
    ipm goal apply by rehash_blk13_wp (Frame := Frame) ctrl mapPtr fcBv itemsBv key val k scanIdx candIdx tgtStep mapM
      ctrlEntries slots hinv hscan hcand_lt hdel_scan hslot_kv hcand_spec htgt_lt htgt_prev
      (Or.inr ⟨lane, hlane_lt, rfl⟩) hdone hswap
    ipm frame [hctrl, hslots, hF]

/-- Inner rehash-at-`scanIdx` loop (Block 10 -> `rehash_probe_loop_wp` -> `rehash_blk12_wp`)
    by structural recursion on `delCount = ctrlEntries.countP isDeleted`. -/
private theorem rehash_slot_loop_wp {onExit : ProcessOutcome → Prop}
    {cfg : VDec.V2.CallCfg} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    {Frame : SepProp}
    (ctrl mapPtr fcBv itemsBv : BitVec 64)
    (k scanIdx : Nat) (mapM : Pure.AssocMap)
    (hdone : ∀ (ctrlEntries' : List Pure.BucketEntry) (slots' : List (Option (BitVec 64 × BitVec 64))),
      Pure.RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM →
      (ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map Pure.BucketEntry.ctrlByte)) ∗
        TableOptSlotsOwn ctrl slots' ∗ Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 21
        [.i64 (BitVec.ofNat 64 scanIdx), .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 fcBv, .i64 itemsBv,
         .i64 mapPtr, .i64 ctrl, .i64 Pure.FX_SEED, .i64 0xff#64] tailPost) :
    ∀ (delCount : Nat) (ctrlEntries : List Pure.BucketEntry)
      (slots : List (Option (BitVec 64 × BitVec 64)))
      (hinv : Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM)
      (hscan : scanIdx < 2 ^ k),
      ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = .deleted →
      ctrlEntries.countP Pure.BucketEntry.isDeleted = delCount →
      let maskBv := BitVec.ofNat 64 (2 ^ k - 1)
      let slotBase := ctrl - (BitVec.ofNat 64 scanIdx <<< 4)
      let slotPtr := bucketSlotAddr ctrl scanIdx
      let ctrlBs := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)
      (ptsTo ctrl .full ctrlBs ∗ TableOptSlotsOwn ctrl slots ∗ Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 10
        [.i64 slotBase, .i64 Pure.FX_SEED, .i64 maskBv, .i64 ctrl,
         .i64 (BitVec.ofNat 64 scanIdx), .i64 0xff#64, .i64 slotPtr,
         .i64 fcBv, .i64 itemsBv, .i64 mapPtr] tailPost
  | 0, ctrlEntries, _, hinv, hscan, hdel_scan, hdel_cnt => by
    have hpos : 0 < ctrlEntries.countP Pure.BucketEntry.isDeleted := by
      rw [List.countP_pos_iff]
      refine ⟨.deleted, ?_, rfl⟩
      have hm := List.getElem_mem (l := ctrlEntries) (n := scanIdx) (by have := hinv.2.2.1; omega)
      rwa [hdel_scan] at hm
    omega
  | delCount' + 1, ctrlEntries, slots, hinv, hscan, hdel_scan, hdel_cnt => by
    have hk2 : 2 ≤ k := hinv.1
    have hk30 : k ≤ 30 := hinv.2.1
    have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
    have hls : slots.length = 2 ^ k := hinv.2.2.2.1
    have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
    have hcb_len :
        (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).length =
          2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlc]) (pow2_ge4_cases hk2)
    have hslot_some : ∃ key val, slots[scanIdx]'(by omega) = some (key, val) := by
      have hcls := hinv.2.2.2.2.2.2.2.2.2 scanIdx (by omega) (by omega)
      rw [hdel_scan] at hcls
      cases h : slots[scanIdx]'(by omega) with
      | none => rw [h] at hcls; simp at hcls
      | some p => exact ⟨p.1, p.2, rfl⟩
    obtain ⟨key, val, hslot_kv⟩ := hslot_some
    let hash := Pure.fxHash key
    let h1Pos := hash.toNat % 2 ^ k
    have hh1_lt : h1Pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    obtain ⟨tgtStep, _, htgt_lt, htgt_some, htgt_prev⟩ :=
      Pure.RehashInPlaceInv_first_special_group hinv hash
    let tgtPos := Pure.probeGroupPos hash (2 ^ k) tgtStep
    let tgtM8 := rrGroupSpecialMask ctrlEntries tgtPos
    have htgtM8_ne : tgtM8 ≠ 0#8 := by
      obtain ⟨l, hl, hbit⟩ := htgt_some
      intro hz
      have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
      unfold tgtM8 rrGroupSpecialMask at hget
      rw [Pure.packMask8_getLsbD _ hl, hbit] at hget
      simp at hget
    -- Step Block 10: read `key` from `slots[scanIdx]`, compute `fxHash key`, probe group at `h1Pos`
    ipm enter as [hctrl, hslots, hF]
    wp_steps
    rw [rr_slot_addr_sub_eq ctrl (by omega)]
    have hfoc := tableOptSlotsOwn_focus ctrl slots (idx := scanIdx) (by omega)
    ipm have [hsScan, hhole] consuming hslots by Entails.of_eq hfoc
    rw [hslot_kv]
    dsimp only [optToBucketEntry, BucketSlotOwn]
    ipm have [hsk, hsv] consuming hsScan by
      Entails.of_eq (rr_ptsTo16_split_u64_pair (bucketSlotAddr ctrl scanIdx) key val)
    wp_step
    ipm have hsScan consuming [hsk, hsv] by
      Entails.of_eq (rr_ptsTo16_split_u64_pair (bucketSlotAddr ctrl scanIdx) key val).symm
    have hunf := tableOptSlotsOwn_unfocus ctrl slots (idx := scanIdx) (by omega) (some (key, val))
    have hset_same : slots.set scanIdx (some (key, val)) = slots := by
      rw [← hslot_kv, List.set_getElem_self]
    rw [hset_same] at hunf
    ipm have hslots consuming [hsScan, hhole] by Entails.of_eq hunf
    wp_steps
    have hfx_eq : (key * Pure.FX_SEED) ^^^ ((key * Pure.FX_SEED) >>> 32) = Pure.fxHash key := rfl
    try rw [hfx_eq]
    try rw [rr_fxHash_eq]
    have hh1_bv : Pure.fxHash key &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 h1Pos :=
      rr_and_mask_eq (Pure.fxHash key) hk30
    rw [hh1_bv]
    clear hfx_eq hh1_bv hfoc hunf hset_same
    have hgrp_len :
        (((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).drop h1Pos).take 8).length = 8 := by
      rw [List.length_take, List.length_drop, hcb_len]
      have hle : 8 ≤ 2 ^ k + 8 - h1Pos := by
        have hlt : h1Pos < 2 ^ k := hh1_lt
        generalize h1Pos = p at hlt ⊢
        omega
      exact Nat.min_eq_left hle
    have hgrp_bnd : h1Pos + 8 ≤
        (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).length := by
      rw [hcb_len]
      have hlt : h1Pos < 2 ^ k := hh1_lt
      generalize h1Pos = p at hlt ⊢
      omega
    ipm have [hgrp, hback] consuming hctrl by ptsTo_slice_ro h1Pos 8 hgrp_bnd
    wp_step
    clear hgrp_len hgrp_bnd
    ipm have hctrl from hyp hback with [hyp hgrp]
    wp_steps
    have hword_h1 :
        AsmCore.word64OfBytesLE
          (((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).drop h1Pos).take 8) 0 =
          Pure.leWord64 (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) h1Pos :=
      rr_asmWord64_take_drop (by
        rw [hcb_len]; have hlt : h1Pos < 2 ^ k := hh1_lt; generalize h1Pos = p at hlt ⊢; omega)
    rw [hword_h1, rr_evalCmltZero8b_eq_pure, rr_cmlt_mirrorCtrlBytes_eq hk2 hlc hh1_lt]
    -- Helper closing Block 12 by passing `hdone` and recursive call as `hswap`
    have hclose12 := rehash_blk12_wp (Frame := Frame) ctrl mapPtr fcBv itemsBv key val k scanIdx tgtStep mapM
      ctrlEntries slots hinv hscan hdel_scan hslot_kv htgt_lt htgtM8_ne htgt_prev hdone
      (fun ctrlEntries' slots' hinv' hdel_getD hdel_dec => by
        have hdel' : ctrlEntries'[scanIdx]'(by have := hinv'.2.2.1; omega) = .deleted := by
          rw [List.getElem?_eq_getElem (by have := hinv'.2.2.1; omega), Option.getD_some] at hdel_getD
          exact hdel_getD
        exact rehash_slot_loop_wp (Frame := Frame) ctrl mapPtr fcBv itemsBv k scanIdx mapM hdone
          delCount' ctrlEntries' slots' hinv' hscan hdel' (by omega))
    cases hts : tgtStep with
    | zero =>
      have hpos0 : h1Pos = tgtPos := by
        dsimp only [h1Pos, hash, tgtPos]; rw [hts, Pure.probeGroupPos_zero]
      have hm8_0 : rrGroupSpecialMask ctrlEntries h1Pos = tgtM8 := by
        dsimp only [tgtM8]; rw [hpos0]
      have hexp_ne : Pure.expandByteMask (rrGroupSpecialMask ctrlEntries h1Pos) ≠ 0#64 := by
        rw [hm8_0]
        intro hz; exact htgtM8_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
      wp_branch hz
      · exfalso; exact hexp_ne (eq_of_beq hz)
      · wp_steps
        wp_jump
        rw [hm8_0]
        have h12 :
            (ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) ∗
              TableOptSlotsOwn ctrl slots ∗ Frame) ⊢
            VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 12
              [.i64 (Pure.expandByteMask tgtM8), .i64 (BitVec.ofNat 64 h1Pos),
               .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl, .i64 (BitVec.ofNat 64 scanIdx),
               .i64 (BitVec.ofNat 64 h1Pos), .i64 (key * Pure.FX_SEED), .i64 0xff#64,
               .i64 (bucketSlotAddr ctrl scanIdx), .i64 fcBv, .i64 itemsBv, .i64 mapPtr,
               .i64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4)), .i64 Pure.FX_SEED] tailPost :=
          congrArg (fun p : Nat =>
            (ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) ∗
              TableOptSlotsOwn ctrl slots ∗ Frame) ⊢
            VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 12
              [.i64 (Pure.expandByteMask tgtM8), .i64 (BitVec.ofNat 64 p),
               .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl, .i64 (BitVec.ofNat 64 scanIdx),
               .i64 (BitVec.ofNat 64 h1Pos), .i64 (key * Pure.FX_SEED), .i64 0xff#64,
               .i64 (bucketSlotAddr ctrl scanIdx), .i64 fcBv, .i64 itemsBv, .i64 mapPtr,
               .i64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4)), .i64 Pure.FX_SEED] tailPost) hpos0.symm ▸ hclose12
        ipm goal apply by h12
        ipm frame [hctrl, hslots, hF]
    | succ remSteps =>
      have hm8_0 : rrGroupSpecialMask ctrlEntries h1Pos = 0#8 := by
        apply BitVec.eq_of_getLsbD_eq; intro l hl
        unfold rrGroupSpecialMask
        rw [Pure.packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
        have h0 : h1Pos = Pure.probeGroupPos hash (2 ^ k) 0 := (Pure.probeGroupPos_zero _ _).symm
        rw [h0, htgt_prev 0 l (by omega) hl]
      have hexp0 : Pure.expandByteMask (rrGroupSpecialMask ctrlEntries h1Pos) = 0#64 := by
        rw [hm8_0]; rfl
      wp_branch hz
      · wp_steps
        wp_jump
        rw [show BitVec.zeroExtend 64 8#32 = BitVec.ofNat 64 (8 * (0 + 1)) from rfl]
        have hprobe := rehash_probe_loop_wp (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase)
          (post := post) (tailPost := tailPost) (Frame := TableOptSlotsOwn ctrl slots ∗ Frame)
          ctrl mapPtr fcBv itemsBv (bucketSlotAddr ctrl scanIdx)
          (ctrl - (BitVec.ofNat 64 scanIdx <<< 4)) key k scanIdx tgtStep ctrlEntries
          hk2 hk30 hlc htgt_lt htgt_some htgt_prev remSteps 0 (by omega)
        rw [Pure.probeGroupPos_zero] at hprobe
        ipm goal apply by hprobe
        ipm frame [hctrl, hslots, hF]
        ipm intro [hctrl', [hslots', hF']]
        ipm goal apply by hclose12
        ipm frame [hctrl', hslots', hF']
      · exfalso
        rw [hexp0] at hz
        simp at hz

/-- Outer scan loop (Blocks 22, 21, 23 -> `rehash_slot_loop_wp` -> 25 -> 26 -> 49) by structural
    recursion on `rem = 2^k - scanIdx`. Finishes at Block 25 writing `growthLeft = fc - items`. -/
private theorem rehash_outer_loop_wp {onExit : ProcessOutcome → Prop}
    {cfg : VDec.V2.CallCfg} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    {Frame : SepProp}
    (ctrl mapPtr fcBv itemsBv oldGl : BitVec 64)
    (k : Nat) (mapM : Pure.AssocMap) :
    ∀ (rem scanIdx : Nat) (ctrlEntries : List Pure.BucketEntry)
      (slots : List (Option (BitVec 64 × BitVec 64))),
      1 ≤ rem →
      scanIdx + rem = 2 ^ k →
      Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM →
      let maskBv := BitVec.ofNat 64 (2 ^ k - 1)
      let ctrlBs := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)
      (ptsTo ctrl .full ctrlBs ∗ TableOptSlotsOwn ctrl slots ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 oldGl) ∗ Frame ∗
        (∀ₛ (ctrlEntriesF : List Pure.BucketEntry) (slotsF : List (Option (BitVec 64 × BitVec 64))),
          ⌜Pure.RehashInPlaceInv k ctrlEntriesF slotsF (2 ^ k) mapM⌝ -∗
          ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntriesF.map Pure.BucketEntry.ctrlByte)) -∗
          TableOptSlotsOwn ctrl slotsF -∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 (fcBv - itemsBv)) -∗
          Frame -∗
          post [.i64 0xffffffffffffffff#64])) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 22
        [.i64 ctrl, .i64 (BitVec.ofNat 64 scanIdx), .i64 maskBv, .i64 fcBv,
         .i64 itemsBv, .i64 mapPtr, .i64 Pure.FX_SEED, .i64 0xff#64] tailPost
  | 0, _, _, _, hrem1, _, _ => by omega
  | rem' + 1, scanIdx, ctrlEntries, slots, _, hsum, hinv => by
    have hk2 : 2 ≤ k := hinv.1
    have hk30 : k ≤ 30 := hinv.2.1
    have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
    have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
    have hscan : scanIdx < 2 ^ k := by omega
    have hcb_len :
        (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).length =
          2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlc]) (pow2_ge4_cases hk2)
    have hblk21 :
        ∀ (ctrlEntries' : List Pure.BucketEntry) (slots' : List (Option (BitVec 64 × BitVec 64))),
          Pure.RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM →
          (ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map Pure.BucketEntry.ctrlByte)) ∗
            TableOptSlotsOwn ctrl slots' ∗
            ptsTo (mapPtr + 16#64) .full (leBytes64 oldGl) ∗ Frame ∗
            (∀ₛ (ctrlEntriesF : List Pure.BucketEntry) (slotsF : List (Option (BitVec 64 × BitVec 64))),
              ⌜Pure.RehashInPlaceInv k ctrlEntriesF slotsF (2 ^ k) mapM⌝ -∗
              ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntriesF.map Pure.BucketEntry.ctrlByte)) -∗
              TableOptSlotsOwn ctrl slotsF -∗
              ptsTo (mapPtr + 16#64) .full (leBytes64 (fcBv - itemsBv)) -∗
              Frame -∗
              post [.i64 0xffffffffffffffff#64])) ⊢
          VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 21
            [.i64 (BitVec.ofNat 64 scanIdx), .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 fcBv,
             .i64 itemsBv, .i64 mapPtr, .i64 ctrl, .i64 Pure.FX_SEED, .i64 0xff#64] tailPost := by
      intro ctrlEntries' slots' hinv'
      ipm enter as [hctrl, hslots, hgl, hF, hcont]
      wp_steps
      by_cases hrem0 : rem' = 0
      · have hlast : scanIdx = 2 ^ k - 1 := by omega
        have heq_cond :
            ConditionHolds .EQ (subPState (BitVec.ofNat 64 scanIdx) (BitVec.ofNat 64 (2 ^ k - 1))) = true := by
          rw [hlast, conditionHolds_EQ_subPState]; simp
        wp_branch heq
        · wp_steps
          wp_jump
          wp_steps
          wp_jump
          wp_steps
          wp_ret_raw
          have hinvF : Pure.RehashInPlaceInv k ctrlEntries' slots' (2 ^ k) mapM := by
            rw [show scanIdx + 1 = 2 ^ k by omega] at hinv'; exact hinv'
          ipm have hcont from hyp hcont with [val ctrlEntries', val slots', proof hinvF, hyp hctrl, hyp hslots, hyp hgl, hyp hF]
          ipm goal exact hcont
        · exfalso; rw [heq_cond] at heq; exact Bool.noConfusion heq
      · have hne_last : BitVec.ofNat 64 scanIdx ≠ BitVec.ofNat 64 (2 ^ k - 1) := by
          intro heq
          have h := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
          omega
        have heq_cond :
            ConditionHolds .EQ (subPState (BitVec.ofNat 64 scanIdx) (BitVec.ofNat 64 (2 ^ k - 1))) = false := by
          rw [conditionHolds_EQ_subPState]; simp [hne_last]
        wp_branch heq
        · exfalso; rw [heq_cond] at heq; exact Bool.noConfusion heq
        · have hadd1 : BitVec.ofNat 64 scanIdx + 1#64 = BitVec.ofNat 64 (scanIdx + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            omega
          rw [hadd1]
          ipm goal apply by rehash_outer_loop_wp (Frame := Frame) ctrl mapPtr fcBv itemsBv oldGl k mapM
            rem' (scanIdx + 1) ctrlEntries' slots' (by omega) (by omega) hinv'
          ipm frame!
    ipm enter as [hctrl, hslots, hgl, hF, hcont]
    wp_steps
    ipm have [hb, hback] consuming hctrl by ptsTo_slice_ro scanIdx 1
    wp_step
    ipm have hctrl from hyp hback with [hyp hb]
    wp_steps
    have hbyte_s :
        (((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).drop scanIdx).take 1).headD 0#8 =
          (ctrlEntries[scanIdx]'(by omega)).ctrlByte := by
      rw [rr_list_take1_drop_headD _ (by omega)]
      exact rr_mirrorCtrlBytes_getElem_primary hk2 hlc hscan
    rw [hbyte_s]
    cases hce : ctrlEntries[scanIdx]'(by omega) with
    | deleted =>
      have hne_f :
          ConditionHolds .NE (subPState (Pure.BucketEntry.deleted.ctrlByte.zeroExtend 32) 0x80#32) = false := by
        decide
      wp_branch hne
      · exfalso; rw [hne_f] at hne; exact Bool.noConfusion hne
      · wp_steps
        wp_jump
        try rw [rr_slot_addr_orn_eq ctrl (by omega)]
        try rw [rr_slot_addr_not_eq ctrl (by omega)]
        ipm goal apply by rehash_slot_loop_wp
          (Frame := ptsTo (mapPtr + 16#64) .full (leBytes64 oldGl) ∗ Frame ∗
            (∀ₛ (ctrlEntriesF : List Pure.BucketEntry) (slotsF : List (Option (BitVec 64 × BitVec 64))),
              ⌜Pure.RehashInPlaceInv k ctrlEntriesF slotsF (2 ^ k) mapM⌝ -∗
              ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntriesF.map Pure.BucketEntry.ctrlByte)) -∗
              TableOptSlotsOwn ctrl slotsF -∗
              ptsTo (mapPtr + 16#64) .full (leBytes64 (fcBv - itemsBv)) -∗
              Frame -∗
              post [.i64 0xffffffffffffffff#64]))
          ctrl mapPtr fcBv itemsBv k scanIdx mapM hblk21
          (ctrlEntries.countP Pure.BucketEntry.isDeleted) ctrlEntries slots
          hinv hscan hce rfl
        ipm frame [hctrl, hslots, hgl, hF, hcont]
    | empty =>
      have hne_t :
          ConditionHolds .NE (subPState (Pure.BucketEntry.empty.ctrlByte.zeroExtend 32) 0x80#32) = true := by
        decide
      wp_branch hne
      · have hinv' := Pure.RehashInPlaceInv_step_skip hinv hscan (by rw [hce]; simp)
        ipm goal apply by hblk21 ctrlEntries slots hinv'
        ipm frame!
      · exfalso; rw [hne_t] at hne; exact Bool.noConfusion hne
    | full kf vf =>
      have hne_t :
          ConditionHolds .NE (subPState ((Pure.BucketEntry.full kf vf).ctrlByte.zeroExtend 32) 0x80#32) = true := by
        rw [conditionHolds_NE_subPState]
        have hne32 : (Pure.h2Tag kf).zeroExtend 32 ≠ 0x80#32 := fun heq => by
          have h7 := congrArg (fun x : BitVec 32 => x.getLsbD 7) heq
          simp at h7
        simpa [Pure.BucketEntry.ctrlByte] using hne32
      wp_branch hne
      · have hinv' := Pure.RehashInPlaceInv_step_skip hinv hscan (by rw [hce]; simp)
        ipm goal apply by hblk21 ctrlEntries slots hinv'
        ipm frame!
      · exfalso; rw [hne_t] at hne; exact Bool.noConfusion hne

/-- Full `rehash_in_place` branch starting at Block 4 (allocated table with
    `mapM.length + 1 ≤ fullCapacity (2^k0) / 2`). -/
theorem rehash_in_place_branch_wp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    (mapPtr : BitVec 64) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (mapM : CliMap)
    (k0 netBudget liveUsed : Nat) (sc : Bool)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (MuslRust.memmoveSpec .full dstBs srcBs))
    (hk0_2 : 2 ≤ k0) (hk0_30 : k0 ≤ 30) (hlen0 : entries.length = 2 ^ k0)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hinv_old : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hbud_le : liveUsed ≤ netBudget)
    (hbud_old : liveTableCost entries ≤ liveUsed)
    (hrehash_fit : mapM.length + 1 ≤ Pure.fullCapacity (2 ^ k0) / 2)
    (hpost :
      (∃ₛ (entries₁ : List Pure.BucketEntry) (h₁ : RawMapHdr),
        ⌜entries₁ ≠ [] ∧
          0 < h₁.growthLeft.toNat ∧
          entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
          liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
          mapPtr ≠ 0#64 ∧
          mapPtr.toNat % 8 = 0 ∧
          mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          Pure.SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
          Pure.RefinesAssocMap entries₁ mapM⌝ ∗
        rawMapHdrOwn mapPtr .full h₁ ∗
        TableBackingOwn m.Block h₁ entries₁ ∗
        ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
          (liveTableCount entries₁) sc) ⊢ post [.i64 0xffffffffffffffff#64]) :
    let mcs := 96 + Nat.max m.mallocStackNeed m.freeStackNeed
    let cfg := VDec.V2.CallCfg.ofFn pl hbReserveRehashMachCFG hbReserveRehashHints mcs .sysv
    (ctx ∗ rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn m.Block h entries ∗
      ta.Pool netBudget liveUsed (liveTableCount entries) sc) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 4
        [.i64 (BitVec.ofNat 64 (2 ^ k0)), .i64 (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0))),
         .i64 (BitVec.ofNat 64 mapM.length), .i64 mapPtr,
         .i64 (BitVec.ofNat 64 (2 ^ k0) >>> 3), .i64 (BitVec.ofNat 64 (2 ^ k0 - 1))] tailPost := by
  intro mcs cfg
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk0_2 hk0_30
  have hne_ent : entries ≠ [] := fun hn => by rw [hn] at hlen0; simp at hlen0; omega
  have hfc_lt := rr_fullCapacity_pow2_lt_u64 hk0_2 hk0_30
  have hitems_len : mapM.length = h.items.toNat :=
    (Pure.SwissTableInv_items_eq_length hinv_old href_old).symm
  have hmlen_lt : mapM.length < Pure.fullCapacity (2 ^ k0) := by omega
  have hsym3 : cfg.symAddr 3 = pl.symAddr "memmove" := hbReserveRehash_symAddr_3 pl mcs
  have ⟨k', _, _, hlen', hrip0⟩ :=
    Pure.RehashInPlaceInv_of_swissTableInv hinv_old href_old hne_ent
  have hk'_eq : k' = k0 := rr_pow2_inj (hlen'.symm.trans hlen0)
  subst k'
  let initCtrlEntries := entries.map Pure.rehashInitCtrlEntry
  let initSlots := entries.map Pure.BucketEntry.kv?
  have hinit_mir_eq :
      Pure.mirrorCtrlBytes (2 ^ k0) (initCtrlEntries.map Pure.BucketEntry.ctrlByte) =
        Pure.mirrorCtrlBytes (2 ^ k0) ((entries.map Pure.BucketEntry.ctrlByte).map Pure.rehashCtrlByte) := by
    dsimp only [initCtrlEntries]
    rw [Pure.map_ctrlByte_rehashInitCtrlEntry]
  ipm enter as [pers hctx, [hhdr, [hback, hpool]]]
  ipm have [pure hbp, [hblk, [hbuckets, hctrl]]] consuming hback by
    rr_tableBackingOwn_open_nonempty m.Block h entries hne_ent
  rcases hbp with ⟨hmask_eq, _, hitems_eq, hptr_ne, hptr_al, hctrl_nat, hptr_uva, hptr_u64⟩
  rw [hlen0] at hmask_eq hptr_ne hptr_al hctrl_nat hptr_uva hptr_u64 ⊢
  have hctrl_bnd : h.ctrl.toNat + (2 ^ k0 + 8) ≤ 2 ^ 64 := by
    unfold Pure.tableAllocBytes at hptr_u64; omega
  have hcb_orig_len :
      (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)).length = 2 ^ k0 + 8 :=
    mirrorCtrlBytes_length (by simp [hlen0]) (pow2_ge4_cases hk0_2)
  wp_steps
  wp_branch hz
  · exfalso
    have h0 := eq_of_beq hz
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change 2 ^ k0 = 0 at this
    omega
  · have hhdr_open : rawMapHdrOwn mapPtr .full h ⊢
        ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
        ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
        ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) := Entails.rfl
    ipm have [hhdr0, [hhdr1, [hhdr2, hhdr3]]] consuming hhdr by hhdr_open
    wp_steps
    wp_jump
    have hblk9 :
        (ptsTo h.ctrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (initCtrlEntries.map Pure.BucketEntry.ctrlByte)) ∗
          TableBucketsOwn h.ctrl entries ∗
          ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
          ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
          ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
          m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc) ⊢
        VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 9
          [.i64 h.ctrl, .i64 (BitVec.ofNat 64 (2 ^ k0 - 1)),
           .i64 (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0))),
           .i64 (BitVec.ofNat 64 mapM.length), .i64 mapPtr] tailPost := by
      ipm enter as [hctrl9, [hbuckets9, [hh0, [hh1, [hh2, [hh3, [hblk9, hpool9]]]]]]]
      wp_steps
      wp_jump
      have hseed_eq :
          ((((((0xa95#64 &&& 0xffffffff0000ffff#64) ||| 0x27220000#64) &&&
                0xffff0000ffffffff#64) ||| 0xc1b700000000#64) &&&
              0xffffffffffff#64) ||| 0x517c000000000000#64 : BitVec 64) = Pure.FX_SEED := rfl
      rw [hseed_eq, show BitVec.zeroExtend 64 0xff#32 = 0xff#64 from rfl]
      ipm have hslots9 consuming hbuckets9 by Entails.of_eq (tableBucketsOwn_eq_optSlotsOwn h.ctrl entries)
      ipm goal apply by rehash_outer_loop_wp
        (Frame := ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
          ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
          ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
          m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc)
        h.ctrl mapPtr
        (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0))) (BitVec.ofNat 64 mapM.length)
        h.growthLeft k0 mapM (2 ^ k0) 0 initCtrlEntries initSlots (by omega) (by omega) hrip0
      ipm frame [hctrl9, hslots9, hh2, hh0, hh1, hh3, hblk9, hpool9]
      ipm intro ctrlEntriesF, slotsF, pure hinvF, hctrlF, hslotsF, hglF, [hh0', [hh1', [hh3', [hblk', hpool']]]]
      obtain ⟨hslots_eq, hdel0, hswissF, hrefF⟩ := Pure.RehashInPlaceInv_finish hinvF
      have hlcF : ctrlEntriesF.length = 2 ^ k0 := hinvF.2.2.1
      have hneF : ctrlEntriesF ≠ [] := fun hn => by rw [hn] at hlcF; simp at hlcF; omega
      have hfc_sub_eq :
          BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) - BitVec.ofNat 64 mapM.length =
            BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) - mapM.length) := by
        apply BitVec.eq_of_toNat_eq
        have hle : BitVec.ofNat 64 mapM.length ≤ BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
      rw [hfc_sub_eq]
      let h1 : RawMapHdr :=
        { ctrl := h.ctrl
          bucketMask := h.bucketMask
          growthLeft := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) - mapM.length)
          items := h.items }
      have hgl1_nat : h1.growthLeft.toNat = Pure.fullCapacity (2 ^ k0) - mapM.length := by
        dsimp only [h1]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hcost_same : liveTableCost ctrlEntriesF = liveTableCost entries := by
        unfold liveTableCost
        rw [List.isEmpty_eq_false_iff.mpr hneF, List.isEmpty_eq_false_iff.mpr hne_ent, hlcF, hlen0]
      have hcnt_same : liveTableCount ctrlEntriesF = liveTableCount entries := by
        unfold liveTableCount
        rw [List.isEmpty_eq_false_iff.mpr hneF, List.isEmpty_eq_false_iff.mpr hne_ent]
      ipm have hbucketsF consuming hslotsF by
        Entails.of_eq (optSlotsOwn_eq_tableBucketsOwn_of_no_deleted h.ctrl hslots_eq hdel0)
      ipm goal apply by hpost
      ipm goal exists ctrlEntriesF, h1
      ipm goal split
      · exact ⟨hneF, by rw [hgl1_nat]; omega, hdel0, by rw [hcost_same]; omega,
          hmap_ne, hmap_al, hmap_bnd, by rw [hgl1_nat, ← hitems_len]; exact hswissF, hrefF⟩
      · ipm goal split left [hh0', hh1', hglF, hh3']
        · ipm ctx unfold [rawMapHdrOwn, ptsToU64]; dsimp only [h1]; ipm frame!
        · ipm goal split left [hblk', hbucketsF, hctrlF]
          · ipm goal apply by rr_tableBackingOwn_close_nonempty m.Block h1 ctrlEntriesF hneF
            dsimp only [h1]
            rw [hlcF]
            ipm goal split
            · exact ⟨hmask_eq, by rw [hgl1_nat], hitems_eq, hptr_ne, hptr_al, hctrl_nat, hptr_uva, hptr_u64⟩
            · ipm frame!
          · rw [hcost_same, hcnt_same, Nat.sub_add_cancel hbud_old]
            ipm goal exact hpool'
    rcases pow2_ge4_cases hk0_2 with h4 | h8
    · have hk2_eq : k0 = 2 := rr_pow2_inj h4
      subst hk2_eq
      have hcnt4 :
          (if ConditionHolds .EQ (logicalPState (BitVec.ofNat 64 (2 ^ 2) &&& 7#64)) = true
           then BitVec.ofNat 64 (2 ^ 2) >>> 3
           else (BitVec.ofNat 64 (2 ^ 2) >>> 3) + 1#64) = BitVec.ofNat 64 1 := by decide
      rw [hcnt4]
      let origBs := Pure.mirrorCtrlBytes (2 ^ 2) (entries.map Pure.BucketEntry.ctrlByte)
      have horig_len : origBs.length = 2 ^ 2 + 8 := hcb_orig_len
      have horig_eq : origBs = (origBs.take 0).map Pure.rehashCtrlByte ++ origBs.drop 0 := by simp
      have hconv4 := rehash_convert_loop_wp (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase)
        (post := post) (tailPost := tailPost) h.ctrl (BitVec.ofNat 64 (2 ^ 2)) mapPtr
        (BitVec.ofNat 64 (2 ^ 2 - 1)) (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ 2)))
        (BitVec.ofNat 64 mapM.length) origBs 1 0 origBs (by decide) (by omega) (by omega) horig_eq
      rw [BitVec.add_zero] at hconv4
      ipm goal apply by hconv4
      ipm frame [hctrl]
      ipm intro hctrl1
      wp_steps
      have hcc4 : ConditionHolds .CC (subPState (BitVec.ofNat 64 (2 ^ 2)) 8#64) = true := by decide
      wp_branch hcc
      · wp_steps
        let step1 := (origBs.take 8).map Pure.rehashCtrlByte ++ origBs.drop 8
        have hstep1_len : step1.length = 12 := by
          dsimp only [step1]; rw [List.length_append, List.length_map, List.length_take, List.length_drop]
          omega
        have hsp1 : step1 = step1.take 8 ++ step1.drop 8 := (List.take_append_drop 8 step1).symm
        have hsp2 : step1.take 8 = step1.take 4 ++ (step1.take 8).drop 4 := by
          have h := (List.take_append_drop 4 (step1.take 8)).symm
          rwa [List.take_take] at h
        have hpts_split :
            ptsTo h.ctrl .full step1 =
              (ptsTo h.ctrl .full (step1.take 4) ∗
                ptsTo (h.ctrl + 4#64) .full ((step1.take 8).drop 4) ∗
                ptsTo (h.ctrl + 8#64) .full (step1.drop 8)) := by
          conv => lhs; rw [hsp1]
          rw [ptsTo_append (by simp [hstep1_len]), show (step1.take 8).length = 8 by simp [hstep1_len]]
          conv => lhs; arg 1; rw [hsp2]
          rw [ptsTo_append (by simp [hstep1_len]), show (step1.take 4).length = 4 by simp [hstep1_len],
              sepConj_assoc]
        ipm have [hsrc4, [hmid4, hdst4]] consuming hctrl1 by Entails.of_eq hpts_split
        have hmmV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memmove")
            (rrMemmoveCallSpec (step1.drop 8) (step1.take 4)) :=
          fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
            (hmemmove (step1.drop 8) (step1.take 4))
        ipm have pers hmmSpec consuming hctx by hsym3 ▸ hmmV2
        wp_call (rrMemmoveCallSpec (step1.drop 8) (step1.take 4))
        ipm ctx clear [hmmSpec]
        ipm ctx unfold [rrMemmoveCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
        ipm goal split left [hdst4, hsrc4]
        · ipm goal split
          · rw [show BitVec.ofNat 64 (2 ^ 2 - 1) + 1#64 = 4#64 from rfl]
            exact ⟨by simp [hstep1_len], by simp [hstep1_len],
              by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
                     Nat.mod_eq_of_lt (by omega)]; change h.ctrl.toNat + 8 + 4 ≤ 2 ^ 64; omega,
              by change h.ctrl.toNat + 4 ≤ 2 ^ 64; omega⟩
          · ipm frame!
        ipm intro _, hMMPost
        ipm have [hdst4', [hsrc4', _]] from hyp hMMPost
        have hpts_join :
            (ptsTo h.ctrl .full (step1.take 4) ∗
              ptsTo (h.ctrl + 4#64) .full ((step1.take 8).drop 4) ∗
              ptsTo (h.ctrl + 8#64) .full (step1.take 4)) =
              ptsTo h.ctrl .full (step1.take 8 ++ step1.take 4) := by
          rw [ptsTo_append (by simp [hstep1_len]), show (step1.take 8).length = 8 by simp [hstep1_len]]
          conv => rhs; arg 1; rw [hsp2]
          rw [ptsTo_append (by simp [hstep1_len]), show (step1.take 4).length = 4 by simp [hstep1_len],
              sepConj_assoc]
        ipm have hctrl_fin consuming [hsrc4', hmid4, hdst4'] by Entails.of_eq hpts_join
        have hmir4 := Pure.mirrorCtrlBytes_four_rehash
          (primary := entries.map Pure.BucketEntry.ctrlByte) (by simp [hlen0])
        rw [show step1.take 8 ++ step1.take 4 =
            Pure.mirrorCtrlBytes (2 ^ 2) (initCtrlEntries.map Pure.BucketEntry.ctrlByte) from
            hmir4.trans hinit_mir_eq.symm]
        wp_steps
        wp_jump
        ipm goal apply by hblk9
        ipm frame!
      · exfalso; rw [hcc4] at hcc; exact Bool.noConfusion hcc
    · have hk3 : 3 ≤ k0 := by
        by_cases hlt : k0 < 3
        · have : k0 = 2 := by omega
          subst this; omega
        · omega
      have hdiv8 : 8 * (2 ^ k0 / 8) = 2 ^ k0 := by
        obtain ⟨d, rfl⟩ : ∃ d, k0 = d + 3 := ⟨k0 - 3, by omega⟩
        rw [Nat.pow_add, Nat.mul_div_cancel _ (by decide : 0 < 8), Nat.mul_comm]
      have hand0 : BitVec.ofNat 64 (2 ^ k0) &&& 7#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        change (2 ^ k0 &&& 7) = 0
        rw [← hdiv8, Nat.and_two_pow_sub_one_eq_mod _ 3]
        omega
      have heq_and : ConditionHolds .EQ (logicalPState (BitVec.ofNat 64 (2 ^ k0) &&& 7#64)) = true := by
        unfold ConditionHolds logicalPState
        simp [hand0]
      have hshr3 : BitVec.ofNat 64 (2 ^ k0) >>> 3 = BitVec.ofNat 64 (2 ^ k0 / 8) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
      simp only [heq_and, ↓reduceIte, hshr3]
      let origBs := Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)
      have horig_len : origBs.length = 2 ^ k0 + 8 := hcb_orig_len
      have horig_eq : origBs = (origBs.take 0).map Pure.rehashCtrlByte ++ origBs.drop 0 := by simp
      have hconv8 := rehash_convert_loop_wp (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase)
        (post := post) (tailPost := tailPost) h.ctrl (BitVec.ofNat 64 (2 ^ k0)) mapPtr
        (BitVec.ofNat 64 (2 ^ k0 - 1)) (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)))
        (BitVec.ofNat 64 mapM.length) origBs (2 ^ k0 / 8) 0 origBs
        (by omega) (by omega) (by omega) horig_eq
      rw [BitVec.add_zero] at hconv8
      ipm goal apply by hconv8
      ipm frame [hctrl]
      ipm intro hctrl1
      wp_steps
      have hcc_f : ConditionHolds .CC (subPState (BitVec.ofNat 64 (2 ^ k0)) 8#64) = false := by
        rw [conditionHolds_CC_subPState, decide_eq_false_iff_not, BitVec.lt_def,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        change ¬ 2 ^ k0 < 8
        omega
      wp_branch hcc
      · exfalso; rw [hcc_f] at hcc; exact Bool.noConfusion hcc
      · rw [Nat.zero_add, hdiv8]
        let prim := entries.map Pure.BucketEntry.ctrlByte
        have hprim_len : prim.length = 2 ^ k0 := by simp [prim, hlen0]
        have hne4 : 2 ^ k0 ≠ 4 := by omega
        have htake_orig : origBs.take (2 ^ k0) = prim := by
          dsimp only [origBs, Pure.mirrorCtrlBytes]
          simp only [hne4, ↓reduceIte]
          have ht := List.take_append_length (l₁ := prim) (l₂ := prim.take 8)
          rwa [hprim_len] at ht
        have hdrop_orig : origBs.drop (2 ^ k0) = prim.take 8 := by
          dsimp only [origBs, Pure.mirrorCtrlBytes]
          simp only [hne4, ↓reduceIte]
          have hd := List.drop_append_length (l₁ := prim) (l₂ := prim.take 8)
          rwa [hprim_len] at hd
        rw [htake_orig, hdrop_orig]
        let mapped := prim.map Pure.rehashCtrlByte
        have hmap_len : mapped.length = 2 ^ k0 := by simp [mapped, hprim_len]
        have hpts_sp :
            ptsTo h.ctrl .full (mapped ++ prim.take 8) =
              (ptsTo h.ctrl .full mapped ∗ ptsTo (h.ctrl + BitVec.ofNat 64 (2 ^ k0)) .full (prim.take 8)) := by
          rw [ptsTo_append (by rw [hmap_len, List.length_take, hprim_len]; omega), hmap_len]
        ipm have [hctrl_prim, hctrl_mir] consuming hctrl1 by Entails.of_eq hpts_sp
        ipm have [hfirst8, hback8] consuming hctrl_prim by ptsTo_slice_ro0 8
        wp_steps
        ipm have hctrl_prim from hyp hback8 with [hyp hfirst8]
        have hle8 : Arm64.leBytes64 (AsmCore.word64OfBytesLE (mapped.take 8) 0) = mapped.take 8 := by
          have h1 := rr_asmWord64_take_drop (bs := mapped) (off := 0) (by rw [hmap_len]; omega)
          rw [List.drop_zero] at h1
          rw [h1]
          have h2 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := mapped) (off := 0) (by rw [hmap_len]; omega)
          rwa [List.drop_zero] at h2
        rw [hle8]
        have hpts_jn :
            (ptsTo h.ctrl .full mapped ∗ ptsTo (h.ctrl + BitVec.ofNat 64 (2 ^ k0)) .full (mapped.take 8)) =
              ptsTo h.ctrl .full (mapped ++ mapped.take 8) := by
          rw [ptsTo_append (by rw [hmap_len, List.length_take, hmap_len]; omega), hmap_len]
        ipm have hctrl_fin consuming [hctrl_prim, hctrl_mir] by Entails.of_eq hpts_jn
        have hmir8 := Pure.mirrorCtrlBytes_ge_eight_rehash h8 hprim_len
        rw [show mapped ++ mapped.take 8 =
            Pure.mirrorCtrlBytes (2 ^ k0) (initCtrlEntries.map Pure.BucketEntry.ctrlByte) from
            hmir8.trans hinit_mir_eq.symm]
        wp_jump
        ipm goal apply by hblk9
        ipm frame!

end CaseStudies.Hashbrown.Proofs.V2

end

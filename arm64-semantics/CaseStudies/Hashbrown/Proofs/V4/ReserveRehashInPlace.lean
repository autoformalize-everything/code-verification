/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V4.ReserveRehashV4Base
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 `Shallow` Proof of `rehash_in_place` (`CaseStudies.Hashbrown.Proofs.V4.ReserveRehashInPlace`)

Verifies the tombstone-stripping `rehash_in_place` branch (Blocks `4..26`, `49`, `50`) of
`Generated.HbReserveRehashV4.hbReserveRehash_l2` using `ProofLib.V4.Shallow`:
- `WorldState SepProp` (`sepPropState`) with Origin 0 = 32B `.mut` `RawMapHdr`, Origin 1 = `.mut`
  `ctrl` (`2^k + 8` B), and `w.user` holding the contiguous bucket `FlatSlab` (`FlatFallback`).
- `RegionLiftTerm` + `regionLiftTerm_loop` for all four loops (`b6` SIMD control conversion,
  `b17..18` triangular probe, `b10..24` per-slot swap/move loop, and `b22..21` outer scan loop).
- `wpOps_call_world_summary` (`memmoveSummary`) on `buckets = 4` (`b50`), framing Origin 0 by `rfl`.
- `wpOps_load_flatSlab` / `wpOps_store_flatSlab` (`FlatSlabMatchesOptSlots`) for bucket reads,
  16B moves (`b24`), and 16B swaps (`b15`), repacked via `flatSlab_to_tableBucketsOwn` at return.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.HbReserveRehashV4

/-! ## 1. Helper State Predicate & Block-Argument Shorthands -/

public abbrev RipWorldOk (mapPtr ctrl : BitVec 64) (h : RawMapHdr) (k : Nat)
    (ctrlBs : Bytes) (Urest : SepProp) (s : FlatSlab) (w : WorldState SepProp) : Prop :=
  w.mem.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩] ∧
  w.mem.bytes 0 = rawMapHdrBytes h ∧
  w.mem.bytes 1 = ctrlBs ∧
  w.mem.WellSized ∧
  w.user = (Urest ∗ s.interp (L := rrAtomIpm))

private abbrev ripBlk10Args (mapPtr ctrl fcBv itemsBv : BitVec 64) (k scanIdx : Nat) : List Val :=
  [.int .w64 mapPtr, .int .w64 Pure.FX_SEED, .int .w64 itemsBv,
   .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
   .int .w64 ctrl, .int .w64 0xff#64,
   .int .w64 (bucketSlotAddr ctrl scanIdx), .int .w64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4))]

private abbrev ripBlk12Args (mapPtr ctrl fcBv itemsBv key : BitVec 64)
    (k scanIdx tgtPos : Nat) (tgtM8 : BitVec 8) : List Val :=
  [.int .w64 mapPtr, .int .w64 Pure.FX_SEED, .int .w64 itemsBv,
   .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
   .int .w64 ctrl, .int .w64 0xff#64,
   .int .w64 (bucketSlotAddr ctrl scanIdx), .int .w64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4)),
   .int .w64 (key * Pure.FX_SEED),
   .int .w64 (BitVec.ofNat 64 ((Pure.fxHash key).toNat % 2 ^ k)),
   .int .w64 (Pure.expandByteMask tgtM8),
   .int .w64 (BitVec.ofNat 64 tgtPos)]

private abbrev ripBlk13Args (mapPtr ctrl fcBv itemsBv key : BitVec 64)
    (k scanIdx newIdx : Nat) : List Val :=
  [.int .w64 mapPtr, .int .w64 Pure.FX_SEED, .int .w64 itemsBv,
   .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
   .int .w64 ctrl, .int .w64 0xff#64,
   .int .w64 (bucketSlotAddr ctrl scanIdx), .int .w64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4)),
   .int .w64 (key * Pure.FX_SEED),
   .int .w64 (BitVec.ofNat 64 ((Pure.fxHash key).toNat % 2 ^ k)),
   .int .w64 (BitVec.ofNat 64 newIdx)]

private abbrev ripBlk17Args (mapPtr ctrl fcBv itemsBv key : BitVec 64)
    (k scanIdx pos step : Nat) : List Val :=
  [.int .w64 mapPtr, .int .w64 Pure.FX_SEED, .int .w64 itemsBv,
   .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
   .int .w64 ctrl, .int .w64 0xff#64,
   .int .w64 (bucketSlotAddr ctrl scanIdx), .int .w64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4)),
   .int .w64 (key * Pure.FX_SEED),
   .int .w64 (BitVec.ofNat 64 ((Pure.fxHash key).toNat % 2 ^ k)),
   .int .w64 (BitVec.ofNat 64 pos),
   .int .w64 (BitVec.ofNat 64 (8 * (step + 1)))]

private abbrev ripBlk21Args (mapPtr ctrl fcBv itemsBv : BitVec 64) (k scanIdx : Nat) : List Val :=
  [.int .w64 mapPtr, .int .w64 Pure.FX_SEED, .int .w64 itemsBv,
   .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
   .int .w64 ctrl, .int .w64 0xff#64]

/-! ## 2. Block 6 SIMD Control-Byte Conversion Loop (`regionLiftTerm_loop`) -/

private theorem rehash_convert_loop_region {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr ctrl bucketsBv maskBv fcBv itemsBv : BitVec 64)
    (h : RawMapHdr) (k : Nat) (bs : Bytes) (U : SepProp)
    (hctrl_nw : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hbs_len : bs.length = 2 ^ k + 8) (hbs64 : bs.length < 2 ^ 64)
    (totalBytes : Nat) (htot : totalBytes ≤ bs.length) :
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbReserveRehash_l2 ab
      post tailPost onExit sepPropState
      { entry := 6, bodyBlocks := [6], exits := [7] }
      (fun args w =>
        ∃ rem done : Nat, 1 ≤ rem ∧ done + 8 * rem = totalBytes ∧
          args = [.int .w64 mapPtr, .int .w64 (ctrl + BitVec.ofNat 64 done),
                  .int .w64 itemsBv, .int .w64 (BitVec.ofNat 64 rem),
                  .int .w64 fcBv, .int .w64 maskBv, .int .w64 bucketsBv,
                  .int .w64 ctrl, .v128 0x8080808080808080#128] ∧
          w.mem.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩] ∧
          w.mem.bytes 0 = rawMapHdrBytes h ∧
          w.mem.bytes 1 = (bs.take done).map Pure.rehashCtrlByte ++ bs.drop done ∧
          w.mem.WellSized ∧ w.user = U)
      (fun exitBlk exitArgs w' =>
        exitBlk = 7 ∧
        exitArgs = [.int .w64 mapPtr, .int .w64 itemsBv, .int .w64 fcBv,
                    .int .w64 maskBv, .int .w64 bucketsBv, .int .w64 ctrl] ∧
        w'.mem.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩] ∧
        w'.mem.bytes 0 = rawMapHdrBytes h ∧
        w'.mem.bytes 1 = (bs.take totalBytes).map Pure.rehashCtrlByte ++ bs.drop totalBytes ∧
        w'.mem.WellSized ∧ w'.user = U) := by
  refine regionLiftTerm_loop _
    (fun args _ => (args.getD 3 (.int .w64 0#64)).as64.toNat) _ fun meas => ?_
  intro args w F ⟨⟨rem, done, hrem1, hsum, hArgs, hOrig, hB0, hB1, hWs, hUser⟩, hMeas⟩ hExit
  subst hArgs
  dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Val.as64] at hMeas
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hMeas
  obtain ⟨rem', rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
  let curBs := (bs.take done).map Pure.rehashCtrlByte ++ bs.drop done
  have hcur_len : curBs.length = bs.length := by
    dsimp only [curBs]; rw [List.length_append, List.length_map, List.length_take, List.length_drop]; omega
  have hslice_eq : (curBs.drop done).take 8 = (bs.drop done).take 8 := by
    dsimp only [curBs]
    have hlen_t : ((bs.take done).map Pure.rehashCtrlByte).length = done := by
      rw [List.length_map, List.length_take]; omega
    rw [List.drop_append, hlen_t,
        List.drop_of_length_le (by rw [hlen_t]; exact Nat.le_refl _), Nat.sub_self,
        List.nil_append, List.drop_zero]
  have hword_eq : Pure.leWord64 curBs done = Pure.leWord64 bs done := by
    rw [← rr_word64OfBytesLE_take_drop (by omega), hslice_eq, rr_word64OfBytesLE_take_drop (by omega)]
  have hcur'_eq :
      spliceBytes curBs done 8 (((bs.drop done).take 8).map Pure.rehashCtrlByte) =
        (bs.take (done + 8)).map Pure.rehashCtrlByte ++ bs.drop (done + 8) := by
    unfold spliceBytes; dsimp only [curBs]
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
  have ho1 : w.mem.origins[1]? = some (some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩) := by rw [hOrig]; rfl
  rr_enter rr_l2_blk6
  refine rr_load_ctrl64 (oid := 1) (off := done) ho1 rfl rfl hctrl_nw (by omega) hWs ?_
  rw [hB1]
  rr_steps
  refine rr_store_ctrl64 (oid := 1) (off := done) ho1 rfl rfl hctrl_nw (by omega) hWs fun hOrig' hWs' => ?_
  dsimp only [WorldState.withMem]
  let st' := w.mem.writeSlice ⟨1, done, 8⟩
    (leBytes64 ((((Arm64.mapSimdLanes false 8 ((Pure.leWord64 curBs done).zeroExtend 128)
      (fun a => if a.getLsbD 7 then 0xff#128 else 0#128) ||| 0x8080808080808080#128).truncate 64).zeroExtend 128).truncate 64))
  have hB0' : st'.bytes 0 = rawMapHdrBytes h := by
    dsimp only [st']; rw [← hB0]; v4_frame
  have hB1' : st'.bytes 1 = (bs.take (done + 8)).map Pure.rehashCtrlByte ++ bs.drop (done + 8) := by
    dsimp only [st', MemState.writeSlice, MemState.writeOrigin]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [hB1, hword_eq, rr_v4_rehashCtrl_word64_bytes bs (by omega), hcur'_eq]
  have hOrigEq' : st'.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩] :=
    hOrig'.trans hOrig
  rr_steps
  rr_condBr
  · intro heq1
    have hrem'0 : rem' = 0 := by
      have hnat := congrArg BitVec.toNat (eq_of_beq heq1)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
      change rem' + 1 = 1 at hnat; omega
    subst hrem'0
    rw [show done + 8 = totalBytes by omega] at hB1'
    exact hExit 7 _ ⟨st', w.user⟩ (by simp) (Or.inr ⟨by simp, rfl, rfl, hOrigEq', hB0', hB1', hWs', hUser⟩)
  · intro hne1
    have hrem'_pos : 1 ≤ rem' := by
      by_cases h0 : rem' = 0
      · subst h0; simp at hne1
      · omega
    have hsub1 : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
      apply BitVec.eq_of_toNat_eq
      have hle : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (rem' + 1) := by
        rw [BitVec.le_def, BitVec.toNat_ofNat]; change 1 ≤ (rem' + 1) % 2 ^ 64; omega
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hadd8 : ctrl + BitVec.ofNat 64 done + 8#64 = ctrl + BitVec.ofNat 64 (done + 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hsub1, hadd8]
    refine hExit 6 _ ⟨st', w.user⟩ (by simp) (Or.inl ⟨rfl, ⟨rem', done + 8, hrem'_pos, by omega,
      rfl, hOrigEq', hB0', hB1', hWs', hUser⟩, ?_⟩)
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Val.as64]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-! ## 3. Blocks 17–18 Triangular Probe Loop (`regionLiftTerm_loop`) -/

private theorem rehash_probe_loop_region {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (w0 : WorldState SepProp) (mapPtr ctrl fcBv itemsBv key : BitVec 64)
    (k scanIdx targetStep : Nat) (ctrlEntries : List Pure.BucketEntry)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : ctrlEntries.length = 2 ^ k)
    (hctrl_nw : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (ho1 : w0.mem.origins[1]? = some (some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩))
    (hB1 : w0.mem.bytes 1 = ctrlBytesOf k ctrlEntries) (hWs : w0.mem.WellSized)
    (htgt_lt : targetStep < 2 ^ k)
    (htgt_some : ∃ lane < 8,
      (Pure.groupLaneByte ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) targetStep) lane).getLsbD 7 = true)
    (htgt_prev : ∀ s l : Nat, s < targetStep → l < 8 →
      (Pure.groupLaneByte ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) s) l).getLsbD 7 = false) :
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbReserveRehash_l2 ab
      post tailPost onExit sepPropState
      { entry := 17, bodyBlocks := [17, 18], exits := [12] }
      (fun args w =>
        w = w0 ∧
        ∃ step : Nat, step < targetStep ∧
          args = ripBlk17Args mapPtr ctrl fcBv itemsBv key k scanIdx
            (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) step) step)
      (fun exitBlk exitArgs w' =>
        w' = w0 ∧ exitBlk = 12 ∧
        let tgtPos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) targetStep
        exitArgs = ripBlk12Args mapPtr ctrl fcBv itemsBv key k scanIdx tgtPos
          (rrGroupSpecialMask ctrlEntries tgtPos)) := by
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
  refine regionLiftTerm_loop _
    (fun args _ => targetStep - (args.getD 13 (.int .w64 0#64)).as64.toNat / 8) _ fun meas => ?_
  intro args w F ⟨⟨hW, step, hstep_lt_tgt, hArgs⟩, hMeas⟩ hExit
  subst hW; subst hArgs
  dsimp only [ripBlk17Args, ripBlk10Args, List.append_cons, List.nil_append, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Val.as64] at hMeas ⊢
  have hstep_lt : step < 2 ^ k := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show 8 * (step + 1) / 8 = step + 1 by omega] at hMeas
  let step' := step + 1
  let pos' := Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) step'
  have hpos'_lt : pos' < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hpos'_bv :
      (BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) step) +
          BitVec.ofNat 64 (8 * (step + 1))) &&&
        BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 pos' := by
    apply BitVec.eq_of_toNat_eq
    rw [Pure.probeGroupPos_succ_bv (Pure.fxHash key) hk30 hstep_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rr_enter rr_l2_blk17
  rr_steps
  refine rr_load_ctrl64 (oid := 1) (off := pos') ho1 rfl (congrArg (ctrl + ·) hpos'_bv) hctrl_nw (by omega) hWs ?_
  rw [hB1]
  rr_steps
  rw [rr_v4_cmlt_mirrorCtrlBytes_eq hk2 hlen hpos'_lt, hpos'_bv]
  by_cases hHit : step' = targetStep
  · have hm8_ne : rrGroupSpecialMask ctrlEntries pos' ≠ 0#8 := by
      obtain ⟨l, hl, hbit⟩ := htgt_some
      intro hz
      have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
      unfold rrGroupSpecialMask at hget
      rw [Pure.packMask8_getLsbD _ hl] at hget
      dsimp only [pos'] at hget; rw [hHit, hbit] at hget; simp at hget
    have hexp_ne : Pure.expandByteMask (rrGroupSpecialMask ctrlEntries pos') ≠ 0#64 := fun hz =>
      hm8_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
    rr_condBr
    · intro _
      dsimp only [pos']; rw [hHit]
      exact hExit 12 _ w (by simp) (Or.inr ⟨by simp, rfl, rfl, rfl⟩)
    · intro hfalse; exfalso; exact hexp_ne (bne_eq_false_iff_eq.mp hfalse)
  · have hst_lt : step' < targetStep := by omega
    have hm8_0 : rrGroupSpecialMask ctrlEntries pos' = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro l hl
      unfold rrGroupSpecialMask
      rw [Pure.packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
      exact htgt_prev step' l hst_lt hl
    have hexp0 : Pure.expandByteMask (rrGroupSpecialMask ctrlEntries pos') = 0#64 := by
      rw [hm8_0]; rfl
    rr_condBr
    · intro htrue; exfalso; rw [hexp0] at htrue; simp at htrue
    · intro _
      rr_enter rr_l2_blk18
      rr_steps
      rr_br
      have hstr_eq : BitVec.ofNat 64 (8 * (step + 1)) + 8#64 = BitVec.ofNat 64 (8 * (step' + 1)) := by
        rw [← BitVec.ofNat_add]; congr 1
      rw [hstr_eq]
      refine hExit 17 _ w (by simp) (Or.inl ⟨rfl, ⟨rfl, step', hst_lt, rfl⟩, ?_⟩)
      dsimp only [ripBlk17Args, ripBlk10Args, List.append_cons, List.nil_append, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Val.as64]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show 8 * (step' + 1) / 8 = step' + 1 by omega]; omega

/-! ## 4. Non-Recursive Placement & Swap Region (Blocks `12`, `19`, `13`, `20`, `14`, `24`, `15`) -/

private theorem rehash_blk13_region {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr ctrl fcBv itemsBv key val : BitVec 64)
    (h : RawMapHdr) (k scanIdx newIdx tgtStep : Nat) (mapM : Pure.AssocMap) (Urest : SepProp)
    (ctrlEntries : List Pure.BucketEntry)
    (slots : List (Option (BitVec 64 × BitVec 64))) (s : FlatSlab)
    (hinv : Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM)
    (hctrl_nat : 16 * 2 ^ k ≤ ctrl.toNat) (hctrl_nw : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hM : FlatSlabMatchesOptSlots ctrl slots s)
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
        (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) tgtStep + lane) % 2 ^ k = newIdx) :
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbReserveRehash_l2 ab
      post tailPost onExit sepPropState
      { entry := 13, bodyBlocks := [13, 20, 14, 24, 15], exits := [21, 10] }
      (fun args w =>
        args = ripBlk13Args mapPtr ctrl fcBv itemsBv key k scanIdx newIdx ∧
        RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntries) Urest s w)
      (fun exitBlk exitArgs w' =>
        ∃ (ctrlEntries' : List Pure.BucketEntry) (slots' : List (Option (BitVec 64 × BitVec 64)))
          (s' : FlatSlab),
          RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntries') Urest s' w' ∧
          FlatSlabMatchesOptSlots ctrl slots' s' ∧
          ((exitBlk = 21 ∧ exitArgs = ripBlk21Args mapPtr ctrl fcBv itemsBv k scanIdx ∧
            Pure.RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM) ∨
           (exitBlk = 10 ∧ exitArgs = ripBlk10Args mapPtr ctrl fcBv itemsBv k scanIdx ∧
            Pure.RehashInPlaceInv k ctrlEntries' slots' scanIdx mapM ∧
            ctrlEntries'[scanIdx]?.getD .empty = .deleted ∧
            ctrlEntries'.countP Pure.BucketEntry.isDeleted + 1 =
              ctrlEntries.countP Pure.BucketEntry.isDeleted))) := by
  intro args w F ⟨hArgs, hOrig, hB0, hB1, hWs, hUser⟩ hExit
  subst hArgs
  have hk2 : 2 ≤ k := hinv.1
  have hk30 : k ≤ 30 := hinv.2.1
  have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
  have hls : slots.length = 2 ^ k := hinv.2.2.2.1
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
  have ho1 : w.mem.origins[1]? = some (some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩) := by rw [hOrig]; rfl
  let hash := Pure.fxHash key
  let h1Pos := hash.toNat % 2 ^ k
  have htag_b : (((key * Pure.FX_SEED) >>> 57).truncate 8) = Pure.h2Tag key :=
    rr_mul_fxSeed_shr57_trunc8 key
  dsimp only [ripBlk13Args, ripBlk10Args, List.append_cons, List.nil_append]
  rr_enter rr_l2_blk13
  rr_steps
  rr_condBr
  · -- Same probe group -> Block 20
    intro hcc
    have hsame : Pure.rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx = true := by
      have hlt : ((BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos) ^^^
            (BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos)) &&&
          BitVec.ofNat 64 (2 ^ k - 1) < 8#64 := by
        unfold BitVec.ult at hcc; exact BitVec.lt_def.mpr (of_decide_eq_true hcc)
      rw [BitVec.xor_comm] at hlt
      exact (rr_rehashSameGroupTest_hw (k := k)).mp hlt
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
    have hmir_lt : Pure.mirrorWriteOffset (2 ^ k) scanIdx < 2 ^ k + 8 :=
      Pure.mirrorWriteOffset_lt hk30
    rr_enter rr_l2_blk20
    rr_steps
    refine rr_store_ctrl8 (oid := 1) (idx := scanIdx) (b := Pure.h2Tag key) ho1 rfl
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]; rw [htag_b])
      hctrl_nw (by omega) hWs fun hOrig1 hWs1 => ?_
    dsimp only [WorldState.withMem]
    let st1 := w.mem.writeOrigin 1 ((w.mem.bytes 1).set scanIdx (Pure.h2Tag key))
    have ho1' : st1.origins[1]? = some (some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩) := by rw [hOrig1, hOrig]; rfl
    rr_steps
    refine rr_store_ctrl8 (oid := 1) (idx := Pure.mirrorWriteOffset (2 ^ k) scanIdx) (b := Pure.h2Tag key) ho1'
      (rr_mirror_write_addr_eq ctrl hk30)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]; rw [htag_b])
      hctrl_nw hmir_lt hWs1 fun hOrig2 hWs2 => ?_
    dsimp only [WorldState.withMem]
    let st2 := st1.writeOrigin 1 ((st1.bytes 1).set (Pure.mirrorWriteOffset (2 ^ k) scanIdx) (Pure.h2Tag key))
    rr_br
    refine hExit 21 _ ⟨st2, w.user⟩ (by simp) ⟨ctrlEntries.set scanIdx (.full key val), slots, s,
      ⟨hOrig2.trans (hOrig1.trans hOrig), by dsimp only [st2, st1]; rw [← hB0]; v4_frame,
       by dsimp only [st2, st1, MemState.writeOrigin]; simp only [beq_self_eq_true, ↓reduceIte]
          rw [hB1, ← hmir'],
       hWs2, hUser⟩,
      hM, Or.inl ⟨rfl, rfl, hinv'⟩⟩
  · -- Different probe group -> Block 14
    intro hcc
    have hdiff : Pure.rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx = false := by
      have hnlt : ¬ (((BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos) ^^^
            (BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos)) &&&
          BitVec.ofNat 64 (2 ^ k - 1) < 8#64) := by
        unfold BitVec.ult at hcc
        intro hlt
        exact of_decide_eq_false hcc (BitVec.lt_def.mp hlt)
      cases hst : Pure.rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx
      · rfl
      · have hlt := (rr_rehashSameGroupTest_hw (k := k)).mpr hst
        rw [BitVec.xor_comm] at hlt; exact False.elim (hnlt hlt)
    have ⟨hk3, hne_ns⟩ := Pure.rehashSameGroupTest_false_ne hk2 hdiff
    obtain ⟨lane, hlane, hmod⟩ :
        ∃ lane < 8, (Pure.probeGroupPos hash (2 ^ k) tgtStep + lane) % 2 ^ k = newIdx := by
      rcases hreach_or with hk2_eq | h'
      · omega
      · exact h'
    have hmir_n_lt : Pure.mirrorWriteOffset (2 ^ k) newIdx < 2 ^ k + 8 :=
      Pure.mirrorWriteOffset_lt hk30
    rr_enter rr_l2_blk14
    rr_steps
    refine rr_load_ctrl8 (oid := 1) (idx := newIdx) ho1 rfl rfl hctrl_nw (by omega) hWs
      (by rw [hB1]; exact rr_ctrlBytesOf_getElem? hk2 hlc hnew_lt) ?_
    rr_steps
    refine rr_store_ctrl8 (oid := 1) (idx := newIdx) (b := Pure.h2Tag key) ho1 rfl
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]; rw [htag_b])
      hctrl_nw (by omega) hWs fun hOrig1 hWs1 => ?_
    dsimp only [WorldState.withMem]
    let st1 := w.mem.writeOrigin 1 ((w.mem.bytes 1).set newIdx (Pure.h2Tag key))
    have ho1_1 : st1.origins[1]? = some (some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩) := by rw [hOrig1, hOrig]; rfl
    rr_steps
    refine rr_store_ctrl8 (oid := 1) (idx := Pure.mirrorWriteOffset (2 ^ k) newIdx) (b := Pure.h2Tag key) ho1_1
      (rr_mirror_write_addr_eq ctrl hk30)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]; rw [htag_b])
      hctrl_nw hmir_n_lt hWs1 fun hOrig2 hWs2 => ?_
    let ctrlEntries1 := ctrlEntries.set newIdx (.full key val)
    have hlc1 : ctrlEntries1.length = 2 ^ k := by dsimp only [ctrlEntries1]; rw [List.length_set, hlc]
    have hcb1_eq :
        ((ctrlBytesOf k ctrlEntries).set newIdx (Pure.h2Tag key)).set
          (Pure.mirrorWriteOffset (2 ^ k) newIdx) (Pure.h2Tag key) = ctrlBytesOf k ctrlEntries1 :=
      rr_mirrorCtrlBytes_set_entry (.full key val) hk2 hk30 hlc hnew_lt
    dsimp only [WorldState.withMem] at hOrig2 hWs2 ⊢
    generalize hMem2Def :
      st1.writeOrigin 1 ((st1.bytes 1).set (Pure.mirrorWriteOffset (2 ^ k) newIdx) (Pure.h2Tag key)) = mem2 at hOrig2 hWs2 ⊢
    have hOrig2' : mem2.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩] :=
      hOrig2.trans (hOrig1.trans hOrig)
    have hB0_2 : mem2.bytes 0 = rawMapHdrBytes h := by
      rw [← hMem2Def]; dsimp only [st1]; rw [← hB0]; v4_frame
    have hB1_2 : mem2.bytes 1 = ctrlBytesOf k ctrlEntries1 := by
      rw [← hMem2Def]; dsimp only [st1, MemState.writeOrigin]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hB1, hcb1_eq]
    have ho1_2 : mem2.origins[1]? = some (some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩) := by rw [hOrig2']; rfl
    clear hMem2Def hOrig1 hWs1 hOrig2 ho1_1 st1
    cases hce_new : ctrlEntries[newIdx]'(by omega) with
    | full _ _ => rw [hce_new] at hnew_spec; exact Bool.noConfusion hnew_spec
    | empty =>
      rr_condBr
      · -- Block 24: write `TAG_EMPTY` at `scanIdx` + mirror, copy 16B `scanIdx -> newIdx` in `FlatSlab`!
        intro _
        have hinv_move :=
          Pure.RehashInPlaceInv_step_moveEmpty hinv hscan hnew_lt hdel_scan hslot_kv
            hdiff hce_new htgt_lt hlane hmod htgt_prev
        have hmir_s_lt : Pure.mirrorWriteOffset (2 ^ k) scanIdx < 2 ^ k + 8 :=
          Pure.mirrorWriteOffset_lt hk30
        rr_enter rr_l2_blk24
        rr_steps
        refine rr_store_ctrl8 (oid := 1) (idx := scanIdx) (b := Pure.TAG_EMPTY) ho1_2 rfl rfl hctrl_nw (by omega) hWs2
          fun hOrig3 hWs3 => ?_
        dsimp only [WorldState.withMem]
        let st3 := mem2.writeOrigin 1 ((mem2.bytes 1).set scanIdx Pure.TAG_EMPTY)
        have ho1_3 : st3.origins[1]? = some (some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩) := by rw [hOrig3, hOrig2']; rfl
        rr_steps
        refine rr_store_ctrl8 (oid := 1) (idx := Pure.mirrorWriteOffset (2 ^ k) scanIdx) (b := Pure.TAG_EMPTY) ho1_3
          (rr_mirror_write_addr_eq ctrl hk30) rfl hctrl_nw hmir_s_lt hWs3 fun hOrig4 hWs4 => ?_
        let ctrlEntries2 := ctrlEntries1.set scanIdx .empty
        have hcb2_eq :
            ((ctrlBytesOf k ctrlEntries1).set scanIdx Pure.TAG_EMPTY).set
              (Pure.mirrorWriteOffset (2 ^ k) scanIdx) Pure.TAG_EMPTY = ctrlBytesOf k ctrlEntries2 :=
          rr_mirrorCtrlBytes_set_entry .empty hk2 hk30 hlc1 hscan
        dsimp only [WorldState.withMem] at hOrig4 hWs4 ⊢
        generalize hMem4Def :
          st3.writeOrigin 1 ((st3.bytes 1).set (Pure.mirrorWriteOffset (2 ^ k) scanIdx) Pure.TAG_EMPTY) = mem4 at hOrig4 hWs4 ⊢
        have hOrig4' : mem4.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩] :=
          hOrig4.trans (hOrig3.trans hOrig2')
        have hB0_4 : mem4.bytes 0 = rawMapHdrBytes h := by
          rw [← hMem4Def]; dsimp only [st3]; rw [← hB0_2]; v4_frame
        have hB1_4 : mem4.bytes 1 = ctrlBytesOf k ctrlEntries2 := by
          rw [← hMem4Def]; dsimp only [st3, MemState.writeOrigin]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [hB1_2, hcb2_eq]
        clear hMem4Def hOrig3 hWs3 hOrig4 ho1_3 st3
        -- 128-bit load from `scanIdx` and 128-bit store to `newIdx` directly on `s : FlatSlab`!
        have hSlotSome : slots[scanIdx]? = some (some (key, val)) := by
          rw [List.getElem?_eq_getElem (by omega), hslot_kv]
        have hScanAddr := flatSlab_optSlot_addr (idx := scanIdx) (by omega) (by omega) hM.1
        have hNewAddr := flatSlab_optSlot_addr (idx := newIdx) (by omega) (by omega) hM.1
        have hNewSlotEq : ctrl - (BitVec.ofNat 64 newIdx <<< 4) - 16#64 = bucketSlotAddr ctrl newIdx :=
          rr_slot_addr_sub16_eq ctrl (by omega)
        rw [hUser]
        refine rr_load_user_slab (s := s) (off := 16 * (slots.length - 1 - scanIdx))
          (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, Val.as64]; exact hScanAddr.symm)
          (by rw [hM.2.1]; change _ + 16 ≤ _; omega) ?_
        rw [hScanAddr, flatSlab_readOptSlot_16 hM hSlotSome]
        refine rr_store_user_slab (s := s) (off := 16 * (slots.length - 1 - newIdx))
          (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, Val.as64]; rw [hNewSlotEq]; exact hNewAddr.symm)
          (by rw [hM.2.1]; change _ + 16 ≤ _; omega) ?_
        dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        rw [rr_val_encodeLE_w128_pair]
        rr_br
        let s' := s.writeRange (16 * (slots.length - 1 - newIdx)) (leBytes64 key ++ leBytes64 val)
        have hM' : FlatSlabMatchesOptSlots ctrl ((slots.set newIdx (some (key, val))).set scanIdx none) s' :=
          flatSlabMatchesOptSlots_erase scanIdx
            (flatSlabMatchesOptSlots_writeSlot key val (by omega) (by omega) hM)
        exact hExit 21 _ ⟨mem4, Urest ∗ s'.interp (L := rrAtomIpm)⟩ (by simp)
          ⟨ctrlEntries2, (slots.set newIdx (some (key, val))).set scanIdx none, s',
            ⟨hOrig4', hB0_4, hB1_4, hWs4, rfl⟩, hM', Or.inl ⟨rfl, rfl, hinv_move⟩⟩
      · intro hfalse; exfalso; revert hfalse; decide
    | deleted =>
      rr_condBr
      · intro htrue; exfalso; revert htrue; decide
      · -- Block 15: 4 loads + 4 stores directly on `s : FlatSlab` swapping `scanIdx ↔ newIdx`!
        intro _
        have hslot_new_some : ∃ key₂ val₂, slots[newIdx]'(by omega) = some (key₂, val₂) := by
          have hcls := hinv.2.2.2.2.2.2.2.2.2 newIdx (by omega) (by omega)
          rw [hce_new] at hcls
          cases h' : slots[newIdx]'(by omega) with
          | none => rw [h'] at hcls; simp at hcls
          | some p => exact ⟨p.1, p.2, rfl⟩
        obtain ⟨key₂, val₂, hslot_kv2⟩ := hslot_new_some
        have ⟨hinv_swap, hdel_dec⟩ :=
          Pure.RehashInPlaceInv_step_swapDeleted hinv hscan hnew_lt hdel_scan hslot_kv
            hdiff hce_new hslot_kv2 htgt_lt hlane hmod htgt_prev
        have hSlot1 : slots[scanIdx]? = some (some (key, val)) := by
          rw [List.getElem?_eq_getElem (by omega), hslot_kv]
        have hSlot2 : slots[newIdx]? = some (some (key₂, val₂)) := by
          rw [List.getElem?_eq_getElem (by omega), hslot_kv2]
        let offS := 16 * (slots.length - 1 - scanIdx)
        let offN := 16 * (slots.length - 1 - newIdx)
        have hScanAddr := flatSlab_optSlot_addr (idx := scanIdx) (by omega) (by omega) hM.1
        have hNewAddr := flatSlab_optSlot_addr (idx := newIdx) (by omega) (by omega) hM.1
        have hScanValAddr := flatSlab_optSlot_val_addr (idx := scanIdx) (by omega) (by omega) hM.1
        have hNewValAddr := flatSlab_optSlot_val_addr (idx := newIdx) (by omega) (by omega) hM.1
        have hNewSlotEq : ctrl - (BitVec.ofNat 64 newIdx <<< 4) - 16#64 = bucketSlotAddr ctrl newIdx :=
          rr_slot_addr_sub16_eq ctrl (by omega)
        have hL8 : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun x => by simp [AsmCore.leBytes64]
        have hSlotTo : ∀ t, t < slots.length → (bucketSlotAddr ctrl t).toNat = ctrl.toNat - 16 * (t + 1) := by
          intro t ht; unfold bucketSlotAddr; have hltC := ctrl.isLt
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (t + 1) < 2 ^ 64)]; omega
        have hTo8 : ∀ t, t < slots.length → (bucketSlotAddr ctrl t + 8#64).toNat = (bucketSlotAddr ctrl t).toNat + 8 := by
          intro t ht; have := hSlotTo t ht; have hltC := ctrl.isLt
          rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl]; omega
        have hsTo := hSlotTo scanIdx (by omega)
        have hnTo := hSlotTo newIdx (by omega)
        have hs8To := hTo8 scanIdx (by omega)
        have hn8To := hTo8 newIdx (by omega)
        rw [hUser]
        rr_enter rr_l2_blk15
        -- 1. Load key₂ from newIdx
        refine rr_load_user_slab (s := s) (off := offN)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, Val.as64]; rw [hNewSlotEq]; exact hNewAddr.symm)
          (by rw [hM.2.1]; change offN + 8 ≤ _; omega) ?_
        rw [hNewAddr, flatSlab_readOptSlot_key hM hSlot2]
        -- 2. Load key from scanIdx
        refine rr_load_user_slab (s := s) (off := offS)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, Val.as64]; exact hScanAddr.symm)
          (by rw [hM.2.1]; change offS + 8 ≤ _; omega) ?_
        rw [hScanAddr, flatSlab_readOptSlot_key hM hSlot1]
        -- 3. Store key₂ to scanIdx
        refine rr_store_user_slab (s := s) (off := offS)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, Val.as64]; exact hScanAddr.symm)
          (by rw [hM.2.1]; change offS + 8 ≤ _; omega) ?_
        dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        rw [rr_val_encodeLE_w64]
        let s1 := s.writeRange offS (leBytes64 key₂)
        -- 4. Store key to newIdx
        refine rr_store_user_slab (s := s1) (off := offN)
          (by dsimp only [s1, FlatSlab.writeRange, envGet, List.getD, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.getD_some, Val.as64]; rw [hNewSlotEq]; exact hNewAddr.symm)
          (by dsimp only [s1, FlatSlab.writeRange]; rw [hM.2.1]; change offN + 8 ≤ _; omega) ?_
        dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        rw [rr_val_encodeLE_w64]
        let s2 := s1.writeRange offN (leBytes64 key)
        rr_steps
        -- 5. Load val₂ from newIdx + 8
        refine rr_load_user_slab (s := s2) (off := offN + 8)
          (by dsimp only [s2, s1, FlatSlab.writeRange, envGet, List.getD, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.getD_some, Val.as64]
              rw [congrArg (· + 8#64) hNewSlotEq]; exact hNewValAddr.symm)
          (by dsimp only [s2, s1, FlatSlab.writeRange]; rw [hM.2.1]; change offN + 8 + 8 ≤ _; omega) ?_
        have hReadVal2 : Val.decodeLE .w64 (s2.mem.readBytes (s2.base + BitVec.ofNat 64 (offN + 8)) 8) =
            .int .w64 val₂ := by
          dsimp only [s2, s1, FlatSlab.writeRange]
          rw [hNewValAddr, hScanAddr, hNewAddr,
              FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
                (Or.inr (by rw [hL8]; omega)),
              FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
                (by rw [hL8]; exact if hlt : scanIdx < newIdx then Or.inl (by omega) else Or.inr (by omega))]
          exact flatSlab_readOptSlot_val hM hSlot2
        rw [hReadVal2]
        rr_steps
        -- 6. Load val from scanIdx + 8
        refine rr_load_user_slab (s := s2) (off := offS + 8)
          (by dsimp only [s2, s1, FlatSlab.writeRange, envGet, List.getD, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact hScanValAddr.symm)
          (by dsimp only [s2, s1, FlatSlab.writeRange]; rw [hM.2.1]; change offS + 8 + 8 ≤ _; omega) ?_
        have hReadVal1 : Val.decodeLE .w64 (s2.mem.readBytes (s2.base + BitVec.ofNat 64 (offS + 8)) 8) =
            .int .w64 val := by
          dsimp only [s2, s1, FlatSlab.writeRange]
          rw [hScanValAddr, hScanAddr, hNewAddr,
              FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
                (by rw [hL8]; exact if hlt : newIdx < scanIdx then Or.inl (by omega) else Or.inr (by omega)),
              FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
                (Or.inr (by rw [hL8]; omega))]
          exact flatSlab_readOptSlot_val hM hSlot1
        rw [hReadVal1]
        rr_steps
        -- 7. Store val₂ to scanIdx + 8
        refine rr_store_user_slab (s := s2) (off := offS + 8)
          (by dsimp only [s2, s1, FlatSlab.writeRange, envGet, List.getD, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact hScanValAddr.symm)
          (by dsimp only [s2, s1, FlatSlab.writeRange]; rw [hM.2.1]; change offS + 8 + 8 ≤ _; omega) ?_
        dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        rw [rr_val_encodeLE_w64]
        let s3 := s2.writeRange (offS + 8) (leBytes64 val₂)
        rr_steps
        -- 8. Store val to newIdx + 8
        refine rr_store_user_slab (s := s3) (off := offN + 8)
          (by dsimp only [s3, s2, s1, FlatSlab.writeRange, envGet, List.getD, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.getD_some, Val.as64]
              rw [congrArg (· + 8#64) hNewSlotEq]; exact hNewValAddr.symm)
          (by dsimp only [s3, s2, s1, FlatSlab.writeRange]; rw [hM.2.1]; change offN + 8 + 8 ≤ _; omega) ?_
        dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        rw [rr_val_encodeLE_w64]
        let s4 := s3.writeRange (offN + 8) (leBytes64 val)
        rr_br
        have hdel_scan' : ctrlEntries1[scanIdx]?.getD .empty = .deleted := by
          dsimp only [ctrlEntries1]
          rw [List.getElem?_eq_getElem (by rw [List.length_set]; omega),
              List.getElem_set_ne hne_ns, hdel_scan]; rfl
        have hM4 := flatSlabMatchesOptSlots_swap4 key val key₂ val₂ (by omega) (by omega) (by omega)
          (fun h => hne_ns h.symm) hM
        exact hExit 10 _ ⟨mem2, Urest ∗ s4.interp (L := rrAtomIpm)⟩ (by simp)
          ⟨ctrlEntries1, (slots.set scanIdx (some (key₂, val₂))).set newIdx (some (key, val)), s4,
            ⟨hOrig2', hB0_2, hB1_2, hWs2, rfl⟩, hM4, Or.inr ⟨rfl, rfl, hinv_swap, hdel_scan', hdel_dec⟩⟩

private theorem rehash_blk12_region {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr ctrl fcBv itemsBv key val : BitVec 64)
    (h : RawMapHdr) (k scanIdx tgtStep : Nat) (mapM : Pure.AssocMap) (Urest : SepProp)
    (ctrlEntries : List Pure.BucketEntry)
    (slots : List (Option (BitVec 64 × BitVec 64))) (s : FlatSlab)
    (hinv : Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM)
    (hctrl_nat : 16 * 2 ^ k ≤ ctrl.toNat) (hctrl_nw : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hM : FlatSlabMatchesOptSlots ctrl slots s)
    (hscan : scanIdx < 2 ^ k)
    (hdel_scan : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = .deleted)
    (hslot_kv : slots[scanIdx]'(by have := hinv.2.2.2.1; omega) = some (key, val))
    (htgt_lt : tgtStep < 2 ^ k)
    (htgtM8_ne : rrGroupSpecialMask ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) tgtStep) ≠ 0#8)
    (htgt_prev : ∀ s l : Nat, s < tgtStep → l < 8 →
      (Pure.groupLaneByte ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) s) l).getLsbD 7 = false) :
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbReserveRehash_l2 ab
      post tailPost onExit sepPropState
      { entry := 12, bodyBlocks := [12, 19, 13, 20, 14, 24, 15], exits := [21, 10] }
      (fun args w =>
        let tgtPos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) tgtStep
        args = ripBlk12Args mapPtr ctrl fcBv itemsBv key k scanIdx tgtPos
          (rrGroupSpecialMask ctrlEntries tgtPos) ∧
        RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntries) Urest s w)
      (fun exitBlk exitArgs w' =>
        ∃ (ctrlEntries' : List Pure.BucketEntry) (slots' : List (Option (BitVec 64 × BitVec 64)))
          (s' : FlatSlab),
          RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntries') Urest s' w' ∧
          FlatSlabMatchesOptSlots ctrl slots' s' ∧
          ((exitBlk = 21 ∧ exitArgs = ripBlk21Args mapPtr ctrl fcBv itemsBv k scanIdx ∧
            Pure.RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM) ∨
           (exitBlk = 10 ∧ exitArgs = ripBlk10Args mapPtr ctrl fcBv itemsBv k scanIdx ∧
            Pure.RehashInPlaceInv k ctrlEntries' slots' scanIdx mapM ∧
            ctrlEntries'[scanIdx]?.getD .empty = .deleted ∧
            ctrlEntries'.countP Pure.BucketEntry.isDeleted + 1 =
              ctrlEntries.countP Pure.BucketEntry.isDeleted))) := by
  intro args w F ⟨hArgs, hWOk⟩ hExit
  subst hArgs
  rcases hWOk with ⟨hOrig, hB0, hB1, hWs, hUser⟩
  have hWOk' : RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntries) Urest s w :=
    ⟨hOrig, hB0, hB1, hWs, hUser⟩
  have hk2 : 2 ≤ k := hinv.1
  have hk30 : k ≤ 30 := hinv.2.1
  have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
  have ho1 : w.mem.origins[1]? = some (some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩) := by rw [hOrig]; rfl
  let hash := Pure.fxHash key
  let tgtPos := Pure.probeGroupPos hash (2 ^ k) tgtStep
  have htgtPos_lt : tgtPos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  let tgtM8 := rrGroupSpecialMask ctrlEntries tgtPos
  obtain ⟨hlane_lt, hlane_bit, _⟩ := Pure.lowestSetBit8_spec htgtM8_ne
  let lane := Pure.lowestSetBit8 tgtM8
  let candIdx := (tgtPos + lane) % 2 ^ k
  have hcand_lt : candIdx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hcand_bv :
      (BitVec.ofNat 64 tgtPos +
          (evalUnOp .clz .w64 (evalUnOp .rbit .w64 (Pure.expandByteMask tgtM8)) >>> 3)) &&&
        BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 candIdx := by
    dsimp only [evalUnOp, W.bits]
    rw [bvClz_bvRbit_expandByteMask_shr3, rr_and_mask_eq _ hk30]
    have hlane8 : lane < 8 := hlane_lt
    have htgt_ub : tgtPos < 2 ^ k := htgtPos_lt
    have hadd : (BitVec.ofNat 64 tgtPos + BitVec.ofNat 64 lane).toNat = tgtPos + lane := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [hadd]
  dsimp only [ripBlk12Args, ripBlk10Args, List.append_cons, List.nil_append]
  rr_enter rr_l2_blk12
  rr_steps
  refine rr_load_ctrl8 (oid := 1) (idx := candIdx) ho1 rfl (congrArg (ctrl + ·) hcand_bv) hctrl_nw (by omega) hWs
    (by rw [hB1]; exact rr_ctrlBytesOf_getElem? hk2 hlc hcand_lt) ?_
  rw [hcand_bv]
  rr_steps
  have hbit31_eq :
      ((((ctrlEntries[candIdx]'(by omega)).ctrlByte.signExtend 32).zeroExtend 64 &&& 0x80000000#64) == 0#64) =
        !(ctrlEntries[candIdx]'(by omega)).isSpecial := by
    have hbit := Pure.signExtend32_zeroExtend64_getLsbD_31 (ctrlEntries[candIdx]'(by omega)).ctrlByte
    rw [Pure.ctrlByte_getLsbD_7] at hbit
    generalize hx : ((ctrlEntries[candIdx]'(by omega)).ctrlByte.signExtend 32).zeroExtend 64 = x at hbit ⊢
    cases hsp : (ctrlEntries[candIdx]'(by omega)).isSpecial
    · rw [hsp] at hbit
      have hz : x &&& 0x80000000#64 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h31 : i = 31
        · subst h31; rw [BitVec.getLsbD_and, hbit]; simp
        · have h0 : (0x80000000#64 : BitVec 64).getLsbD i = false := by revert i hi h31; decide
          rw [BitVec.getLsbD_and, h0]; simp
      simp [hz]
    · rw [hsp] at hbit
      have hne : x &&& 0x80000000#64 ≠ 0#64 := fun hz => by
        have h31 := congrArg (fun v : BitVec 64 => v.getLsbD 31) hz
        rw [BitVec.getLsbD_and, hbit] at h31; simp at h31
      simp [hne]
  rr_condBr
  · -- Bit 31 is 0 -> Block 19 (`buckets = 4` padding fallback)
    intro htbz
    have hnot_spec : (ctrlEntries[candIdx]'(by omega)).isSpecial = false := by
      rw [hbit31_eq] at htbz
      cases hsp : (ctrlEntries[candIdx]'(by omega)).isSpecial <;> simp [hsp] at htbz ⊢
    have hk_eq2 : k = 2 := by
      rcases pow2_ge4_cases hk2 with h4 | h8
      · exact rr_pow2_inj h4
      · exfalso
        have hgl : (Pure.groupLaneByte ctrlEntries tgtPos lane).getLsbD 7 = true := by
          have hbit' : (Pure.packMask8 (fun l => (Pure.groupLaneByte ctrlEntries tgtPos l).getLsbD 7)).getLsbD lane = true :=
            hlane_bit
          rwa [Pure.packMask8_getLsbD _ hlane_lt] at hbit'
        rw [Pure.groupLaneByte_of_ge_eight (by omega)] at hgl
        have hget_eq : ctrlEntries[(tgtPos + lane) % ctrlEntries.length]'(Nat.mod_lt _ (by omega)) =
            ctrlEntries[candIdx]'(by omega) := by congr 1; simp [candIdx, hlc]
        rw [hget_eq, Pure.ctrlByte_getLsbD_7, hnot_spec] at hgl; exact Bool.noConfusion hgl
    subst hk_eq2
    rr_enter rr_l2_blk19
    refine rr_load_ctrl64 (oid := 1) (off := 0) ho1 rfl (by simp [envGet, Val.as64]) hctrl_nw (by omega) hWs ?_
    rw [hB1]
    rr_steps
    rr_br
    dsimp only [evalUnOp, W.bits]
    rw [rr_v4_cmlt_mirrorCtrlBytes_eq (by decide) hlc (by decide), bvClz_bvRbit_expandByteMask_shr3]
    obtain ⟨hfb_lt, hfb_spec⟩ := Pure.RehashInPlaceInv_four_fallback hinv
    exact rehash_blk13_region mapPtr ctrl fcBv itemsBv key val h 2 scanIdx
      (Pure.lowestSetBit8 (rrGroupSpecialMask ctrlEntries 0)) tgtStep mapM Urest ctrlEntries slots s
      hinv hctrl_nat hctrl_nw hM hscan hfb_lt hdel_scan hslot_kv hfb_spec htgt_lt htgt_prev
      (Or.inl rfl) _ w F ⟨rfl, hWOk'⟩ hExit
  · -- Bit 31 is 1 -> Block 13 directly with `candIdx`
    intro htbz
    have hcand_spec : (ctrlEntries[candIdx]'(by omega)).isSpecial = true := by
      rw [hbit31_eq] at htbz
      cases hsp : (ctrlEntries[candIdx]'(by omega)).isSpecial <;> simp [hsp] at htbz ⊢
    exact rehash_blk13_region mapPtr ctrl fcBv itemsBv key val h k scanIdx candIdx tgtStep mapM
      Urest ctrlEntries slots s hinv hctrl_nat hctrl_nw hM hscan hcand_lt hdel_scan hslot_kv
      hcand_spec htgt_lt htgt_prev (Or.inr ⟨lane, hlane_lt, rfl⟩) _ w F ⟨rfl, hWOk'⟩ hExit

/-! ## 5. Inner Slot Loop (`b10`, `regionLiftTerm_loop`) & Outer Scan Loop (`b22`, `regionLiftTerm_loop`) -/

private theorem rr_countP_deleted_ctrlBytesOf {k : Nat} (ce : List Pure.BucketEntry)
    (hk2 : 2 ≤ k) (hceLen : ce.length = 2 ^ k) :
    ((ctrlBytesOf k ce).take (2 ^ k)).countP (fun b => b == Pure.TAG_DELETED) =
      ce.countP Pure.BucketEntry.isDeleted := by
  have hcl : (ctrlBytesOf k ce).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by simp [hceLen]) (pow2_ge4_cases hk2)
  have hTake : (ctrlBytesOf k ce).take (2 ^ k) = ce.map Pure.BucketEntry.ctrlByte := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_map, hcl, hceLen]; omega
    · intro i h1 h2
      rw [List.getElem_take, List.getElem_map]
      exact rr_mirrorCtrlBytes_getElem_primary hk2 hceLen (by rw [List.length_map, hceLen] at h2; exact h2)
  rw [hTake]
  clear hTake hcl hceLen hk2 k
  have hneED : Pure.TAG_EMPTY ≠ Pure.TAG_DELETED := fun h => by
    have h0 := congrArg (fun x : BitVec 8 => x.getLsbD 0) h
    exact Bool.noConfusion h0
  induction ce with
  | nil => rfl
  | cons e tl ih =>
    cases e with
    | empty =>
      simp only [List.map_cons, List.countP_cons, Pure.BucketEntry.ctrlByte,
        Pure.BucketEntry.isDeleted, beq_false_of_ne hneED, ih]
      rfl
    | deleted =>
      simp only [List.map_cons, List.countP_cons, Pure.BucketEntry.ctrlByte,
        Pure.BucketEntry.isDeleted, beq_self_eq_true, ih]
    | full kf vf =>
      simp only [List.map_cons, List.countP_cons, Pure.BucketEntry.ctrlByte,
        Pure.BucketEntry.isDeleted, beq_false_of_ne (Pure.h2Tag_ne_tagDeleted kf), ih]
      rfl

private theorem rehash_blk10_step_region {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr ctrl fcBv itemsBv : BitVec 64)
    (h : RawMapHdr) (k scanIdx : Nat) (mapM : Pure.AssocMap) (Urest : SepProp)
    (ctrlEntries : List Pure.BucketEntry)
    (slots : List (Option (BitVec 64 × BitVec 64))) (s : FlatSlab)
    (hinv : Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM)
    (hctrl_nat : 16 * 2 ^ k ≤ ctrl.toNat) (hctrl_nw : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hscan : scanIdx < 2 ^ k)
    (hdel_getD : ctrlEntries[scanIdx]?.getD .empty = .deleted)
    (hM : FlatSlabMatchesOptSlots ctrl slots s) :
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbReserveRehash_l2 ab
      post tailPost onExit sepPropState
      { entry := 10, bodyBlocks := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24], exits := [21, 10] }
      (fun args w =>
        args = ripBlk10Args mapPtr ctrl fcBv itemsBv k scanIdx ∧
        RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntries) Urest s w)
      (fun exitBlk exitArgs w' =>
        ∃ (ctrlEntries' : List Pure.BucketEntry) (slots' : List (Option (BitVec 64 × BitVec 64)))
          (s' : FlatSlab),
          RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntries') Urest s' w' ∧
          FlatSlabMatchesOptSlots ctrl slots' s' ∧
          ((exitBlk = 21 ∧ exitArgs = ripBlk21Args mapPtr ctrl fcBv itemsBv k scanIdx ∧
            Pure.RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM) ∨
           (exitBlk = 10 ∧ exitArgs = ripBlk10Args mapPtr ctrl fcBv itemsBv k scanIdx ∧
            Pure.RehashInPlaceInv k ctrlEntries' slots' scanIdx mapM ∧
            ctrlEntries'[scanIdx]?.getD .empty = .deleted ∧
            ctrlEntries'.countP Pure.BucketEntry.isDeleted + 1 =
              ctrlEntries.countP Pure.BucketEntry.isDeleted))) := by
  intro args w F ⟨hArgs, hWOk⟩ hExit
  subst hArgs
  have hk2 : 2 ≤ k := hinv.1
  have hk30 : k ≤ 30 := hinv.2.1
  have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
  have hls : slots.length = 2 ^ k := hinv.2.2.2.1
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
  have hdel_scan : ctrlEntries[scanIdx]'(by omega) = .deleted := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdel_getD; exact hdel_getD
  rcases hWOk with ⟨hOrig, hB0, hB1, hWs, hUser⟩
  have hWOk' : RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntries) Urest s w :=
    ⟨hOrig, hB0, hB1, hWs, hUser⟩
  have ho1 : w.mem.origins[1]? = some (some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩) := by rw [hOrig]; rfl
  have hslot_some : ∃ key val, slots[scanIdx]'(by omega) = some (key, val) := by
    have hcls := hinv.2.2.2.2.2.2.2.2.2 scanIdx (by omega) (by omega)
    rw [hdel_scan] at hcls
    cases h' : slots[scanIdx]'(by omega) with
    | none => rw [h'] at hcls; simp at hcls
    | some p => exact ⟨p.1, p.2, rfl⟩
  obtain ⟨key, val, hslot_kv⟩ := hslot_some
  have hSlotSome : slots[scanIdx]? = some (some (key, val)) := by
    rw [List.getElem?_eq_getElem (by omega), hslot_kv]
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
    rw [Pure.packMask8_getLsbD _ hl, hbit] at hget; simp at hget
  have hCont12 : ∀ args12,
      args12 = ripBlk12Args mapPtr ctrl fcBv itemsBv key k scanIdx tgtPos tgtM8 →
      (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
        rrWpBlock envCtx ab post tailPost onExit 12 args12 := fun args12 hA12 =>
    rehash_blk12_region mapPtr ctrl fcBv itemsBv key val h k scanIdx tgtStep mapM Urest
      ctrlEntries slots s hinv hctrl_nat hctrl_nw hM hscan hdel_scan hslot_kv htgt_lt htgtM8_ne
      htgt_prev args12 w F ⟨hA12, hWOk'⟩ hExit
  -- Step Block 10: read `key` from `FlatSlab`, hash, probe `ctrl + h1Pos`
  dsimp only [ripBlk10Args]
  rr_enter rr_l2_blk10
  rr_steps
  have hScanAddr := flatSlab_optSlot_addr (idx := scanIdx) (by omega) (by omega) hM.1
  have hSlotSub := rr_slot_addr_sub_eq ctrl (idx := scanIdx) (by omega)
  have hW_eq : w = ⟨w.mem, Urest ∗ s.interp (L := rrAtomIpm)⟩ := by cases w; simp at hUser; simp [hUser]
  rw [hW_eq]
  refine rr_load_user_slab (s := s) (off := 16 * (slots.length - 1 - scanIdx))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Val.as64]; rw [hSlotSub]; exact hScanAddr.symm)
    (by rw [hM.2.1]; change _ + 8 ≤ _; omega) ?_
  rw [hScanAddr, flatSlab_readOptSlot_key hM hSlotSome, ← hW_eq]
  rr_steps
  have hh1_bv :
      ((key * Pure.FX_SEED) ^^^ ((key * Pure.FX_SEED) >>> 32)) &&&
        BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 h1Pos :=
    rr_and_mask_eq (Pure.fxHash key) hk30
  refine rr_load_ctrl64 (oid := 1) (off := h1Pos) ho1 rfl (congrArg (ctrl + ·) hh1_bv) hctrl_nw (by omega) hWs ?_
  rw [hB1]
  rr_steps
  rw [rr_v4_cmlt_mirrorCtrlBytes_eq hk2 hlc hh1_lt, hh1_bv]
  cases hts : tgtStep with
  | zero =>
    have hpos0 : h1Pos = tgtPos := by dsimp only [h1Pos, hash, tgtPos]; rw [hts, Pure.probeGroupPos_zero]
    have hm8_0 : rrGroupSpecialMask ctrlEntries h1Pos = tgtM8 := by dsimp only [tgtM8]; rw [hpos0]
    have hexp_ne : Pure.expandByteMask (rrGroupSpecialMask ctrlEntries h1Pos) ≠ 0#64 := by
      rw [hm8_0]; intro hz; exact htgtM8_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
    rr_condBr
    · intro hz; exfalso; exact hexp_ne (eq_of_beq hz)
    · intro _
      rr_enter rr_l2_blk11
      rr_steps
      rr_br
      rw [BitVec.zero_or, hm8_0]
      exact hCont12 _ (by dsimp only [ripBlk12Args]; rw [← hpos0])
  | succ remSteps =>
    have hm8_0 : rrGroupSpecialMask ctrlEntries h1Pos = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro l hl
      unfold rrGroupSpecialMask
      rw [Pure.packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
      have h0 : h1Pos = Pure.probeGroupPos hash (2 ^ k) 0 := (Pure.probeGroupPos_zero _ _).symm
      rw [h0, htgt_prev 0 l (by omega) hl]
    have hexp0 : Pure.expandByteMask (rrGroupSpecialMask ctrlEntries h1Pos) = 0#64 := by
      rw [hm8_0]; rfl
    rr_condBr
    · intro _
      rr_enter rr_l2_blk16
      rr_steps
      rr_br
      rw [BitVec.zero_or, show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * (0 + 1)) from rfl]
      refine rehash_probe_loop_region w mapPtr ctrl fcBv itemsBv key k scanIdx tgtStep ctrlEntries
        hk2 hk30 hlc hctrl_nw ho1 hB1 hWs htgt_lt htgt_some htgt_prev _ w F
        ⟨rfl, 0, by omega, by dsimp only [ripBlk17Args, h1Pos, hash]; rw [Pure.probeGroupPos_zero]⟩
        fun b a' w' _ ⟨hw', hb12, ha12⟩ => by subst hw'; subst hb12; exact hCont12 a' ha12
    · intro hfalse; exfalso; rw [hexp0] at hfalse; simp at hfalse

private theorem rehash_slot_loop_region {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr ctrl fcBv itemsBv : BitVec 64)
    (h : RawMapHdr) (k scanIdx : Nat) (mapM : Pure.AssocMap) (Urest : SepProp)
    (hctrl_nat : 16 * 2 ^ k ≤ ctrl.toNat) (hctrl_nw : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hscan : scanIdx < 2 ^ k) :
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbReserveRehash_l2 ab
      post tailPost onExit sepPropState
      { entry := 10, bodyBlocks := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24], exits := [21] }
      (fun args w =>
        args = ripBlk10Args mapPtr ctrl fcBv itemsBv k scanIdx ∧
        ∃ (ctrlEntries : List Pure.BucketEntry) (slots : List (Option (BitVec 64 × BitVec 64)))
          (s : FlatSlab),
          Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM ∧
          ctrlEntries[scanIdx]?.getD .empty = .deleted ∧
          RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntries) Urest s w ∧
          FlatSlabMatchesOptSlots ctrl slots s)
      (fun exitBlk exitArgs w' =>
        exitBlk = 21 ∧ exitArgs = ripBlk21Args mapPtr ctrl fcBv itemsBv k scanIdx ∧
        ∃ (ctrlEntries' : List Pure.BucketEntry) (slots' : List (Option (BitVec 64 × BitVec 64)))
          (s' : FlatSlab),
          Pure.RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM ∧
          RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntries') Urest s' w' ∧
          FlatSlabMatchesOptSlots ctrl slots' s') := by
  refine regionLiftTerm_loop _
    (fun _ w => ((w.mem.bytes 1).take (2 ^ k)).countP (fun b => b == Pure.TAG_DELETED)) _ fun meas => ?_
  intro args w F ⟨⟨hArgs, ctrlEntries, slots, s, hinv, hdel_getD, hWOk, hM⟩, hMeas⟩ hExit
  rw [hWOk.2.2.1, rr_countP_deleted_ctrlBytesOf ctrlEntries hinv.1 hinv.2.2.1] at hMeas
  refine rehash_blk10_step_region mapPtr ctrl fcBv itemsBv h k scanIdx mapM Urest
    ctrlEntries slots s hinv hctrl_nat hctrl_nw hscan hdel_getD hM args w F ⟨hArgs, hWOk⟩
    fun b a' w' _ ⟨ce', sl', s', hWOk'', hM'', hRes⟩ => ?_
  rcases hRes with ⟨rfl, rfl, hinv'⟩ | ⟨rfl, rfl, hinv', hdel', hdec⟩
  · exact hExit 21 _ w' (by decide) (Or.inr ⟨by decide, rfl, rfl, ce', sl', s', hinv', hWOk'', hM''⟩)
  · refine hExit 10 _ w' (by decide) (Or.inl ⟨rfl, ⟨rfl, ce', sl', s', hinv', hdel', hWOk'', hM''⟩, ?_⟩)
    rw [hWOk''.2.2.1, rr_countP_deleted_ctrlBytesOf ce' hinv'.1 hinv'.2.2.1]; omega

private theorem rehash_outer_loop_region {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr ctrl fcBv itemsBv : BitVec 64)
    (h : RawMapHdr) (k : Nat) (mapM : Pure.AssocMap) (Urest : SepProp)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hctrl_nat : 16 * 2 ^ k ≤ ctrl.toNat) (hctrl_nw : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64) :
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbReserveRehash_l2 ab
      post tailPost onExit sepPropState
      { entry := 22, bodyBlocks := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], exits := [25] }
      (fun args w =>
        ∃ (scanIdx : Nat) (ctrlEntries : List Pure.BucketEntry)
          (slots : List (Option (BitVec 64 × BitVec 64))) (s : FlatSlab),
          scanIdx < 2 ^ k ∧
          args = ripBlk21Args mapPtr ctrl fcBv itemsBv k scanIdx ∧
          Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM ∧
          RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntries) Urest s w ∧
          FlatSlabMatchesOptSlots ctrl slots s)
      (fun exitBlk exitArgs w' =>
        exitBlk = 25 ∧ exitArgs = [.int .w64 mapPtr, .int .w64 itemsBv, .int .w64 fcBv] ∧
        ∃ (ctrlEntriesF : List Pure.BucketEntry)
          (slotsF : List (Option (BitVec 64 × BitVec 64))) (sF : FlatSlab),
          Pure.RehashInPlaceInv k ctrlEntriesF slotsF (2 ^ k) mapM ∧
          RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ctrlEntriesF) Urest sF w' ∧
          FlatSlabMatchesOptSlots ctrl slotsF sF) := by
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
  refine regionLiftTerm_loop _
    (fun args _ => 2 ^ k - (args.getD 3 (.int .w64 0#64)).as64.toNat) _ fun meas => ?_
  intro args w F ⟨⟨scanIdx, ctrlEntries, slots, s, hscan, hArgs, hinv, hWOk, hM⟩, hMeas⟩ hExit
  subst hArgs
  dsimp only [ripBlk21Args, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Val.as64] at hMeas ⊢
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hMeas
  have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
  have ho1 : w.mem.origins[1]? = some (some ⟨.mut, ⟨ctrl, 2 ^ k + 8⟩⟩) := by rw [hWOk.1]; rfl
  -- Shared Block 21 continuation (advance `scanIdx` or exit to Block 25)
  have hBlk21 : ∀ (ce' : List Pure.BucketEntry) (sl' : List (Option (BitVec 64 × BitVec 64)))
      (s' : FlatSlab) (w' : WorldState SepProp),
      Pure.RehashInPlaceInv k ce' sl' (scanIdx + 1) mapM →
      RipWorldOk mapPtr ctrl h k (ctrlBytesOf k ce') Urest s' w' →
      FlatSlabMatchesOptSlots ctrl sl' s' →
      (interpWorld (L := rrAtomIpm) sepPropState w' ∗ F) ⊢
        rrWpBlock envCtx ab post tailPost onExit 21 (ripBlk21Args mapPtr ctrl fcBv itemsBv k scanIdx) := by
    intro ce' sl' s' w' hinv' hWOk' hM'
    dsimp only [ripBlk21Args]
    rr_enter rr_l2_blk21
    rr_steps
    by_cases hlast : scanIdx + 1 = 2 ^ k
    · have hscEq : scanIdx = 2 ^ k - 1 := by omega
      rr_condBr
      · intro _
        rw [hlast] at hinv'
        exact hExit 25 _ w' (by simp) (Or.inr ⟨by simp, rfl, rfl, ce', sl', s', hinv', hWOk', hM'⟩)
      · intro hne; exfalso; rw [hscEq] at hne; simp at hne
    · have hne_last : BitVec.ofNat 64 scanIdx ≠ BitVec.ofNat 64 (2 ^ k - 1) := fun heq => by
        have hnat := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat; omega
      rr_condBr
      · intro heq; exfalso; exact hne_last (eq_of_beq heq)
      · intro _
        have hadd1 : BitVec.ofNat 64 scanIdx + 1#64 = BitVec.ofNat 64 (scanIdx + 1) := by
          rw [← BitVec.ofNat_add]
        rw [hadd1]
        refine hExit 22 _ w' (by simp) (Or.inl ⟨rfl, ⟨scanIdx + 1, ce', sl', s', by omega,
          rfl, hinv', hWOk', hM'⟩, ?_⟩)
        dsimp only [ripBlk21Args, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Val.as64]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  -- Step Block 22: load `ctrl[scanIdx]`, skip unless `TAG_DELETED` (`0x80`)
  rr_enter rr_l2_blk22
  rr_steps
  refine rr_load_ctrl8 (oid := 1) (idx := scanIdx) ho1 rfl rfl hctrl_nw (by omega) hWOk.2.2.2.1
    (by rw [hWOk.2.2.1]; exact rr_ctrlBytesOf_getElem? hk2 hlc hscan) ?_
  rr_steps
  cases hce : ctrlEntries[scanIdx]'(by omega) with
  | deleted =>
    rr_condBr
    · intro htrue; exfalso; revert htrue; decide
    · intro _
      rr_enter rr_l2_blk23
      rr_steps
      rr_br
      rw [rr_slot_addr_not_eq ctrl (by omega)]
      refine rehash_slot_loop_region mapPtr ctrl fcBv itemsBv h k scanIdx mapM Urest
        hctrl_nat hctrl_nw hscan _ w F
        ⟨rfl, ctrlEntries, slots, s, hinv, by rw [List.getElem?_eq_getElem (by omega), hce]; rfl, hWOk, hM⟩
        fun b a' w' _ ⟨hb21, ha21, ce', sl', s', hinv', hWOk', hM'⟩ => by
          subst hb21; subst ha21; exact hBlk21 ce' sl' s' w' hinv' hWOk' hM'
  | empty =>
    rr_condBr
    · intro _
      exact hBlk21 ctrlEntries slots s w (Pure.RehashInPlaceInv_step_skip hinv hscan (by rw [hce]; simp)) hWOk hM
    · intro hfalse; exfalso; revert hfalse; decide
  | full kf vf =>
    have hne32 : (Pure.h2Tag kf).zeroExtend 32 ≠ 0x80#32 := fun heq => by
      have h7 := congrArg (fun x : BitVec 32 => x.getLsbD 7) heq; simp at h7
    rr_condBr
    · intro _
      exact hBlk21 ctrlEntries slots s w (Pure.RehashInPlaceInv_step_skip hinv hscan (by rw [hce]; simp)) hWOk hM
    · intro hfalse; exfalso; exact hne32 (by simpa [Pure.BucketEntry.ctrlByte, bne_iff_ne] using hfalse)

/-! ## 6. Shared Block 9 → Return Continuation (`rehash_blk9_region`) & Public Entry -/

private theorem rehash_blk9_region {pool : Nat → Nat → Nat → Bool → SepProp}
    {block : BitVec 64 → Nat → SepProp} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr : BitVec 64) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (mapM : CliMap) (oldSlab : FlatSlab)
    (k0 netBudget liveUsed : Nat) (sc : Bool)
    (hk0_2 : 2 ≤ k0) (hk0_30 : k0 ≤ 30) (hlen0 : entries.length = 2 ^ k0)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hmask_eq : h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1))
    (hitems_eq : h.items = BitVec.ofNat 64 h.items.toNat)
    (hptr_ne : h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) ≠ 0#64)
    (hptr_al : (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat % 16 = 0)
    (hctrl_nat : h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0)
    (hptr_uva : (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤ USER_VA_LIMIT)
    (hptr_u64 : (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤ 2 ^ 64)
    (hM0 : FlatSlabMatchesEntries h.ctrl entries oldSlab)
    (hinv_old : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hbud_le : liveUsed ≤ netBudget) (hbud_old : liveTableCost entries ≤ liveUsed)
    (hrehash_fit : mapM.length + 1 ≤ Pure.fullCapacity (2 ^ k0) / 2)
    (hrip0 : Pure.RehashInPlaceInv k0 (entries.map Pure.rehashInitCtrlEntry)
      (entries.map Pure.BucketEntry.kv?) 0 mapM)
    (hpost : rrPost pool block mapPtr entries mapM netBudget liveUsed sc ⊢
      post [.int .w64 0xffffffffffffffff#64])
    (hPostBupd : (|==> post [.int .w64 0xffffffffffffffff#64]) ⊢
      post [.int .w64 0xffffffffffffffff#64])
    (F : SepProp) (w9 : WorldState SepProp)
    (hW9 : RipWorldOk mapPtr h.ctrl h k0 (ctrlBytesOf k0 (entries.map Pure.rehashInitCtrlEntry))
      (block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
        pool netBudget liveUsed (liveTableCount entries) sc) oldSlab w9) :
    (interpWorld (L := rrAtomIpm) sepPropState w9 ∗ F) ⊢
      rrWpBlock (rrEnvCtx pool block) ab post tailPost onExit 9
        [.int .w64 mapPtr, .int .w64 (BitVec.ofNat 64 mapM.length),
         .int .w64 (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0))),
         .int .w64 (BitVec.ofNat 64 (2 ^ k0 - 1)), .int .w64 h.ctrl] := by
  let Urest : SepProp :=
    block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
    pool netBudget liveUsed (liveTableCount entries) sc
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk0_2 hk0_30
  have hne_ent : entries ≠ [] := fun hn => by rw [hn] at hlen0; simp at hlen0; omega
  have hfc_lt := rr_fullCapacity_pow2_lt_u64 hk0_2 hk0_30
  have hitems_len : mapM.length = h.items.toNat :=
    (Pure.SwissTableInv_items_eq_length hinv_old href_old).symm
  have hmlen_lt : mapM.length < Pure.fullCapacity (2 ^ k0) := by omega
  have hctrl_ge : 16 * 2 ^ k0 ≤ h.ctrl.toNat := by omega
  have hctrl_nw : h.ctrl.toNat + (2 ^ k0 + 8) ≤ 2 ^ 64 := by
    unfold Pure.tableAllocBytes at hptr_u64; omega
  rr_enter rr_l2_blk9
  rr_steps
  rr_br
  rw [rr_fxSeed_insertBits_eq]
  refine rehash_outer_loop_region mapPtr h.ctrl
    (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0))) (BitVec.ofNat 64 mapM.length)
    h k0 mapM Urest hk0_2 hk0_30 hctrl_ge hctrl_nw _ w9 F
    ⟨0, entries.map Pure.rehashInitCtrlEntry, entries.map Pure.BucketEntry.kv?, oldSlab,
      by omega, rfl, hrip0, hW9, flatSlabMatchesOptSlots_of_entries hM0⟩
    fun b a' wF _ ⟨hb25, ha25, ctrlEntriesF, slotsF, sF, hinvF, hWF, hMF⟩ => ?_
  subst hb25; subst ha25
  -- Block 25: store `growthLeft = fc - items` into Origin 0 off 16, framing Origin 1 by `v4_frame`!
  have ho0F : wF.mem.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩) := by rw [hWF.1]; rfl
  rr_enter rr_l2_blk25
  rr_steps
  refine rr_store_hdr64 (off := 16) ho0F rfl rfl hmap_bnd (by omega) hWF.2.2.2.1
    fun hOrigFin hWsFin => ?_
  rr_br
  refine rr_blk26_ret_wp ?_
  obtain ⟨hslots_eq, hdel0, hswissF, hrefF⟩ := Pure.RehashInPlaceInv_finish hinvF
  have hlcF : ctrlEntriesF.length = 2 ^ k0 := hinvF.2.2.1
  have hneF : ctrlEntriesF ≠ [] := fun hn => by rw [hn] at hlcF; simp at hlcF; omega
  have hfc_sub_eq :
      BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) - BitVec.ofNat 64 mapM.length =
        BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) - mapM.length) := by
    apply BitVec.eq_of_toNat_eq
    have hle : BitVec.ofNat 64 mapM.length ≤ BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  let h1 : RawMapHdr :=
    { ctrl := h.ctrl, bucketMask := h.bucketMask,
      growthLeft := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) - mapM.length), items := h.items }
  have hgl1_nat : h1.growthLeft.toNat = Pure.fullCapacity (2 ^ k0) - mapM.length := by
    dsimp only [h1]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcost_same : liveTableCost ctrlEntriesF = liveTableCost entries := by
    unfold liveTableCost
    rw [List.isEmpty_eq_false_iff.mpr hneF, List.isEmpty_eq_false_iff.mpr hne_ent, hlcF, hlen0]
  have hcnt_same : liveTableCount ctrlEntriesF = liveTableCount entries := by
    unfold liveTableCount
    rw [List.isEmpty_eq_false_iff.mpr hneF, List.isEmpty_eq_false_iff.mpr hne_ent]
  dsimp only [WorldState.withMem]
  let memFin := wF.mem.writeSlice ⟨0, 16, 8⟩
    (leBytes64 (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) - BitVec.ofNat 64 mapM.length))
  have hFin0 : memFin.bytes 0 = rawMapHdrBytes h1 := by
    dsimp only [memFin, MemState.writeSlice, MemState.writeOrigin]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [hWF.2.1, hfc_sub_eq, rr_spliceBytes_rawMapHdr_16]
  have hFin1 : memFin.bytes 1 = ctrlBytesOf k0 ctrlEntriesF := by
    dsimp only [memFin]; rw [← hWF.2.2.1]; v4_frame
  have hInterpFin : interp (L := rrAtomIpm) memFin =
      (rawMapHdrOwn mapPtr .full h1 ∗ ptsTo h.ctrl .full (ctrlBytesOf k0 ctrlEntriesF)) := by
    have hO : memFin.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨h.ctrl, 2 ^ k0 + 8⟩⟩] :=
      hOrigFin.trans hWF.1
    unfold interp; rw [hO]
    change (ptsTo mapPtr .full (memFin.bytes 0) ∗ (ptsTo h.ctrl .full (memFin.bytes 1) ∗ emp)) = _
    rw [sepConj_emp, hFin0, hFin1, rawMapHdrOwn_eq_ptsTo]
  have hPackSlab : sF.interp (L := rrAtomIpm) ⊢ |==> TableBucketsOwn h.ctrl ctrlEntriesF :=
    flatSlab_to_tableBucketsOwn h.ctrl ctrlEntriesF sF (by rw [hlcF]; omega)
      (flatSlabMatchesEntries_of_optSlots hslots_eq hMF)
  refine Entails.trans ?_ hPostBupd
  rw [interpWorld_atom_eq, sepPropState_interp]
  dsimp only
  rw [hInterpFin, hWF.2.2.2.2]
  refine Entails.trans
    (Q := sF.interp (L := rrAtomIpm) ∗
      (rawMapHdrOwn mapPtr .full h1 ∗ ptsTo h.ctrl .full (ctrlBytesOf k0 ctrlEntriesF) ∗ Urest ∗ F))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hPackSlab) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  refine Entails.trans (Q := rrPost pool block mapPtr entries mapM netBudget liveUsed sc ∗ F) ?_
    (Entails.trans (sepConj_elim_left _ F) hpost)
  refine Entails.trans
    (Q := (TableBucketsOwn h.ctrl ctrlEntriesF ∗ rawMapHdrOwn mapPtr .full h1 ∗
            ptsTo h.ctrl .full (ctrlBytesOf k0 ctrlEntriesF) ∗ Urest) ∗ F)
    (by sep_perm) ?_
  refine sepConj_mono_left F ?_
  unfold rrPost
  refine Entails.trans ?_ (sepExists_intro _ ctrlEntriesF)
  refine Entails.trans ?_ (sepExists_intro _ h1)
  refine pure_sepConj_intro_left
    ⟨hneF, by rw [hgl1_nat]; omega, hdel0, by rw [hcost_same]; omega,
      hmap_ne, hmap_al, hmap_bnd, by rw [hgl1_nat, ← hitems_len]; exact hswissF, hrefF⟩ ?_
  have hback_close :
      (block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
        TableBucketsOwn h.ctrl ctrlEntriesF ∗ ptsTo h.ctrl .full (ctrlBytesOf k0 ctrlEntriesF)) ⊢
        TableBackingOwn block h1 ctrlEntriesF := by
    refine Entails.trans ?_ (rr_tableBackingOwn_close_nonempty block h1 ctrlEntriesF hneF)
    dsimp only [h1]; rw [hlcF]
    exact pure_sepConj_intro_left
      ⟨hmask_eq, by rw [hgl1_nat], hitems_eq, hptr_ne, hptr_al, hctrl_nat, hptr_uva, hptr_u64⟩
      Entails.rfl
  rw [hcost_same, hcnt_same, Nat.sub_add_cancel hbud_old]
  refine Entails.trans
    (Q := rawMapHdrOwn mapPtr .full h1 ∗
      ((block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
        TableBucketsOwn h.ctrl ctrlEntriesF ∗ ptsTo h.ctrl .full (ctrlBytesOf k0 ctrlEntriesF)) ∗
        pool netBudget liveUsed (liveTableCount entries) sc))
    (by dsimp only [Urest]; sep_perm) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ hback_close)

public section

/-- Full ProofLib V4 `Shallow` `rehash_in_place` region starting at Block 4 (allocated table with
    `mapM.length + 1 ≤ fullCapacity (2 ^ k0) / 2`), using `WorldState SepProp` (`Origin 0 = hdr`,
    `Origin 1 = ctrl`, `w.user = block ∗ oldSlab.interp ∗ pool`), `wpOps_call_world_summary`
    (`memmoveSummary`) for `buckets = 4`, and `flatSlab_to_tableBucketsOwn` at `Term.ret`. -/
theorem rehash_in_place_region {pool : Nat → Nat → Nat → Bool → SepProp}
    {block : BitVec 64 → Nat → SepProp} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr : BitVec 64) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (mapM : CliMap) (oldSlab : FlatSlab)
    (k0 netBudget liveUsed : Nat) (sc : Bool)
    (hk0_2 : 2 ≤ k0) (hk0_30 : k0 ≤ 30) (hlen0 : entries.length = 2 ^ k0)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hmask_eq : h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1))
    (hitems_eq : h.items = BitVec.ofNat 64 h.items.toNat)
    (hptr_ne : h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) ≠ 0#64)
    (hptr_al : (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat % 16 = 0)
    (hctrl_nat : h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0)
    (hptr_uva : (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤ USER_VA_LIMIT)
    (hptr_u64 : (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤ 2 ^ 64)
    (hM0 : FlatSlabMatchesEntries h.ctrl entries oldSlab)
    (hinv_old : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hbud_le : liveUsed ≤ netBudget) (hbud_old : liveTableCost entries ≤ liveUsed)
    (hrehash_fit : mapM.length + 1 ≤ Pure.fullCapacity (2 ^ k0) / 2)
    (hpost : rrPost pool block mapPtr entries mapM netBudget liveUsed sc ⊢
      post [.int .w64 0xffffffffffffffff#64])
    (hPostBupd : (|==> post [.int .w64 0xffffffffffffffff#64]) ⊢
      post [.int .w64 0xffffffffffffffff#64]) :
    let Urest : SepProp :=
      block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
      pool netBudget liveUsed (liveTableCount entries) sc
    RegionLiftTerm arm64V4Arch .erased (rrEnvCtx pool block) { tlsBase := 0#64 } hbReserveRehash_l2 ab
      post tailPost onExit sepPropState
      { entry := 4, bodyBlocks := List.range 51, exits := [] }
      (fun args w =>
        args = [.int .w64 mapPtr, .int .w64 (BitVec.ofNat 64 mapM.length),
                .int .w64 (BitVec.ofNat 64 (2 ^ k0) >>> 3),
                .int .w64 (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0))),
                .int .w64 (BitVec.ofNat 64 (2 ^ k0 - 1)),
                .int .w64 (BitVec.ofNat 64 (2 ^ k0))] ∧
        RipWorldOk mapPtr h.ctrl h k0 (ctrlBytesOf k0 entries) Urest oldSlab w)
      (fun _ _ _ => False) := by
  intro Urest args w F ⟨hArgs, hOrig, hB0, hB1, hWs, hUser⟩ _
  subst hArgs
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk0_2 hk0_30
  have hne_ent : entries ≠ [] := fun hn => by rw [hn] at hlen0; simp at hlen0; omega
  have hfc_lt := rr_fullCapacity_pow2_lt_u64 hk0_2 hk0_30
  have hitems_len : mapM.length = h.items.toNat :=
    (Pure.SwissTableInv_items_eq_length hinv_old href_old).symm
  have hmlen_lt : mapM.length < Pure.fullCapacity (2 ^ k0) := by omega
  have hctrl_ge : 16 * 2 ^ k0 ≤ h.ctrl.toNat := by omega
  have hctrl_nw : h.ctrl.toNat + (2 ^ k0 + 8) ≤ 2 ^ 64 := by
    unfold Pure.tableAllocBytes at hptr_u64; omega
  have ⟨k', _, _, hlen', hrip0⟩ :=
    Pure.RehashInPlaceInv_of_swissTableInv hinv_old href_old hne_ent
  have hk'_eq : k' = k0 := rr_pow2_inj (hlen'.symm.trans hlen0)
  subst k'
  let initCtrlEntries := entries.map Pure.rehashInitCtrlEntry
  let initSlots := entries.map Pure.BucketEntry.kv?
  have hinit_mir_eq :
      ctrlBytesOf k0 initCtrlEntries =
        Pure.mirrorCtrlBytes (2 ^ k0) ((entries.map Pure.BucketEntry.ctrlByte).map Pure.rehashCtrlByte) := by
    dsimp only [ctrlBytesOf, initCtrlEntries]; rw [Pure.map_ctrlByte_rehashInitCtrlEntry]
  have hcb_orig_len : (ctrlBytesOf k0 entries).length = 2 ^ k0 + 8 :=
    mirrorCtrlBytes_length (by simp [hlen0]) (pow2_ge4_cases hk0_2)
  have ho0 : w.mem.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩) := by rw [hOrig]; rfl
  -- Block 4: check `buckets == 0` (impossible since `2^k0 ≥ 4`)
  rr_enter rr_l2_blk4
  rr_steps
  rr_condBr
  · intro hz; exfalso
    have hnat := congrArg BitVec.toNat (eq_of_beq hz)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat; change 2 ^ k0 = 0 at hnat; omega
  · intro _
    -- Block 5: load `ctrl = *(mapPtr)` from Origin 0, compute chunk count, jump Block 6
    rr_enter rr_l2_blk5
    rr_steps
    refine rr_load_hdr64 (off := 0) (v := h.ctrl) ho0 (by simp [envGet, Val.as64]) hmap_bnd (by omega) hWs
      (by unfold MemState.readSlice; rw [hB0, rawMapHdrBytes_take_0, val_decodeLE_w64]) ?_
    rr_steps
    rr_br
    -- Shared continuation from Block 9 (`b9 → b22..21 → b25 → b26 → b49`)
    have hBlk9 : ∀ w9 : WorldState SepProp,
        RipWorldOk mapPtr h.ctrl h k0 (ctrlBytesOf k0 initCtrlEntries) Urest oldSlab w9 →
        (interpWorld (L := rrAtomIpm) sepPropState w9 ∗ F) ⊢
          rrWpBlock (rrEnvCtx pool block) ab post tailPost onExit 9
            [.int .w64 mapPtr, .int .w64 (BitVec.ofNat 64 mapM.length),
             .int .w64 (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0))),
             .int .w64 (BitVec.ofNat 64 (2 ^ k0 - 1)), .int .w64 h.ctrl] := fun w9 hW9 =>
      rehash_blk9_region mapPtr h entries mapM oldSlab k0 netBudget liveUsed sc
        hk0_2 hk0_30 hlen0 hmap_ne hmap_al hmap_bnd hmask_eq hitems_eq hptr_ne hptr_al
        hctrl_nat hptr_uva hptr_u64 hM0 hinv_old href_old hbud_le hbud_old hrehash_fit
        hrip0 hpost hPostBupd F w9 hW9
    -- Split `2 ^ k0 = 4` vs `8 ≤ 2 ^ k0`
    let origBs := ctrlBytesOf k0 entries
    rcases pow2_ge4_cases hk0_2 with h4 | h8
    · have hk2_eq : k0 = 2 := rr_pow2_inj h4
      subst hk2_eq
      have hcnt4 :
          (if ((BitVec.ofNat 64 (2 ^ 2) &&& 7#64) == 0#64) = true
           then BitVec.ofNat 64 (2 ^ 2) >>> 3
           else (BitVec.ofNat 64 (2 ^ 2) >>> 3) + 1#64) = BitVec.ofNat 64 1 := by decide
      rw [hcnt4]
      refine rehash_convert_loop_region mapPtr h.ctrl (BitVec.ofNat 64 (2 ^ 2))
        (BitVec.ofNat 64 (2 ^ 2 - 1)) (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ 2)))
        (BitVec.ofNat 64 mapM.length) h 2 origBs w.user hctrl_nw hcb_orig_len
        (by rw [hcb_orig_len]; omega) 8 (by rw [hcb_orig_len]; omega)
        _ w F ⟨1, 0, by decide, rfl, by simp, hOrig, hB0, by simpa [origBs] using hB1, hWs, rfl⟩
        fun b a' w7 _ ⟨hb7, ha7, hOrig7, hB0_7, hB1_7, hWs7, hUser7⟩ => ?_
      subst hb7; subst ha7
      -- Block 7 (`buckets = 4 < 8` -> Block 50 `memmove` via `wpOps_call_world_summary`!)
      rr_enter rr_l2_blk7
      rr_steps
      rr_condBr
      · intro _
        rr_enter rr_l2_blk50
        rr_steps
        let step1 := (origBs.take 8).map Pure.rehashCtrlByte ++ origBs.drop 8
        have horig_len12 : origBs.length = 12 := hcb_orig_len
        have hstep1_len : step1.length = 12 := by
          dsimp only [step1]; rw [List.length_append, List.length_map, List.length_take, List.length_drop]; omega
        have ho1_7 : w7.mem.origins[1]? = some (some ⟨.mut, ⟨h.ctrl, 12⟩⟩) := by rw [hOrig7]; rfl
        have hCallMemmove : (rrEnvCtx pool block).calls 4 3
            (V4CallSpec.ofShallowSummaryAt 3 memmoveSummary w7.mem [⟨1, 8, 4⟩, ⟨1, 0, 4⟩]) :=
          Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, w7.mem, 1, 8, 0, 4, ⟨.mut, ⟨h.ctrl, 12⟩⟩,
            ho1_7, rfl, hctrl_nw, by decide, by dsimp only; omega, hWs7, rfl⟩)))
        have hInst : InstOk w7.mem memmoveSummary [⟨1, 8, 4⟩, ⟨1, 0, 4⟩] := by
          refine InstOk.of_consumed_nil rfl rfl ?_ ?_
          · intro idx s' hs' hmut
            cases idx with
            | zero => simp at hs'; subst hs'; exact ⟨⟨.mut, ⟨h.ctrl, 12⟩⟩, ho1_7, rfl, hctrl_nw, by dsimp only; omega⟩
            | succ idx' => cases idx' <;> simp [memmoveSummary] at hmut
          · intro i j si sj hij hsi hsj _
            cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j' =>
                cases j' with
                | zero => simp at hsi hsj; subst hsi; subst hsj; right; right; decide
                | succ _ => simp at hsj
            | succ i' =>
              cases i' with
              | zero =>
                cases j with
                | zero => omega
                | succ j' =>
                  cases j' with
                  | zero => omega
                  | succ _ => simp at hsj
              | succ _ => simp at hsi
        refine wpOps_call_world_summary (S := memmoveSummary) (σ := [⟨1, 8, 4⟩, ⟨1, 0, 4⟩])
          hCallMemmove hInst ?_ ?_
        · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, memmoveSummary, sliceExtents, sliceExtent,
            sliceExtentAux]
          rw [ho1_7, BitVec.zero_or, show BitVec.ofNat 64 (2 ^ 2 - 1) + 1#64 = 4#64 from rfl]
          simp only [BitVec.add_zero]
          refine ⟨trivial, rfl, trivial, rfl, ?_, by change h.ctrl.toNat + 4 ≤ 2 ^ 64; omega⟩
          have hlt64 : h.ctrl.toNat + 8 < 2 ^ 64 := by omega
          rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
              show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlt64]; omega
        · intro rets outs fresh hPostM
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, memmoveSummary] at hPostM
          rcases hPostM with ⟨hRets, hOuts, hFresh⟩
          subst hRets; subst hOuts; subst hFresh
          dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
          rr_steps
          rr_br
          rw [BitVec.zero_or, BitVec.zero_or]
          dsimp only [WorldState.withMem, memmoveSummary]
          let stFin := w7.mem.applyCall [true, false] [⟨1, 8, 4⟩, ⟨1, 0, 4⟩]
            [w7.mem.readSlice ⟨1, 0, 4⟩] [] []
          have hStEq : stFin = w7.mem.writeSlice ⟨1, 8, 4⟩ (step1.take 4) := by
            dsimp only [stFin, MemState.applyCall, MemState.applyFresh, MemState.applyConsumed,
              MemState.applyWrites, MemState.readSlice]
            rw [hB1_7, List.drop_zero]
          have hOrig9 : stFin.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨h.ctrl, 2 ^ 2 + 8⟩⟩] := by
            rw [hStEq]; exact hOrig7
          have hB0_9 : stFin.bytes 0 = rawMapHdrBytes h := by
            rw [hStEq, ← hB0_7]; v4_frame
          have hB1_9 : stFin.bytes 1 = ctrlBytesOf 2 initCtrlEntries := by
            rw [hStEq]; dsimp only [MemState.writeSlice, MemState.writeOrigin]
            simp only [beq_self_eq_true, ↓reduceIte]
            rw [hB1_7]; unfold spliceBytes
            rw [show step1.drop (8 + 4) = [] from List.drop_of_length_le (by omega), List.append_nil]
            exact (Pure.mirrorCtrlBytes_four_rehash (primary := entries.map Pure.BucketEntry.ctrlByte)
              (by simp [hlen0])).trans hinit_mir_eq.symm
          have hWs9 : stFin.WellSized := by
            rw [hStEq]
            exact wellSized_writeSlice hWs7 (by simp [hstep1_len]) fun o ho' => by
              rw [ho1_7] at ho'; cases ho'; dsimp only; omega
          exact hBlk9 ⟨stFin, w7.user⟩ ⟨hOrig9, hB0_9, hB1_9, hWs9, hUser7.trans hUser⟩
      · intro hfalse; exfalso; revert hfalse; decide
    · -- `8 ≤ 2 ^ k0`: Block 6 (`2^k0 / 8` chunks) -> Block 7 -> Block 8 (copy first 8B to `ctrl + 2^k0`) -> Block 9
      have hk3 : 3 ≤ k0 := by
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
        rw [← hdiv8, Nat.and_two_pow_sub_one_eq_mod _ 3]; omega
      have hshr3 : BitVec.ofNat 64 (2 ^ k0) >>> 3 = BitVec.ofNat 64 (2 ^ k0 / 8) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
      have hcnt8 :
          (if ((BitVec.ofNat 64 (2 ^ k0) &&& 7#64) == 0#64) = true
           then BitVec.ofNat 64 (2 ^ k0) >>> 3
           else (BitVec.ofNat 64 (2 ^ k0) >>> 3) + 1#64) = BitVec.ofNat 64 (2 ^ k0 / 8) := by
        rw [hand0, hshr3]; simp
      rw [hcnt8]
      refine rehash_convert_loop_region mapPtr h.ctrl (BitVec.ofNat 64 (2 ^ k0))
        (BitVec.ofNat 64 (2 ^ k0 - 1)) (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)))
        (BitVec.ofNat 64 mapM.length) h k0 origBs w.user hctrl_nw hcb_orig_len
        (by rw [hcb_orig_len]; omega) (2 ^ k0) (by rw [hcb_orig_len]; omega)
        _ w F ⟨2 ^ k0 / 8, 0, by omega, by omega, by simp, hOrig, hB0, by simpa [origBs] using hB1, hWs, rfl⟩
        fun b a' w7 _ ⟨hb7, ha7, hOrig7, hB0_7, hB1_7, hWs7, hUser7⟩ => ?_
      subst hb7; subst ha7
      -- Block 7 (`buckets ≥ 8` -> Block 8)
      rr_enter rr_l2_blk7
      rr_steps
      rr_condBr
      · intro hlt8; exfalso
        have hlt : (BitVec.ofNat 64 (2 ^ k0)).toNat < 8 := by
          unfold BitVec.ult at hlt8; exact of_decide_eq_true hlt8
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt; omega
      · intro _
        let prim := entries.map Pure.BucketEntry.ctrlByte
        have hprim_len : prim.length = 2 ^ k0 := by simp [prim, hlen0]
        have hne4 : 2 ^ k0 ≠ 4 := by omega
        have htake_orig : origBs.take (2 ^ k0) = prim := by
          dsimp only [origBs, ctrlBytesOf, Pure.mirrorCtrlBytes]; simp only [hne4, ↓reduceIte]
          have ht := List.take_append_length (l₁ := prim) (l₂ := prim.take 8); rwa [hprim_len] at ht
        have hdrop_orig : origBs.drop (2 ^ k0) = prim.take 8 := by
          dsimp only [origBs, ctrlBytesOf, Pure.mirrorCtrlBytes]; simp only [hne4, ↓reduceIte]
          have hd := List.drop_append_length (l₁ := prim) (l₂ := prim.take 8); rwa [hprim_len] at hd
        let mapped := prim.map Pure.rehashCtrlByte
        have hmap_len : mapped.length = 2 ^ k0 := by simp [mapped, hprim_len]
        have hB1_7' : w7.mem.bytes 1 = mapped ++ prim.take 8 := by
          rw [hB1_7, htake_orig, hdrop_orig]
        have htot_len : (mapped ++ prim.take 8).length = 2 ^ k0 + 8 := by
          rw [List.length_append, hmap_len, List.length_take, hprim_len]; omega
        have ho1_7 : w7.mem.origins[1]? = some (some ⟨.mut, ⟨h.ctrl, 2 ^ k0 + 8⟩⟩) := by rw [hOrig7]; rfl
        rr_enter rr_l2_blk8
        refine rr_load_ctrl64 (oid := 1) (off := 0) ho1_7 rfl (by simp [envGet, Val.as64]) hctrl_nw (by omega) hWs7 ?_
        rr_steps
        refine rr_store_ctrl64 (oid := 1) (off := 2 ^ k0) ho1_7 rfl rfl hctrl_nw (by omega) hWs7
          fun hOrig8 hWs8 => ?_
        rr_br
        dsimp only [WorldState.withMem]
        let st8 := w7.mem.writeSlice ⟨1, 2 ^ k0, 8⟩ (leBytes64 (Pure.leWord64 (w7.mem.bytes 1) 0))
        have hle8 : leBytes64 (Pure.leWord64 (mapped ++ prim.take 8) 0) = mapped.take 8 := by
          have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := mapped ++ prim.take 8) (off := 0) (by omega)
          rwa [List.drop_zero, List.take_append_of_le_length (by omega)] at h1
        have htk_map : (mapped ++ prim.take 8).take (2 ^ k0) = mapped := by
          have ht := List.take_append_length (l₁ := mapped) (l₂ := prim.take 8); rwa [hmap_len] at ht
        have hdr_nil : (mapped ++ prim.take 8).drop (2 ^ k0 + 8) = [] := List.drop_of_length_le (by omega)
        have hB1_8 : st8.bytes 1 = ctrlBytesOf k0 initCtrlEntries := by
          dsimp only [st8, MemState.writeSlice, MemState.writeOrigin]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [hB1_7']; unfold spliceBytes
          rw [hle8, htk_map, hdr_nil, List.append_nil]
          exact (Pure.mirrorCtrlBytes_ge_eight_rehash h8 hprim_len).trans hinit_mir_eq.symm
        exact hBlk9 ⟨st8, w7.user⟩ ⟨hOrig8.trans hOrig7, by dsimp only [st8]; rw [← hB0_7]; v4_frame,
          hB1_8, hWs8, hUser7.trans hUser⟩

end -- public section

end CaseStudies.Hashbrown.Proofs.V4

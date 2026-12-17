/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControlOps
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableModel
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableRehashPure
public import VerifiedLibraries.RustStd.Proofs.Collections.SwissTableAt
public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableRehashProbe

/-!
# Verified `hashbrown::raw::RawTableInner::rehash_in_place` (`size_of = 8`) Template

Layout-independent machine-code template proof for Rust `hashbrown`'s crate-emitted
`RawTableInner::rehash_in_place` monomorphization for 8-byte buckets (`size_of = 8`;
`572` B / `143` instructions, `80` B stack frame, two `.call26` relocations at `+0x34` and
`+0x230` targeting `memmove`, and an indirect `blr x23` hasher callback).

Exports (together with `RawTableRehashProbe`):
- `RehashInPlaceUsizeAtomOk` — structural matcher for any crate-emitted `rehash_in_place` atom.
- `rehashHasherSpec` — indirect `FnMut(&mut RawTableInner, usize) -> u64` callback contract.
- `rehashInPlaceUsizeSpec` / `rehash_in_place_usize_atom_ok` — direct `RawTableInner` +
  `SwissBucketsBelowAt` + mirrored-control-slice contract.
- `rehashInPlaceUsizeSwissSpec` / `rehash_in_place_usize_swiss_atom_ok` — ready-to-use bridge over
  `SwissTableAt block 8 8 hashFn (fun p k _ => ptsToU64 p .full k) ctrl st`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure.SwissTable

public section

/-! ## 1. Exported `rehash_in_place` Contracts -/

/-- Direct contract for `RawTableInner::rehash_in_place` (`size_of = 8` buckets).
    Rehashes all occupied 8-byte buckets in place, eliminating all tombstones, updating the
    mirrored control slice and `RawTableInner::growth_left`, and preserving the exact KV set. -/
@[expose] def rehashInPlaceUsizeSpec (rawTablePtr dataPtr vtablePtr hasherPc ctrl growthLeftOld : BitVec 64)
    (dqVtable : Dfrac) (hashFn : BitVec 64 → BitVec 64)
    (st : SwissTableState (BitVec 64) Unit)
    (hasherStackNeed : Nat) (HasherEnv : SepProp) : AbiSpec where
  stackNeed := 80 + hasherStackNeed
  pre := fun rb =>
    ⌜rb.x0 = rawTablePtr ∧ rb.x1 = dataPtr ∧ rb.x2 = vtablePtr ∧
      st.Inv hashFn ∧ st.entries ≠ [] ∧
      8 * st.buckets ≤ ctrl.toNat ∧
      ctrl.toNat + st.buckets + GROUP_WIDTH < 2 ^ 63⌝ ∗
    ptsToU64 rawTablePtr .full ctrl ∗
    ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (st.buckets - 1)) ∗
    ptsToU64 (rawTablePtr + 16#64) .full growthLeftOld ∗
    ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 st.items) ∗
    ptsToU64 (vtablePtr + 40#64) dqVtable hasherPc ∗
    SwissBucketsBelowAt 8 usizeEntryRep ctrl st.entries ∗
    ptsTo ctrl .full (st.mirroredCtrl hashFn) ∗
    HasherEnv
  post := fun _ _ =>
    ∃ₛ st' : SwissTableState (BitVec 64) Unit,
      ⌜st'.Inv hashFn ∧
        st'.buckets = st.buckets ∧
        st'.items = st.items ∧
        st'.growthLeft = bucketToGrowthLeft st.buckets - st.items ∧
        st'.entries.countP BucketEntry.isDeleted = 0 ∧
        (∀ (key : BitVec 64) (val : Unit),
          (∃ i : Nat, st'.entries[i]? = some (.full key val)) ↔
          (∃ i : Nat, st.entries[i]? = some (.full key val)))⌝ ∗
      ptsToU64 rawTablePtr .full ctrl ∗
      ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (st'.buckets - 1)) ∗
      ptsToU64 (rawTablePtr + 16#64) .full (BitVec.ofNat 64 st'.growthLeft) ∗
      ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 st'.items) ∗
      ptsToU64 (vtablePtr + 40#64) dqVtable hasherPc ∗
      SwissBucketsBelowAt 8 usizeEntryRep ctrl st'.entries ∗
      ptsTo ctrl .full (st'.mirroredCtrl hashFn) ∗
      HasherEnv

#derive_abi_frames rehashInPlaceUsizeSpec

/-- `SwissTableAt` bridge contract for `RawTableInner::rehash_in_place` (`size_of = 8` buckets),
    framing allocator metadata and leading alignment padding automatically. -/
@[expose] def rehashInPlaceUsizeSwissSpec (block : BitVec 64 → Nat → SepProp)
    (rawTablePtr dataPtr vtablePtr hasherPc ctrl : BitVec 64)
    (dqVtable : Dfrac) (hashFn : BitVec 64 → BitVec 64)
    (st : SwissTableState (BitVec 64) Unit)
    (hasherStackNeed : Nat) (HasherEnv : SepProp) : AbiSpec where
  stackNeed := 80 + hasherStackNeed
  pre := fun rb =>
    ⌜rb.x0 = rawTablePtr ∧ rb.x1 = dataPtr ∧ rb.x2 = vtablePtr⌝ ∗
    ptsToU64 rawTablePtr .full ctrl ∗
    ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (st.buckets - 1)) ∗
    ptsToU64 (rawTablePtr + 16#64) .full (BitVec.ofNat 64 st.growthLeft) ∗
    ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 st.items) ∗
    ptsToU64 (vtablePtr + 40#64) dqVtable hasherPc ∗
    SwissTableAt block 8 8 hashFn usizeEntryRep ctrl st ∗
    HasherEnv
  post := fun _ _ =>
    ∃ₛ st' : SwissTableState (BitVec 64) Unit,
      ⌜st'.Inv hashFn ∧
        st'.buckets = st.buckets ∧
        st'.items = st.items ∧
        st'.growthLeft = bucketToGrowthLeft st.buckets - st.items ∧
        st'.entries.countP BucketEntry.isDeleted = 0 ∧
        (∀ (key : BitVec 64) (val : Unit),
          (∃ i : Nat, st'.entries[i]? = some (.full key val)) ↔
          (∃ i : Nat, st.entries[i]? = some (.full key val)))⌝ ∗
      ptsToU64 rawTablePtr .full ctrl ∗
      ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (st'.buckets - 1)) ∗
      ptsToU64 (rawTablePtr + 16#64) .full (BitVec.ofNat 64 st'.growthLeft) ∗
      ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 st'.items) ∗
      ptsToU64 (vtablePtr + 40#64) dqVtable hasherPc ∗
      SwissTableAt block 8 8 hashFn usizeEntryRep ctrl st' ∗
      HasherEnv

#derive_abi_frames rehashInPlaceUsizeSwissSpec

end

/-! ## 2. Inner Placement Loop, Outer Scan Loop, & Epilogue -/

private theorem ptsTo_pair64_eq (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) = ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b := by
  dsimp only [ptsToU64]; rw [ptsTo_append (by simp)]; simp

private theorem sep_move_front3 (A B C D : SepProp) : (A ∗ B ∗ C ∗ D) = (B ∗ C ∗ A ∗ D) := by
  rw [← sepConj_assoc A B, sepConj_comm A B, sepConj_assoc,
      ← sepConj_assoc A C, sepConj_comm A C, sepConj_assoc]

private theorem ctrl_getElem_eq_entry {k idx : Nat} {hashFn : BitVec 64 → BitVec 64}
    {entries : List (BucketEntry (BitVec 64) Unit)}
    (hk2 : 2 ≤ k) (hlc : entries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    readSlice (mirrorCtrlBytes (2 ^ k) (entries.map (BucketEntry.ctrlByte hashFn))) idx 1 =
      [(entries[idx]'(by omega)).ctrlByte hashFn] := by
  have hb48 := pow2_four_or_ge8 hk2
  have hplen : (entries.map (BucketEntry.ctrlByte hashFn)).length = 2 ^ k := by simp [hlc]
  have hmlen := mirrorCtrlBytes_length hplen hb48
  have h0 := mirrorCtrlBytes_getElem_groupLaneByte (primary := entries.map (BucketEntry.ctrlByte hashFn))
    (pos := idx) (lane := 0) (by rw [hplen]; exact hb48) (by rw [hplen]; exact hidx) (by decide)
  simp only [Nat.add_zero, hplen] at h0
  apply List.ext_getElem (by simp [readSlice]; omega)
  intro i hi1 hi2; obtain rfl : i = 0 := by simp at hi2; omega
  simp only [List.getElem_cons_zero, readSlice, List.getElem_take, List.getElem_drop, Nat.add_zero, h0]
  unfold groupLaneByte
  have hnp : ¬ ((entries.map (BucketEntry.ctrlByte hashFn)).length = 4 ∧ 4 ≤ idx + 0 ∧ idx + 0 < 8) := by
    rw [hplen]; intro ⟨h4, hge, _⟩; omega
  rw [ite_eq_right hnp, Nat.add_zero, hplen, Nat.mod_eq_of_lt hidx,
      List.getElem?_eq_getElem (by rw [hplen]; exact hidx), Option.getD_some, List.getElem_map]

/-- Phase 4 (`+0x94 → +0x194`): inner placement loop for bucket `scanIdx` (handles `sameGroup`,
    `moveEmpty`, and `swapDeleted` by induction on `ctrlEntries.countP isDeleted`). -/
private theorem rehash_place_slot_ok {onExit : ProcessOutcome → Prop}
    {ctx R HasherEnv : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hctx : ctx ⊢ CodeAtomLoaded rehashCanonAtom pl)
    {rawTablePtr dataPtr hasherPc ctrl growthLeftOld : BitVec 64}
    {k items scanIdx : Nat} {hashFn : BitVec 64 → BitVec 64}
    {origEntries : List (BucketEntry (BitVec 64) Unit)}
    {hasherStackNeed : Nat} {post : BitVec 64 → SepProp}
    (hhasher : ∀ (idx : Nat) (key : BitVec 64), idx < 2 ^ k →
      AbiCallOk onExit hasherPc ctx
        (rehashHasherSpec dataPtr rawTablePtr ctrl idx key (hashFn key) hasherStackNeed HasherEnv))
    (fuel : Nat)
    {ctrlEntries physEntries : List (BucketEntry (BitVec 64) Unit)}
    (hfuel : ctrlEntries.countP BucketEntry.isDeleted ≤ fuel)
    (hinv : RehashInPlaceInv hashFn k ctrlEntries physEntries origEntries scanIdx)
    (hscan : scanIdx < 2 ^ k)
    (hdel : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = .deleted)
    {rb : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx19 : rb.x19 = rawTablePtr) (hx20 : rb.x20 = dataPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 scanIdx) (hx22 : rb.x22 = BitVec.ofNat 64 (2 ^ k - 1))
    (hx23 : rb.x23 = hasherPc) (hx24 : rb.x24 = 0xff#64)
    (hx25 : rb.x25 = ctrl) (hx26 : rb.x26 = ~~~(BitVec.ofNat 64 scanIdx))
    (hcont : ∀ (rb' : MachineRegs) (ctrlEntries' physEntries' : List (BucketEntry (BitVec 64) Unit)),
      RehashInPlaceInv hashFn k ctrlEntries' physEntries' origEntries (scanIdx + 1) →
      CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x194#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp hasherStackNeed ∗
          RehashStateProp rawTablePtr ctrl growthLeftOld k items hashFn ctrlEntries' physEntries' HasherEnv ∗ R) post) :
    Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x94#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp hasherStackNeed ∗
        RehashStateProp rawTablePtr ctrl growthLeftOld k items hashFn ctrlEntries physEntries HasherEnv ∗ R) post := by
  induction fuel generalizing ctrlEntries physEntries rb with
  | zero =>
    exfalso
    have hlc := hinv.2.2.1
    have hpos : 0 < ctrlEntries.countP BucketEntry.isDeleted := by
      have hge := List.countP_pos_iff (p := BucketEntry.isDeleted) (l := ctrlEntries)
      exact hge.mpr ⟨.deleted, hdel ▸ List.getElem_mem (by omega : scanIdx < ctrlEntries.length), rfl⟩
    omega
  | succ fuel' ih =>
    have hk2 := hinv.1; have hk30 := hinv.2.1; have hlc := hinv.2.2.1; have hlp := hinv.2.2.2.1
    have hb48 := pow2_four_or_ge8 hk2
    have hpow4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
    have hplen : (ctrlEntries.map (BucketEntry.ctrlByte hashFn)).length = 2 ^ k := by simp [hlc]
    have hmlen := mirrorCtrlBytes_length hplen hb48
    obtain ⟨key, u, hphys⟩ := RehashInPlaceInv_phys_of_deleted hinv hscan hdel
    cases u
    refine rehash_select_slot_ok hctx hinv hscan hphys (hhasher scanIdx key hscan) hsp
      hx19 hx20 hx21 hx22 hx23 ?_
    intro rb1 newIdx hnew h1_0 h1_8 h1_9 h1_10 h1_11 hcs1 hnew_sp hge3
    have h1_19 : rb1.x19 = rawTablePtr := hcs1.x19_eq.trans hx19
    have h1_20 : rb1.x20 = dataPtr := hcs1.x20_eq.trans hx20
    have h1_21 : rb1.x21 = BitVec.ofNat 64 scanIdx := hcs1.x21_eq.trans hx21
    have h1_22 : rb1.x22 = BitVec.ofNat 64 (2 ^ k - 1) := hcs1.x22_eq.trans hx22
    have h1_23 : rb1.x23 = hasherPc := hcs1.x23_eq.trans hx23
    have h1_24 : rb1.x24 = 0xff#64 := hcs1.x24_eq.trans hx24
    have h1_25 : rb1.x25 = ctrl := hcs1.x25_eq.trans hx25
    have h1_26 : rb1.x26 = ~~~(BitVec.ofNat 64 scanIdx) := hcs1.x26_eq.trans hx26
    have h1_sp : rb1.sp = rb.sp := hcs1.sp_eq
    sym_steps to 0xec
    have hsame_eq :
        decide ((((rb1.x11 - rb1.x10) ^^^ (rb1.x21 - rb1.x10)) &&& rb1.x9) < 8#64) =
          rehashSameGroupTest (2 ^ k) scanIdx ((hashFn key).toNat % 2 ^ k) newIdx := by
      rw [h1_11, h1_10, h1_21, h1_9]
      exact decide_lt8_eq_rehashSameGroupTest (2 ^ k) scanIdx ((hashFn key).toNat % 2 ^ k) newIdx
    dsimp only [RehashStateProp]
    sym_branch hbr
    · -- Case 1: `sameGroup` (`+0x178 → +0x194`)
      have hsame_true : rehashSameGroupTest (2 ^ k) scanIdx ((hashFn key).toNat % 2 ^ k) newIdx = true := hbr
      have hf1 := focus_ctrl_byte_at (k := k) (idx := scanIdx) (ctrl := ctrl) (entries := ctrlEntries)
        (hashFn := hashFn) hk2 hlc hscan
      sep_rw [hf1]
      have haddr_w1 : rb1.x8 + rb1.x21 = ctrl + BitVec.ofNat 64 scanIdx := by rw [h1_8, h1_21]
      sym_steps to 0x188
      have hu1 := ptsTo_unfocus_write (base := ctrl) (addr := ctrl + BitVec.ofNat 64 scanIdx) (dq := .full)
        (fullBs := mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
        (off := scanIdx) (len := 1) (patch := [h2Tag (hashFn key)])
        (outBs := writeSlice (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
          scanIdx [h2Tag (hashFn key)]) rfl rfl rfl
      have hpts_w1 : ptsTo (ctrl + BitVec.ofNat 64 scanIdx) .full [BitVec.truncate 8 (rb1.x0 >>> 57)] =
          ptsTo (ctrl + BitVec.ofNat 64 scanIdx) .full [h2Tag (hashFn key)] := by rw [h1_0]; rfl
      sep_rw [hpts_w1]; sep_apply hu1
      have hlen_w1 : (writeSlice (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
          scanIdx [h2Tag (hashFn key)]).length = 2 ^ k + 8 := by
        rw [writeSlice_single_eq_set (by omega), List.length_set]; exact hmlen
      have hf2 := focus_ctrl_mirror_at (k := k) (idx := scanIdx) (ctrl := ctrl) hk30 hlen_w1
      dsimp only at hf2; sep_rw [hf2]
      have haddr_w2 : ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) scanIdx) =
          ctrl + (rb1.x9 &&& (rb1.x21 - 8#64)) + 8#64 := by
        rw [h1_9, h1_21, BitVec.and_comm]; exact (mirror_write_addr_eq ctrl (2 ^ k) scanIdx).symm
      have hpts_w2_pre : ptsTo (ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) scanIdx)) .full
            [(writeSlice (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
              scanIdx [h2Tag (hashFn key)])[mirrorWriteOffset (2 ^ k) scanIdx]'(by
                have := mirrorWriteOffset_lt (k := k) (idx := scanIdx) hk30; omega)] =
          ptsTo (ctrl + (rb1.x9 &&& (rb1.x21 - 8#64)) + 8#64) .full
            [(writeSlice (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
              scanIdx [h2Tag (hashFn key)])[mirrorWriteOffset (2 ^ k) scanIdx]'(by
                have := mirrorWriteOffset_lt (k := k) (idx := scanIdx) hk30; omega)] := by
        rw [haddr_w2]
      sep_rw [hpts_w2_pre]
      sym_steps to 0x194
      have hu2 := ptsTo_unfocus_write (base := ctrl)
        (addr := ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) scanIdx)) (dq := .full)
        (fullBs := writeSlice (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
          scanIdx [h2Tag (hashFn key)])
        (off := mirrorWriteOffset (2 ^ k) scanIdx) (len := 1) (patch := [h2Tag (hashFn key)])
        (outBs := mirrorCtrlBytes (2 ^ k) ((ctrlEntries.set scanIdx (.full key ())).map (BucketEntry.ctrlByte hashFn)))
        rfl rfl (setCtrl_mirror_entries (.full key ()) hk2 hk30 hlc hscan)
      have hpts_w2 : ptsTo (ctrl + (rb1.x9 &&& (rb1.x21 - 8#64)) + 8#64) .full
            [BitVec.truncate 8 (rb1.x0 >>> 57)] =
          ptsTo (ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) scanIdx)) .full [h2Tag (hashFn key)] := by
        rw [← haddr_w2, h1_0]; rfl
      sep_rw [hpts_w2]; sep_apply hu2
      have hinv' := (RehashInPlaceInv_step_sameGroup hinv hscan hnew hdel hphys hsame_true
        (if hk : k = 2 then Or.inl hk else Or.inr (hge3 (by omega)))).1
      refine Reaches.mono_pre (Entails.of_eq (sep_move_front3 _ _ _ _)) ?_
      refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        (hcont _ (ctrlEntries.set scanIdx (.full key ())) physEntries hinv' (CalleeSavedPreserved.trans hcs1 {}))
      dsimp only [RehashStateProp]; sep_perm
    · -- Case 2: `diffGroup` (`+0xf0 → +0x11c`, then `moveEmpty` or `swapDeleted`)
      have hsame_false : rehashSameGroupTest (2 ^ k) scanIdx ((hashFn key).toNat % 2 ^ k) newIdx = false := hbr
      obtain ⟨hk3, hne_ns⟩ := rehashSameGroupTest_false_ne hk2 hsame_false
      obtain ⟨step, lane, hst, hln, hmod, hprev⟩ := hge3 hk3
      have hf1 := focus_ctrl_byte_at (k := k) (idx := newIdx) (ctrl := ctrl) (entries := ctrlEntries)
        (hashFn := hashFn) hk2 hlc hnew
      sep_rw [hf1]
      have haddr_n1 : rb1.x8 + rb1.x11 = ctrl + BitVec.ofNat 64 newIdx := by rw [h1_8, h1_11]
      sym_steps to 0x104
      have hu1 := ptsTo_unfocus_write (base := ctrl) (addr := ctrl + BitVec.ofNat 64 newIdx) (dq := .full)
        (fullBs := mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
        (off := newIdx) (len := 1) (patch := [h2Tag (hashFn key)])
        (outBs := writeSlice (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
          newIdx [h2Tag (hashFn key)]) rfl rfl rfl
      have hpts_n1 : ptsTo (ctrl + BitVec.ofNat 64 newIdx) .full [BitVec.truncate 8 (rb1.x0 >>> 57)] =
          ptsTo (ctrl + BitVec.ofNat 64 newIdx) .full [h2Tag (hashFn key)] := by rw [h1_0]; rfl
      sep_rw [hpts_n1]; sep_apply hu1
      have hlen_n1 : (writeSlice (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
          newIdx [h2Tag (hashFn key)]).length = 2 ^ k + 8 := by
        rw [writeSlice_single_eq_set (by omega), List.length_set]; exact hmlen
      have hf2 := focus_ctrl_mirror_at (k := k) (idx := newIdx) (ctrl := ctrl) hk30 hlen_n1
      dsimp only at hf2; sep_rw [hf2]
      have haddr_n2 : ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) newIdx) =
          ctrl + ((rb1.x11 - 8#64) &&& rb1.x9) + 8#64 := by
        rw [h1_9, h1_11]; exact (mirror_write_addr_eq ctrl (2 ^ k) newIdx).symm
      have hpts_n2_pre : ptsTo (ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) newIdx)) .full
            [(writeSlice (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
              newIdx [h2Tag (hashFn key)])[mirrorWriteOffset (2 ^ k) newIdx]'(by
                have := mirrorWriteOffset_lt (k := k) (idx := newIdx) hk30; omega)] =
          ptsTo (ctrl + ((rb1.x11 - 8#64) &&& rb1.x9) + 8#64) .full
            [(writeSlice (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
              newIdx [h2Tag (hashFn key)])[mirrorWriteOffset (2 ^ k) newIdx]'(by
                have := mirrorWriteOffset_lt (k := k) (idx := newIdx) hk30; omega)] := by
        rw [haddr_n2]
      sep_rw [hpts_n2_pre]
      sym_steps to 0x11c
      let ctrl1 := ctrlEntries.set newIdx (.full key ())
      have hu2 := ptsTo_unfocus_write (base := ctrl)
        (addr := ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) newIdx)) (dq := .full)
        (fullBs := writeSlice (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
          newIdx [h2Tag (hashFn key)])
        (off := mirrorWriteOffset (2 ^ k) newIdx) (len := 1) (patch := [h2Tag (hashFn key)])
        (outBs := mirrorCtrlBytes (2 ^ k) (ctrl1.map (BucketEntry.ctrlByte hashFn)))
        rfl rfl (setCtrl_mirror_entries (.full key ()) hk2 hk30 hlc hnew)
      have hpts_n2 : ptsTo (ctrl + ((rb1.x11 - 8#64) &&& rb1.x9) + 8#64) .full
            [BitVec.truncate 8 (rb1.x0 >>> 57)] =
          ptsTo (ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) newIdx)) .full [h2Tag (hashFn key)] := by
        rw [← haddr_n2, h1_0]; rfl
      sep_rw [hpts_n2]; sep_apply hu2
      have hlc1 : ctrl1.length = 2 ^ k := by simp [ctrl1, hlc]
      have hmlen1 : (mirrorCtrlBytes (2 ^ k) (ctrl1.map (BucketEntry.ctrlByte hashFn))).length = 2 ^ k + 8 :=
        mirrorCtrlBytes_length (by simp [hlc1]) hb48
      have hbuck_new : rb1.x8 + ((~~~rb1.x11) <<< 3) = ctrl - BitVec.ofNat 64 (8 * (newIdx + 1)) := by
        rw [h1_8, h1_11]; exact ctrl_add_not_shl3_eq ctrl newIdx
      have hbuck_scan : rb1.x25 + (rb1.x26 <<< 3) = ctrl - BitVec.ofNat 64 (8 * (scanIdx + 1)) := by
        rw [h1_25, h1_26]; exact ctrl_add_not_shl3_eq ctrl scanIdx
      sym_branch hbr2
      · -- Subcase 2a: `moveEmpty` (`+0x1b8 → +0x1dc → +0x194`, `ctrlEntries[newIdx] = .empty`)
        have hemp_new : ctrlEntries[newIdx]'(by omega) = .empty := by
          cases hce : ctrlEntries[newIdx]'(by omega) <;>
            simp [hce, BucketEntry.ctrlByte, BucketEntry.isSpecial, TAG_EMPTY, TAG_DELETED] at hnew_sp hbr2 ⊢
        have hnew_nf := RehashInPlaceInv_phys_not_full_of_empty hinv hnew hemp_new
        have hf3 := focus_ctrl_byte_at (k := k) (idx := scanIdx) (ctrl := ctrl) (entries := ctrl1)
          (hashFn := hashFn) hk2 hlc1 hscan
        sep_rw [hf3]
        sep_rw [← ptsTo_pair64_eq rawTablePtr ctrl (BitVec.ofNat 64 (2 ^ k - 1))]
        sym_steps to 0x1bc
        sep_rw [ptsTo_pair64_eq rawTablePtr ctrl (BitVec.ofNat 64 (2 ^ k - 1))]
        have haddr_e1 : ctrl + rb1.x21 = ctrl + BitVec.ofNat 64 scanIdx := by rw [h1_21]
        sym_steps to 0x1c8
        have hu3 := ptsTo_unfocus_write (base := ctrl) (addr := ctrl + BitVec.ofNat 64 scanIdx) (dq := .full)
          (fullBs := mirrorCtrlBytes (2 ^ k) (ctrl1.map (BucketEntry.ctrlByte hashFn)))
          (off := scanIdx) (len := 1) (patch := [TAG_EMPTY])
          (outBs := writeSlice (mirrorCtrlBytes (2 ^ k) (ctrl1.map (BucketEntry.ctrlByte hashFn)))
            scanIdx [TAG_EMPTY]) rfl rfl rfl
        have hpts_e1 : ptsTo (ctrl + BitVec.ofNat 64 scanIdx) .full [BitVec.truncate 8 rb1.x24] =
            ptsTo (ctrl + BitVec.ofNat 64 scanIdx) .full [TAG_EMPTY] := by rw [h1_24]; rfl
        sep_rw [hpts_e1]; sep_apply hu3
        have hlen_e1 : (writeSlice (mirrorCtrlBytes (2 ^ k) (ctrl1.map (BucketEntry.ctrlByte hashFn)))
            scanIdx [TAG_EMPTY]).length = 2 ^ k + 8 := by
          rw [writeSlice_single_eq_set (by omega), List.length_set]; exact hmlen1
        have hf4 := focus_ctrl_mirror_at (k := k) (idx := scanIdx) (ctrl := ctrl) hk30 hlen_e1
        dsimp only at hf4; sep_rw [hf4]
        have haddr_e2 : ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) scanIdx) =
            ctrl + (BitVec.ofNat 64 (2 ^ k - 1) &&& (rb1.x21 - 8#64)) + 8#64 := by
          rw [h1_21, BitVec.and_comm]; exact (mirror_write_addr_eq ctrl (2 ^ k) scanIdx).symm
        have hpts_e2_pre : ptsTo (ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) scanIdx)) .full
              [(writeSlice (mirrorCtrlBytes (2 ^ k) (ctrl1.map (BucketEntry.ctrlByte hashFn)))
                scanIdx [TAG_EMPTY])[mirrorWriteOffset (2 ^ k) scanIdx]'(by
                  have := mirrorWriteOffset_lt (k := k) (idx := scanIdx) hk30; omega)] =
            ptsTo (ctrl + (BitVec.ofNat 64 (2 ^ k - 1) &&& (rb1.x21 - 8#64)) + 8#64) .full
              [(writeSlice (mirrorCtrlBytes (2 ^ k) (ctrl1.map (BucketEntry.ctrlByte hashFn)))
                scanIdx [TAG_EMPTY])[mirrorWriteOffset (2 ^ k) scanIdx]'(by
                  have := mirrorWriteOffset_lt (k := k) (idx := scanIdx) hk30; omega)] := by
          rw [haddr_e2]
        sep_rw [hpts_e2_pre]
        sym_steps to 0x1d4
        have hu4 := ptsTo_unfocus_write (base := ctrl)
          (addr := ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) scanIdx)) (dq := .full)
          (fullBs := writeSlice (mirrorCtrlBytes (2 ^ k) (ctrl1.map (BucketEntry.ctrlByte hashFn)))
            scanIdx [TAG_EMPTY])
          (off := mirrorWriteOffset (2 ^ k) scanIdx) (len := 1) (patch := [TAG_EMPTY])
          (outBs := mirrorCtrlBytes (2 ^ k) ((ctrl1.set scanIdx .empty).map (BucketEntry.ctrlByte hashFn)))
          rfl rfl (setCtrl_mirror_entries .empty hk2 hk30 hlc1 hscan)
        have hpts_e2 : ptsTo (ctrl + (BitVec.ofNat 64 (2 ^ k - 1) &&& (rb1.x21 - 8#64)) + 8#64) .full
              [BitVec.truncate 8 rb1.x24] =
            ptsTo (ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) scanIdx)) .full [TAG_EMPTY] := by
          rw [← haddr_e2, h1_24]; rfl
        sep_rw [hpts_e2]; sep_apply hu4
        -- Copy 8-byte bucket `scanIdx -> newIdx`, forget `scanIdx` to uninit.
        obtain ⟨RB2, hopen2, hclose2⟩ := swissBucketsBelowAt_focus2 8 usizeEntryRep ctrl physEntries
          (by omega : scanIdx < physEntries.length) (by omega : newIdx < physEntries.length) hne_ns.symm
        rw [hphys] at hopen2
        have huninit_new : SwissBucketAt 8 usizeEntryRep (ctrl - BitVec.ofNat 64 (8 * (newIdx + 1)))
              (physEntries[newIdx]'(by omega)) =
            ptsToUninit (ctrl - BitVec.ofNat 64 (8 * (newIdx + 1))) 8 := by
          cases hpn : physEntries[newIdx]'(by omega) with
          | empty => rfl
          | deleted => rfl
          | full _ _ => rw [hpn] at hnew_nf; simp [BucketEntry.isFull] at hnew_nf
        rw [huninit_new] at hopen2; dsimp only [SwissBucketAt, usizeEntryRep] at hopen2
        sep_apply hopen2
        refine Reaches.mono_pre (by sep_perm)
          (Reaches.materialize_uninit (ctrl - BitVec.ofNat 64 (8 * (newIdx + 1))) 8 fun oldBs holdLen => ?_)
        sym_steps to 0x1dc
        sym_step
        have hforget : ptsToU64 (ctrl - BitVec.ofNat 64 (8 * (scanIdx + 1))) .full key ⊢
            |==> ptsToUninit (ctrl - BitVec.ofNat 64 (8 * (scanIdx + 1))) 8 := by
          simpa [ptsToU64] using ptsTo_uninit_of_full (ctrl - BitVec.ofNat 64 (8 * (scanIdx + 1))) (leBytes64 key)
        refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
          ptsToU64 (ctrl - BitVec.ofNat 64 (8 * (scanIdx + 1))) .full key ∗ _)
          (sepConj_mono hforget Entails.rfl)) (Reaches.bupd_elim_pre ?_)
        have hclose2' := hclose2 .empty (.full key ())
        dsimp only [SwissBucketAt, usizeEntryRep] at hclose2'
        sep_apply hclose2'
        have hinv' := RehashInPlaceInv_step_moveEmpty hinv hscan hnew hdel hphys hsame_false hemp_new hst hln hmod hprev
        refine Reaches.mono_pre (Entails.of_eq (sep_move_front3 _ _ _ _)) ?_
        refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
          (hcont _ (ctrl1.set scanIdx .empty) ((physEntries.set scanIdx .empty).set newIdx (.full key ()))
            hinv' (CalleeSavedPreserved.trans hcs1 {}))
        dsimp only [RehashStateProp]; sep_perm
      · -- Subcase 2b: `swapDeleted` (`+0x120 → +0x130 → +0x94`, `ctrlEntries[newIdx] = .deleted`)
        have hdel_new : ctrlEntries[newIdx]'(by omega) = .deleted := by
          cases hce : ctrlEntries[newIdx]'(by omega) <;>
            simp [hce, BucketEntry.ctrlByte, BucketEntry.isSpecial, TAG_EMPTY, TAG_DELETED] at hnew_sp hbr2 ⊢
        obtain ⟨k2, u2, hphys_new⟩ := RehashInPlaceInv_phys_of_deleted hinv hnew hdel_new
        cases u2
        obtain ⟨RB2, hopen2, hclose2⟩ := swissBucketsBelowAt_focus2 8 usizeEntryRep ctrl physEntries
          (by omega : scanIdx < physEntries.length) (by omega : newIdx < physEntries.length) hne_ns.symm
        rw [hphys, hphys_new] at hopen2; dsimp only [SwissBucketAt, usizeEntryRep] at hopen2
        sep_apply hopen2
        sym_steps to 0x130
        have hclose2' := hclose2 (.full k2 ()) (.full key ())
        dsimp only [SwissBucketAt, usizeEntryRep] at hclose2'
        sep_apply hclose2'
        refine Reaches.mono_pre (Entails.of_eq (sep_move_front3 _ _ _ _)) ?_
        sym_step
        obtain ⟨hinv', hdel_dec⟩ :=
          RehashInPlaceInv_step_swapDeleted hinv hscan hnew hdel hphys hsame_false hdel_new hphys_new hst hln hmod hprev
        refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
          (ih (by omega) hinv' (by rw [List.getElem_set_ne hne_ns]; exact hdel)
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        · dsimp only [RehashStateProp]; rw [h1_sp]; sep_perm
        · dsimp only; rw [h1_sp]; exact hsp
        · exact h1_19
        · exact h1_20
        · exact h1_21
        · exact h1_22
        · exact h1_23
        · exact h1_24
        · exact h1_25
        · exact h1_26
        · intro rb' ce' pe' hinv_f hcs_f
          rw [h1_sp]
          exact hcont rb' ce' pe' hinv_f (CalleeSavedPreserved.trans hcs1 (CalleeSavedPreserved.trans {} hcs_f))

/-- Phase 5 (`+0x1a0 → +0x1e0`): outer loop scanning `scanIdx = 0 .. 2^k - 1`. -/
private theorem rehash_outer_scan_loop_ok {onExit : ProcessOutcome → Prop}
    {ctx R HasherEnv : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hctx : ctx ⊢ CodeAtomLoaded rehashCanonAtom pl)
    {rb0 : MachineRegs}
    {rawTablePtr dataPtr hasherPc ctrl growthLeftOld : BitVec 64}
    {k items : Nat} {hashFn : BitVec 64 → BitVec 64}
    {origEntries : List (BucketEntry (BitVec 64) Unit)}
    {hasherStackNeed : Nat} {post : BitVec 64 → SepProp}
    (hhasher : ∀ (idx : Nat) (key : BitVec 64), idx < 2 ^ k →
      AbiCallOk onExit hasherPc ctx
        (rehashHasherSpec dataPtr rawTablePtr ctrl idx key (hashFn key) hasherStackNeed HasherEnv))
    (rem : Nat) {scanIdx : Nat} (hrem : scanIdx + rem + 1 = 2 ^ k)
    {ctrlEntries physEntries : List (BucketEntry (BitVec 64) Unit)}
    (hinv : RehashInPlaceInv hashFn k ctrlEntries physEntries origEntries scanIdx)
    {rb : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0)
    (hsaved : RehashSavedRegs rb0 rb rawTablePtr dataPtr hasherPc k)
    (hx21 : rb.x21 = BitVec.ofNat 64 scanIdx)
    (hcont : ∀ (rb' : MachineRegs) (ctrlEntries' physEntries' : List (BucketEntry (BitVec 64) Unit)),
      RehashInPlaceInv hashFn k ctrlEntries' physEntries' origEntries (2 ^ k) →
      RehashSavedRegs rb0 rb' rawTablePtr dataPtr hasherPc k →
      Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x1e0#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 80#64) hasherStackNeed ∗
          RehashStateProp rawTablePtr ctrl growthLeftOld k items hashFn ctrlEntries' physEntries' HasherEnv ∗ R) post) :
    Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x1a0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 80#64) hasherStackNeed ∗
        RehashStateProp rawTablePtr ctrl growthLeftOld k items hashFn ctrlEntries physEntries HasherEnv ∗ R) post := by
  suffices hgen : ∀ (rem : Nat) {scanIdx : Nat}
      {ctrlEntries physEntries : List (BucketEntry (BitVec 64) Unit)} {rb : MachineRegs},
      scanIdx + rem + 1 = 2 ^ k →
      RehashInPlaceInv hashFn k ctrlEntries physEntries origEntries scanIdx →
      rb.sp.toNat % 16 = 0 →
      RehashSavedRegs rb0 rb rawTablePtr dataPtr hasherPc k →
      rb.x21 = BitVec.ofNat 64 scanIdx →
      Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x1a0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 80#64) hasherStackNeed ∗
          RehashStateProp rawTablePtr ctrl growthLeftOld k items hashFn ctrlEntries physEntries HasherEnv ∗ R) post from
    hgen rem hrem hinv hsp hsaved hx21
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro scanIdx ctrlEntries physEntries rb hrem hinv hsp hsaved hx21
    have hk2 := hinv.1; have hk30 := hinv.2.1; have hlc := hinv.2.2.1
    have hpow30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
    have hscan : scanIdx < 2 ^ k := by omega
    have hsp_eq : rb.sp = rb0.sp - 80#64 := hsaved.1
    have hx19 : rb.x19 = rawTablePtr := hsaved.2.2.1
    have hx20 : rb.x20 = dataPtr := hsaved.2.2.2.1
    have hx22 : rb.x22 = BitVec.ofNat 64 (2 ^ k - 1) := hsaved.2.2.2.2.1
    have hx23 : rb.x23 = hasherPc := hsaved.2.2.2.2.2.1
    have hx24 : rb.x24 = 0xff#64 := hsaved.2.2.2.2.2.2.1
    -- Shared continuation from `+0x194` (`cmp x21, x22; add x21, x21, #1; b.eq +0x1e0`).
    have hcont_194 : ∀ (rb1 : MachineRegs) (ce1 pe1 : List (BucketEntry (BitVec 64) Unit)),
        RehashInPlaceInv hashFn k ce1 pe1 origEntries (scanIdx + 1) →
        RehashSavedRegs rb0 rb1 rawTablePtr dataPtr hasherPc k →
        rb1.x21 = BitVec.ofNat 64 scanIdx →
        Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x194#64)
          (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 80#64) hasherStackNeed ∗
            RehashStateProp rawTablePtr ctrl growthLeftOld k items hashFn ce1 pe1 HasherEnv ∗ R) post := by
      intro rb1 ce1 pe1 hinv1 hsaved1 h1_21
      have h1_22 : rb1.x22 = BitVec.ofNat 64 (2 ^ k - 1) := hsaved1.2.2.2.2.1
      sym_steps to 0x19c
      sym_branch hbr_end
      · -- taken (`b.eq +0x1e0`): `scanIdx = 2 ^ k - 1`
        have hdone : scanIdx + 1 = 2 ^ k := by
          rw [h1_21, h1_22] at hbr_end
          have ht := congrArg BitVec.toNat (by simpa using hbr_end : BitVec.ofNat 64 scanIdx = BitVec.ofNat 64 (2 ^ k - 1))
          simp [Nat.mod_eq_of_lt (by omega : scanIdx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 64)] at ht
          omega
        rw [hdone] at hinv1
        exact hcont _ ce1 pe1 hinv1 hsaved1
      · -- fallthrough (`+0x1a0`): `scanIdx + 1 < 2 ^ k`
        have hne_end : scanIdx ≠ 2 ^ k - 1 := by
          intro heq; rw [h1_21, h1_22, heq] at hbr_end; simp at hbr_end
        have hrem_pos : 0 < rem := by omega
        refine ih (rem - 1) (by omega) (scanIdx := scanIdx + 1) (by omega) hinv1
          (by rw [hsaved1.1, ← hsp_eq]; exact hsp) hsaved1
          (by dsimp only; rw [h1_21]; apply BitVec.eq_of_toNat_eq
              simp [Nat.mod_eq_of_lt (by omega : scanIdx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : scanIdx + 1 < 2 ^ 64)])
    -- Step `+0x1a0..+0x1ac`: load `ctrl[scanIdx]` and check `== 0x80` (`TAG_DELETED`).
    dsimp only [RehashStateProp]
    sym_steps to 0x1a4
    have hf := focus_ctrl_byte_at (k := k) (idx := scanIdx) (ctrl := ctrl) (entries := ctrlEntries)
      (hashFn := hashFn) hk2 hlc hscan
    sep_rw [hf]
    have haddr_s : ctrl + rb.x21 = ctrl + BitVec.ofNat 64 scanIdx := by rw [hx21]
    sym_steps to 0x1ac
    have hu := ptsTo_unfocus_ro (base := ctrl) (addr := ctrl + BitVec.ofNat 64 scanIdx) (dq := .full)
      (fullBs := mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn)))
      (sliceBs := [(ctrlEntries[scanIdx]'(by omega)).ctrlByte hashFn])
      (off := scanIdx) (len := 1) rfl (ctrl_getElem_eq_entry hk2 hlc hscan).symm
    sep_apply hu
    sym_branch hbr_del
    · -- taken (`b.ne +0x194`): `ctrlEntries[scanIdx] ≠ .deleted`
      have hnot_del : ctrlEntries[scanIdx]'(by omega) ≠ .deleted := by
        intro hd; rw [hd] at hbr_del; simp [BucketEntry.ctrlByte, TAG_DELETED] at hbr_del
      have hinv' := RehashInPlaceInv_step_skip hinv hscan hnot_del
      refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        (hcont_194 _ ctrlEntries physEntries hinv' hsaved hx21)
      dsimp only [RehashStateProp]; sep_perm
    · -- fallthrough (`+0x1b0..+0x1b4 -> +0x94`): `ctrlEntries[scanIdx] = .deleted`
      have hdel : ctrlEntries[scanIdx]'(by omega) = .deleted := by
        cases hce : ctrlEntries[scanIdx]'(by omega) with
        | deleted => rfl
        | empty => simp [hce, BucketEntry.ctrlByte, TAG_EMPTY] at hbr_del
        | full k' _ =>
          simp [hce, BucketEntry.ctrlByte] at hbr_del
          have hlt := h2Tag_toNat_lt (hashFn k')
          have ht := congrArg BitVec.toNat (by simpa using hbr_del : BitVec.zeroExtend 32 (h2Tag (hashFn k')) = 128#32)
          simp at ht; omega
      sym_steps to 0x1b4
      sym_step
      refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        (rehash_place_slot_ok hctx (R := R) (growthLeftOld := growthLeftOld) (items := items)
          hhasher (ctrlEntries.countP BucketEntry.isDeleted) (Nat.le_refl _)
          hinv hscan hdel hsp hx19 hx20 hx21 hx22 hx23 hx24 rfl (by dsimp only; rw [hx21]) ?_)
      · dsimp only [RehashStateProp]; rw [hsp_eq]; sep_perm
      · intro rb1 ce1 pe1 hinv1 hcs1
        rw [hsp_eq]
        rcases hsaved with ⟨hs_sp, hs_29, hs_19, hs_20, hs_22, hs_23, hs_24, hs_27, hs_28,
          hs_d8, hs_d9, hs_d10, hs_d11, hs_d12, hs_d13, hs_d14, hs_d15⟩
        exact hcont_194 rb1 ce1 pe1 hinv1
          ⟨hcs1.sp_eq.trans hs_sp, hcs1.x29_eq.trans hs_29,
           hcs1.x19_eq.trans hs_19, hcs1.x20_eq.trans hs_20,
           hcs1.x22_eq.trans hs_22, hcs1.x23_eq.trans hs_23,
           hcs1.x24_eq.trans hs_24, hcs1.x27_eq.trans hs_27,
           hcs1.x28_eq.trans hs_28, hcs1.d8_eq.trans hs_d8,
           hcs1.d9_eq.trans hs_d9, hcs1.d10_eq.trans hs_d10,
           hcs1.d11_eq.trans hs_d11, hcs1.d12_eq.trans hs_d12,
           hcs1.d13_eq.trans hs_d13, hcs1.d14_eq.trans hs_d14,
           hcs1.d15_eq.trans hs_d15⟩
          (hcs1.x21_eq.trans hx21)

/-! ## 3. Canonical Full-Function Proof & Exported Theorems -/

private theorem rehash_in_place_cont_84 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded rehashCanonAtom pl)
    {rawTablePtr dataPtr vtablePtr hasherPc ctrl growthLeftOld : BitVec 64}
    {dqVtable : Dfrac} {hashFn : BitVec 64 → BitVec 64}
    {st : SwissTableState (BitVec 64) Unit}
    {hasherStackNeed k : Nat} {HasherEnv : SepProp} {rb0 rb84 : MachineRegs}
    (hhasher : ∀ (idx : Nat) (key : BitVec 64), idx < st.buckets →
      AbiCallOk onExit hasherPc ctx
        (rehashHasherSpec dataPtr rawTablePtr ctrl idx key (hashFn key) hasherStackNeed HasherEnv))
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : st.entries.length = 2 ^ k)
    (hitems : st.items = st.entries.countP BucketEntry.isFull)
    (hinv0 : RehashInPlaceInv hashFn k (st.entries.map rehashInitEntry) st.entries st.entries 0)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 80 ≤ rb0.sp.toNat)
    (h2 : rb84.x2 = vtablePtr)
    (hsp' : rb84.sp = rb0.sp - 80#64) (h19 : rb84.x19 = rawTablePtr) (h20 : rb84.x20 = dataPtr)
    (h22 : rb84.x22 = BitVec.ofNat 64 (2 ^ k - 1)) (h29 : rb84.x29 = rb0.sp - 80#64)
    (h27 : rb84.x27 = rb0.x27) (h28 : rb84.x28 = rb0.x28)
    (hd8 : rb84.simd.v8.truncate 64 = rb0.simd.v8.truncate 64)
    (hd9 : rb84.simd.v9.truncate 64 = rb0.simd.v9.truncate 64)
    (hd10 : rb84.simd.v10.truncate 64 = rb0.simd.v10.truncate 64)
    (hd11 : rb84.simd.v11.truncate 64 = rb0.simd.v11.truncate 64)
    (hd12 : rb84.simd.v12.truncate 64 = rb0.simd.v12.truncate 64)
    (hd13 : rb84.simd.v13.truncate 64 = rb0.simd.v13.truncate 64)
    (hd14 : rb84.simd.v14.truncate 64 = rb0.simd.v14.truncate 64)
    (hd15 : rb84.simd.v15.truncate 64 = rb0.simd.v15.truncate 64) :
    Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x84#64)
      (ctx ∗ regsOwn rb84 ∗ StackBelow (rb0.sp - 80#64) hasherStackNeed ∗
        ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToU64 (vtablePtr + 40#64) dqVtable hasherPc ∗
        RehashStateProp rawTablePtr ctrl growthLeftOld k st.items hashFn
          (st.entries.map rehashInitEntry) st.entries HasherEnv)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (80 + hasherStackNeed) ∗
        (rehashInPlaceUsizeSpec rawTablePtr dataPtr vtablePtr hasherPc ctrl growthLeftOld
          dqVtable hashFn st hasherStackNeed HasherEnv).post rb0 rb') := by
  have hpow4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  have hbuckets_eq : st.buckets = 2 ^ k := hlen
  have hsp80 : (rb0.sp - 80#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    simp only [BitVec.toNat_ofNat]; omega
  sym_steps to 0x90
  sym_step
  refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    (rehash_outer_scan_loop_ok hctx (rb0 := rb0) (growthLeftOld := growthLeftOld) (items := st.items)
      (R := ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
            ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
            ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
            ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            ptsToU64 (vtablePtr + 40#64) dqVtable hasherPc)
      (fun idx key hi => hhasher idx key (by rw [hbuckets_eq]; exact hi))
      (2 ^ k - 1) (scanIdx := 0) (by omega) hinv0 (by rw [hsp']; exact hsp80)
      ⟨hsp', h29, h19, h20, h22, rfl, rfl, h27, h28, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ rfl ?_)
  · sep_perm
  · intro rbE ceE peE hinvE hsavedE
    -- Epilogue (`+0x1e0 → ret`): update `growth_left`, restore callee-saves, free 80 B stack.
    obtain ⟨hdel0, hpt, hst'_inv, hkv⟩ := RehashInPlaceInv_finish hinvE
    let st' : SwissTableState (BitVec 64) Unit :=
      { entries := ceE
        growthLeft := bucketToGrowthLeft (2 ^ k) - st.entries.countP BucketEntry.isFull
        items := st.entries.countP BucketEntry.isFull }
    have hbuck_congr : SwissBucketsBelowAt 8 usizeEntryRep ctrl peE ⊢
        SwissBucketsBelowAt 8 usizeEntryRep ctrl st'.entries :=
      swissBucketsBelowFrom_congr_finish 8 usizeEntryRep ctrl 0 peE ceE
        (by rw [hinvE.2.2.1, hinvE.2.2.2.1]) (fun j hx hy => hpt j hy hx)
    dsimp only [RehashStateProp]
    sep_apply hbuck_congr
    rcases hsavedE with ⟨hE_sp, _, hE_19, _, _, _, _, hE_27, hE_28,
      hE_d8, hE_d9, hE_d10, hE_d11, hE_d12, hE_d13, hE_d14, hE_d15⟩
    have hE_sp_align : rbE.sp.toNat % 16 = 0 := by rw [hE_sp]; exact hsp80
    sym_steps to 0x208
    have hgl_store := bv64_growth_left_eq (items := st.items) hk2 hk30 (by rw [hitems]; exact hinvE.2.2.2.2.2.1)
    have hgl_pts : ptsToU64 (rawTablePtr + 16#64) .full
        ((if decide (BitVec.ofNat 64 (2 ^ k - 1) < 8#64) = true then BitVec.ofNat 64 (2 ^ k - 1)
          else (BitVec.ofNat 64 (2 ^ k - 1) + 1#64) >>> 3 <<< 3 -
               (BitVec.ofNat 64 (2 ^ k - 1) + 1#64) >>> 3) - BitVec.ofNat 64 st.items) =
        ptsToU64 (rawTablePtr + 16#64) .full (BitVec.ofNat 64 st'.growthLeft) := by
      dsimp only [st']; rw [← hitems]; congr 1
      simpa only [decide_eq_true_eq] using hgl_store
    sym_steps to 0x21c
    -- Restore 80 B stack and return via `x30`.
    stack_frame join (rb0.sp - 80#64); sym_stack_free
    conv => arg 3; simp only [hE_sp, BitVec.sub_add_cancel]
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine pure_sepConj_intro_left ⟨hst'_inv, hinvE.2.2.1.trans hlen.symm, hitems.symm,
      by dsimp only [st']; rw [hbuckets_eq, hitems], hdel0, hkv⟩ ?_
    have hmctrl_eq : mirrorCtrlBytes (2 ^ k) (ceE.map (BucketEntry.ctrlByte hashFn)) =
        st'.mirroredCtrl hashFn := by
      dsimp only [SwissTableState.mirroredCtrl, SwissTableState.ctrlBytes, SwissTableState.buckets, st']
      rw [hinvE.2.2.1]
    rw [hmctrl_eq, show st'.buckets = 2 ^ k from hinvE.2.2.1, show st'.items = st.items from hitems.symm, hgl_pts]
    sep_perm

private theorem rehash_in_place_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded rehashCanonAtom pl)
    (hven_mm : pl.veneerAt rehashCanonAtom.id 0x230 = none)
    (hmemmove : ∀ (dstBs srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (rawTablePtr dataPtr vtablePtr hasherPc ctrl growthLeftOld : BitVec 64)
    (dqVtable : Dfrac) (hashFn : BitVec 64 → BitVec 64)
    (st : SwissTableState (BitVec 64) Unit)
    (hasherStackNeed : Nat) (HasherEnv : SepProp)
    (hhasher : ∀ (idx : Nat) (key : BitVec 64), idx < st.buckets →
      AbiCallOk onExit hasherPc ctx
        (rehashHasherSpec dataPtr rawTablePtr ctrl idx key (hashFn key) hasherStackNeed HasherEnv)) :
    AbiCallOk onExit (pl.atomAddr rehashCanonAtom.id) ctx
      (rehashInPlaceUsizeSpec rawTablePtr dataPtr vtablePtr hasherPc ctrl growthLeftOld
        dqVtable hashFn st hasherStackNeed HasherEnv) := by
  sym_open_inv as ⟨hx0, hx1, hx2, hst_inv, hst_ne, hctrl_lo, hctrl_hi⟩
  obtain ⟨k, hk2, hk30, hlen, hitems, hinv0⟩ := RehashInPlaceInv_of_tableInv hst_inv hst_ne
  have hpow4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  have hpow30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  have hb48 := pow2_four_or_ge8 hk2
  have hbuckets_eq : st.buckets = 2 ^ k := hlen
  have hplen_orig : (st.ctrlBytes hashFn).length = 2 ^ k := by simp [SwissTableState.ctrlBytes, hlen]
  have hmlen_orig : (st.mirroredCtrl hashFn).length = 2 ^ k + 8 := by
    dsimp only [SwissTableState.mirroredCtrl]; rw [hbuckets_eq]
    exact mirrorCtrlBytes_length hplen_orig hb48
  -- Allocate 80 B stack frame & split into 5 × 16 B callee-save slots.
  sym_stack_alloc 80
  stack_frame split (rb0.sp - 80#64) [16, 16, 16, 16, 16]
  have hsp80 : (rb0.sp - 80#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub]; simp; omega
  sep_rw [← ptsTo_pair64_eq rawTablePtr ctrl (BitVec.ofNat 64 (st.buckets - 1))]
  norm_regs; conv => arg 3; simp only [hx0, hx1, hx2, hbuckets_eq]
  sym_steps to 0x24
  sep_rw [ptsTo_pair64_eq rawTablePtr ctrl (BitVec.ofNat 64 (2 ^ k - 1))]
  -- `adds x8, x22, #1; b.lo +0x44`: always taken since `2 ^ k - 1 + 1 = 2 ^ k < 2 ^ 64` (no carry).
  sym_branch hbr_add
  · -- taken (`+0x44`)
    sym_steps to 0x5c
    have hcont_84 := fun rb84 =>
      rehash_in_place_cont_84 hctx (vtablePtr := vtablePtr) (dqVtable := dqVtable)
        (HasherEnv := HasherEnv) (growthLeftOld := growthLeftOld) (rb0 := rb0) (rb84 := rb84)
        hhasher hk2 hk30 hlen hitems hinv0 hsp hsp_bound
    -- Execute Phase 1 SIMD convert loop and mirror tail (`k = 2` vs `k ≥ 3`).
    let Rconv : SepProp :=
      StackBelow (rb0.sp - 80#64) hasherStackNeed ∗
      ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
      ptsToU64 rawTablePtr .full ctrl ∗
      ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ k - 1)) ∗
      ptsToU64 (rawTablePtr + 16#64) .full growthLeftOld ∗
      ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 st.items) ∗
      ptsToU64 (vtablePtr + 40#64) dqVtable hasherPc ∗
      SwissBucketsBelowAt 8 usizeEntryRep ctrl st.entries ∗ HasherEnv
    by_cases hk2_eq : k = 2
    · subst hk2_eq
      have hconv_init : ptsTo ctrl .full (st.mirroredCtrl hashFn) =
          ptsTo ctrl .full (rehashConvPrefix (st.mirroredCtrl hashFn) 0) := by simp
      sep_rw [hconv_init]
      refine Reaches.mono_pre (Entails.of_eq (sep_move_front3 _ _ _ _)) ?_
      refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        (rehash_convert_loop_ok hctx (R := Rconv) (bs := st.mirroredCtrl hashFn) (ctrl := ctrl)
          1 (by decide) (off := 0) (by omega) (by omega) ?_ ?_ ?_ ?_)
      · dsimp only [Rconv]; simp only [Nat.add_sub_cancel_left]; sep_perm
      · dsimp only; rfl
      · simp
      · dsimp only; rfl
      · intro rb74 h74_2 h74_8 h74_9 hcs74
        have h74_8' : rb74.x8 = 4#64 := by dsimp only at h74_8; exact h74_8
        have h74_9' : rb74.x9 = ctrl := by dsimp only at h74_9; exact h74_9
        have h74_2' : rb74.x2 = vtablePtr := by dsimp only at h74_2; exact h74_2
        sym_steps to 0x78
        sym_branch hbr4
        · -- taken (`b.lo +0x220`): `buckets = 4 < 8`, call `memmove(ctrl + 8, ctrl, 4)`
          sym_steps to 0x230
          have hpre_split :
              ptsTo ctrl .full (rehashConvPrefix (st.mirroredCtrl hashFn) (0 + 8 * 1)) =
              ptsTo ctrl .full ((st.ctrlBytes hashFn).map rehashCtrlByte) ∗
              ptsTo (ctrl + 4#64) .full [TAG_EMPTY, TAG_EMPTY, TAG_EMPTY, TAG_EMPTY] ∗
              ptsTo (ctrl + 8#64) .full (st.ctrlBytes hashFn) := by
            have h4 : rehashConvPrefix (st.mirroredCtrl hashFn) 8 =
                (st.ctrlBytes hashFn).map rehashCtrlByte ++
                [TAG_EMPTY, TAG_EMPTY, TAG_EMPTY, TAG_EMPTY] ++ st.ctrlBytes hashFn := by
              have hdef : st.mirroredCtrl hashFn =
                  st.ctrlBytes hashFn ++ [TAG_EMPTY, TAG_EMPTY, TAG_EMPTY, TAG_EMPTY] ++ st.ctrlBytes hashFn := by
                dsimp only [SwissTableState.mirroredCtrl, mirrorCtrlBytes]; rw [hbuckets_eq]; rfl
              have hlen4 : (st.ctrlBytes hashFn).length = 4 := hplen_orig
              have htake : (st.mirroredCtrl hashFn).take 8 =
                  st.ctrlBytes hashFn ++ [TAG_EMPTY, TAG_EMPTY, TAG_EMPTY, TAG_EMPTY] := by
                rw [hdef, List.take_append_of_le_length (by simp [hlen4]), List.take_of_length_le (by simp [hlen4])]
              have hdrop : (st.mirroredCtrl hashFn).drop 8 = st.ctrlBytes hashFn := by
                rw [hdef, List.drop_append]; simp [hlen4]
              unfold rehashConvPrefix
              rw [htake, hdrop, List.map_append]; rfl
            rw [show 0 + 8 * 1 = 8 by decide, h4, ptsTo_append (by simp [hplen_orig]),
                ptsTo_append (by simp [hplen_orig]), sepConj_assoc]
            simp [hplen_orig]
          sep_rw [hpre_split]
          dsimp only [Rconv]
          have hsp74 : rb74.sp = rb0.sp - 80#64 := hcs74.sp_eq
          have hsp74_align : rb74.sp.toNat % 16 = 0 := by rw [hsp74]; exact hsp80
          have hlen_mm : (st.ctrlBytes hashFn).length = rb74.x8.toNat := by rw [h74_8', hplen_orig]; rfl
          have hlen_mm2 : ((st.ctrlBytes hashFn).map rehashCtrlByte).length = rb74.x8.toNat := by simp [hlen_mm]
          have hwrap1 : (rb74.x9 + 8#64).toNat + rb74.x8.toNat ≤ 2 ^ 64 := by
            rw [h74_9', h74_8', BitVec.toNat_add]; simp [GROUP_WIDTH, hbuckets_eq] at hctrl_hi ⊢; omega
          have hwrap2 : rb74.x9.toNat + rb74.x8.toNat ≤ 2 ^ 64 := by
            rw [h74_9', h74_8']; simp [GROUP_WIDTH, hbuckets_eq] at hctrl_hi ⊢; omega
          rw [← hsp74, ← h74_9']
          sym_call (hmemmove (st.ctrlBytes hashFn) ((st.ctrlBytes hashFn).map rehashCtrlByte))
          rw [h74_9']
          sym_open_inv
          sym_steps to 0x238
          sym_step
          have hjoin4 :
              (ptsTo (ctrl + 8#64) .full ((st.ctrlBytes hashFn).map rehashCtrlByte) ∗
               ptsTo ctrl .full ((st.ctrlBytes hashFn).map rehashCtrlByte) ∗
               ptsTo (ctrl + 4#64) .full [TAG_EMPTY, TAG_EMPTY, TAG_EMPTY, TAG_EMPTY]) ⊢
              ptsTo ctrl .full (mirrorCtrlBytes 4 ((st.entries.map rehashInitEntry).map (BucketEntry.ctrlByte hashFn))) := by
            rw [map_ctrlByte_rehashInitEntry hashFn st.entries]
            dsimp only [SwissTableState.ctrlBytes] at *
            have hEq : mirrorCtrlBytes 4 ((st.entries.map (BucketEntry.ctrlByte hashFn)).map rehashCtrlByte) =
                (st.entries.map (BucketEntry.ctrlByte hashFn)).map rehashCtrlByte ++
                [TAG_EMPTY, TAG_EMPTY, TAG_EMPTY, TAG_EMPTY] ++
                (st.entries.map (BucketEntry.ctrlByte hashFn)).map rehashCtrlByte := by
              unfold mirrorCtrlBytes; rfl
            rw [hEq, ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen])]
            simp [hlen]; sep_perm
          rw [hsp74]
          sep_apply hjoin4
          refine Reaches.mono_pre (Entails.of_eq (sep_move_front3 _ _ _ _)) ?_
          refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
            (hcont_84 _ h74_2' rfl hcs74.x19_eq hcs74.x20_eq hcs74.x22_eq hcs74.x29_eq
              hcs74.x27_eq hcs74.x28_eq
              (hcs.d8_eq.trans hcs74.d8_eq) (hcs.d9_eq.trans hcs74.d9_eq)
              (hcs.d10_eq.trans hcs74.d10_eq) (hcs.d11_eq.trans hcs74.d11_eq)
              (hcs.d12_eq.trans hcs74.d12_eq) (hcs.d13_eq.trans hcs74.d13_eq)
              (hcs.d14_eq.trans hcs74.d14_eq) (hcs.d15_eq.trans hcs74.d15_eq))
          dsimp only [RehashStateProp]; sep_perm
        · exfalso; rw [h74_8'] at hbr4; simp at hbr4
    · -- `k ≥ 3` (`buckets ≥ 8`): `rem = 2 ^ k / 8`, then inline 8-byte mirror copy (`+0x7c..+0x80`)
      have hk3 : 3 ≤ k := by omega
      have h8le : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk3
      have hdvd8 : 8 ∣ 2 ^ k := ⟨2 ^ (k - 3), by rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega⟩
      have hrem_mul : 8 * (2 ^ k / 8) = 2 ^ k := Nat.mul_div_cancel' hdvd8
      have hrem_pos : 0 < 2 ^ k / 8 := by omega
      have hconv_init : ptsTo ctrl .full (st.mirroredCtrl hashFn) =
          ptsTo ctrl .full (rehashConvPrefix (st.mirroredCtrl hashFn) 0) := by simp
      sep_rw [hconv_init]
      refine Reaches.mono_pre (Entails.of_eq (sep_move_front3 _ _ _ _)) ?_
      have hx8_bv : BitVec.ofNat 64 (2 ^ k - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      have hx10_ge8 :
          (if ((BitVec.ofNat 64 (2 ^ k - 1) + 1#64 &&& 7#64) == 0#64) = true
           then (BitVec.ofNat 64 (2 ^ k - 1) + 1#64) >>> 3
           else (BitVec.ofNat 64 (2 ^ k - 1) + 1#64) >>> 3 + 1#64) = BitVec.ofNat 64 (2 ^ k / 8) := by
        rw [hx8_bv]
        have hmod8 : (BitVec.ofNat 64 (2 ^ k) &&& 7#64) = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [and_bucketMask_toNat _ (k := 3) (by decide), BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64)]
          exact Nat.mod_eq_zero_of_dvd hdvd8
        rw [hmod8]; simp
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 ^ k / 8 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
      refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        (rehash_convert_loop_ok hctx (R := Rconv) (bs := st.mirroredCtrl hashFn) (ctrl := ctrl)
          (2 ^ k / 8) hrem_pos (off := 0) (by omega) (by omega) ?_ ?_ ?_ ?_)
      · dsimp only [Rconv]; simp only [Nat.add_sub_cancel_left]; sep_perm
      · dsimp only; exact hx10_ge8
      · simp
      · dsimp only; rfl
      · intro rb74 h74_2 h74_8 h74_9 hcs74
        have h74_8' : rb74.x8 = BitVec.ofNat 64 (2 ^ k) := by dsimp only at h74_8; exact h74_8.trans hx8_bv
        have h74_9' : rb74.x9 = ctrl := by dsimp only at h74_9; exact h74_9
        sym_steps to 0x78
        sym_branch hbr8
        · exfalso
          rw [h74_8'] at hbr8
          have hlt8 : (BitVec.ofNat 64 (2 ^ k)).toNat < 8 := by simpa [BitVec.lt_def] using hbr8
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64)] at hlt8; omega
        · -- fallthrough (`+0x7c..+0x80`): copy first 8 bytes to `ctrl + 2 ^ k`
          let bsConv := rehashConvPrefix (st.mirroredCtrl hashFn) (2 ^ k)
          have hconv_eq : rehashConvPrefix (st.mirroredCtrl hashFn) (0 + 8 * (2 ^ k / 8)) = bsConv := by
            simp [bsConv, hrem_mul]
          rw [hconv_eq]
          have hlen_conv : bsConv.length = 2 ^ k + 8 := by
            dsimp only [bsConv]; rw [rehashConvPrefix_length]; exact hmlen_orig
          have hf_lo := ptsTo_focus_eq_simplified (base := ctrl) (addr := ctrl) (dq := .full)
            (fullBs := bsConv) (sliceBs := leBytes64 (leWord64 bsConv 0))
            (off := 0) (len := 8) (by simp) (by omega) (readSlice_eight_eq_leBytes64 bsConv 0 (by omega))
          sep_rw [hf_lo]
          sym_steps to 0x80
          have hu_lo := ptsTo_unfocus_ro (base := ctrl) (addr := ctrl) (dq := .full)
            (fullBs := bsConv) (sliceBs := leBytes64 (leWord64 bsConv 0))
            (off := 0) (len := 8) (by simp) (readSlice_eight_eq_leBytes64 bsConv 0 (by omega)).symm
          sep_apply hu_lo
          have hf_hi := ptsTo_focus_eq_simplified (base := ctrl) (addr := ctrl + BitVec.ofNat 64 (2 ^ k))
            (dq := .full) (fullBs := bsConv) (sliceBs := leBytes64 (leWord64 bsConv (2 ^ k)))
            (off := 2 ^ k) (len := 8) rfl (by omega) (readSlice_eight_eq_leBytes64 bsConv (2 ^ k) (by omega))
          sep_rw [hf_hi]
          have haddr_hi : rb74.x9 + rb74.x8 = ctrl + BitVec.ofNat 64 (2 ^ k) := by rw [h74_9', h74_8']
          sym_steps to 0x84
          have hmir_eq : writeSlice bsConv (2 ^ k) (leBytes64 (leWord64 bsConv 0)) =
              mirrorCtrlBytes (2 ^ k) ((st.entries.map rehashInitEntry).map (BucketEntry.ctrlByte hashFn)) := by
            rw [map_ctrlByte_rehashInitEntry hashFn st.entries]
            have htake_orig : (st.mirroredCtrl hashFn).take (2 ^ k) = st.ctrlBytes hashFn := by
              dsimp only [SwissTableState.mirroredCtrl]; rw [hbuckets_eq]
              exact mirrorCtrlBytes_take_buckets hk3 hplen_orig
            have htake_conv : bsConv.take (2 ^ k) = (st.ctrlBytes hashFn).map rehashCtrlByte := by
              dsimp only [bsConv]; rw [rehashConvPrefix_take_self, htake_orig]
            have h8_conv : leBytes64 (leWord64 bsConv 0) = ((st.ctrlBytes hashFn).map rehashCtrlByte).take 8 := by
              rw [← readSlice_eight_eq_leBytes64 bsConv 0 (by omega)]
              have : readSlice bsConv 0 8 = (bsConv.take (2 ^ k)).take 8 := by
                simp [readSlice, List.take_take, Nat.min_eq_left h8le]
              rw [this, htake_conv]
            rw [h8_conv]
            unfold writeSlice
            have hdrop0 : bsConv.drop (2 ^ k + (((st.ctrlBytes hashFn).map rehashCtrlByte).take 8).length) = [] := by
              apply List.drop_eq_nil_of_le
              simp [hlen_conv]; omega
            rw [htake_conv, hdrop0, List.append_nil]
            dsimp only [SwissTableState.ctrlBytes]
            unfold mirrorCtrlBytes
            rw [ite_eq_right (by omega : ¬ (2 ^ k = 4))]
          have hu_hi := ptsTo_unfocus_write (base := ctrl) (addr := ctrl + BitVec.ofNat 64 (2 ^ k))
            (dq := .full) (fullBs := bsConv) (off := 2 ^ k) (len := 8)
            (patch := leBytes64 (leWord64 bsConv 0))
            (outBs := mirrorCtrlBytes (2 ^ k) ((st.entries.map rehashInitEntry).map (BucketEntry.ctrlByte hashFn)))
            rfl (by simp) hmir_eq
          sep_apply hu_hi
          refine Reaches.mono_pre (Entails.of_eq (sep_move_front3 _ _ _ _)) ?_
          refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
            (hcont_84 _ h74_2 hcs74.sp_eq hcs74.x19_eq hcs74.x20_eq hcs74.x22_eq hcs74.x29_eq
              hcs74.x27_eq hcs74.x28_eq hcs74.d8_eq hcs74.d9_eq hcs74.d10_eq hcs74.d11_eq
              hcs74.d12_eq hcs74.d13_eq hcs74.d14_eq hcs74.d15_eq)
          dsimp only [RehashStateProp, Rconv]; sep_perm
  · -- fallthrough (`+0x28`): impossible since `2 ^ k - 1 + 1 < 2 ^ 64` has no carry
    exfalso
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 64)] at hbr_add
    simp [show 2 ^ k - 1 + 1 < 18446744073709551616 by omega] at hbr_add

public section

/-- Placement-generic `AbiCallOk` template for any crate-emitted `RawTableInner::rehash_in_place`
    (`size_of = 8`) atom matching `RehashInPlaceUsizeAtomOk`. -/
theorem rehash_in_place_usize_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memmoveTarget : TargetRef) (atom : CodeAtom)
    (hok : RehashInPlaceUsizeAtomOk memmoveTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hnonweak : pl.isUndefWeakTarget memmoveTarget = false)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemmove : ∀ (dstBs srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.resolveTarget memmoveTarget 0) ctx (memmoveSpec .full dstBs srcBs))
    (rawTablePtr dataPtr vtablePtr hasherPc ctrl growthLeftOld : BitVec 64)
    (dqVtable : Dfrac) (hashFn : BitVec 64 → BitVec 64)
    (st : SwissTableState (BitVec 64) Unit)
    (hasherStackNeed : Nat) (HasherEnv : SepProp)
    (hhasher : ∀ (idx : Nat) (key : BitVec 64), idx < st.buckets →
      AbiCallOk onExit hasherPc ctx
        (rehashHasherSpec dataPtr rawTablePtr ctrl idx key (hashFn key) hasherStackNeed HasherEnv)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rehashInPlaceUsizeSpec rawTablePtr dataPtr vtablePtr hasherPc ctrl growthLeftOld
        dqVtable hashFn st hasherStackNeed HasherEnv) := by
  let pl' : LinkPlacement :=
    { pl with
      atomAddr := fun id => if id == rehashCanonAtom.id then pl.atomAddr atom.id else pl.atomAddr id
      symAddr := fun name => if name == "memmove" then pl.resolveTarget memmoveTarget 0 else pl.symAddr name
      veneerAt := fun _ _ => none }
  have hbase : pl.atomAddr atom.id = pl'.atomAddr rehashCanonAtom.id := by simp [pl']
  have hmm_addr : pl'.resolveTarget rehashCanonMemmoveTarget 0 = pl.resolveTarget memmoveTarget 0 := by
    simp [pl', rehashCanonMemmoveTarget, LinkPlacement.resolveTarget]
  let f : RelocSite → RelocSite := fun r => { r with target := rehashCanonMemmoveTarget }
  have hloaded : CodeAtomLoaded atom pl = CodeAtomLoaded rehashCanonAtom pl' :=
    codeAtomLoaded_branch26_map_eq atom rehashCanonAtom pl pl' f
      hok.align_eq hok.bytes_eq hbase (by rw [hok.relocs_eq]; rfl)
      (by
        intro r hr; rw [hok.relocs_eq] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact Or.inl rfl)
      (by
        intro r hr; rw [hok.relocs_eq] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          exact ⟨rfl, rfl, by simpa [f] using hmm_addr.symm,
            by change pl.isUndefWeakTarget memmoveTarget = false; exact hnonweak⟩)
      hven (fun _ => rfl)
  rw [hbase]
  exact rehash_in_place_canon_ok (pl := pl') (hcode.trans (Entails.of_eq hloaded)) rfl
    (by simpa [pl'] using hmemmove) rawTablePtr dataPtr vtablePtr hasherPc ctrl growthLeftOld
    dqVtable hashFn st hasherStackNeed HasherEnv hhasher

/-- `SwissTableAt` bridge theorem for `RawTableInner::rehash_in_place` (`size_of = 8`). -/
theorem rehash_in_place_usize_swiss_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memmoveTarget : TargetRef) (atom : CodeAtom)
    (hok : RehashInPlaceUsizeAtomOk memmoveTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hnonweak : pl.isUndefWeakTarget memmoveTarget = false)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemmove : ∀ (dstBs srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.resolveTarget memmoveTarget 0) ctx (memmoveSpec .full dstBs srcBs))
    (block : BitVec 64 → Nat → SepProp)
    (rawTablePtr dataPtr vtablePtr hasherPc ctrl : BitVec 64)
    (dqVtable : Dfrac) (hashFn : BitVec 64 → BitVec 64)
    (st : SwissTableState (BitVec 64) Unit)
    (hasherStackNeed : Nat) (HasherEnv : SepProp)
    (hhasher : ∀ (idx : Nat) (key : BitVec 64), idx < st.buckets →
      AbiCallOk onExit hasherPc ctx
        (rehashHasherSpec dataPtr rawTablePtr ctrl idx key (hashFn key) hasherStackNeed HasherEnv)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rehashInPlaceUsizeSwissSpec block rawTablePtr dataPtr vtablePtr hasherPc ctrl
        dqVtable hashFn st hasherStackNeed HasherEnv) := by
  have hcall := rehash_in_place_usize_atom_ok memmoveTarget atom hok hven hnonweak hcode hmemmove
    rawTablePtr dataPtr vtablePtr hasherPc ctrl (BitVec.ofNat 64 st.growthLeft)
    dqVtable hashFn st hasherStackNeed HasherEnv hhasher
  intro rb cap hsp hcap
  dsimp only [rehashInPlaceUsizeSwissSpec, SwissTableAt]
  let ctrlOff := tableCtrlOffset 8 8 st.buckets
  let totalBytes := tableAllocBytes 8 8 st.buckets
  let Frame : SepProp :=
    ptsToUninit (ctrl - BitVec.ofNat 64 ctrlOff) (ctrlOff - 8 * st.buckets) ∗
    block (ctrl - BitVec.ofNat 64 ctrlOff) totalBytes
  let Body : SepProp :=
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
    ptsToU64 rawTablePtr .full ctrl ∗
    ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (st.buckets - 1)) ∗
    ptsToU64 (rawTablePtr + 16#64) .full (BitVec.ofNat 64 st.growthLeft) ∗
    ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 st.items) ∗
    ptsToU64 (vtablePtr + 40#64) dqVtable hasherPc ∗
    SwissBucketsBelowAt 8 usizeEntryRep ctrl st.entries ∗
    ptsTo ctrl .full (st.mirroredCtrl hashFn) ∗ HasherEnv ∗ Frame
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = rawTablePtr ∧ rb.x1 = dataPtr ∧ rb.x2 = vtablePtr⌝ ∗
      ⌜st.Inv hashFn ∧ 0 < 8 ∧ 0 < 8 ∧ 0 < st.buckets ∧
        ctrlOff ≤ ctrl.toNat ∧ ctrl.toNat + st.buckets + GROUP_WIDTH < 2 ^ 63 ∧
        (ctrl - BitVec.ofNat 64 ctrlOff).toNat % tableCtrlAlign 8 = 0⌝ ∗ Body)
    (by dsimp only [Body, Frame, ctrlOff, totalBytes]; sep_perm)
    (Reaches.pure_left fun hregs => Reaches.pure_left fun htab => ?_)
  dsimp only [Body]
  rcases hregs with ⟨hx0, hx1, hx2⟩
  rcases htab with ⟨hinv, _, _, hpos, hctrl_off, hctrl_hi, halign⟩
  have hne : st.entries ≠ [] := by
    intro he; rw [SwissTableState.buckets, he] at hpos; simp at hpos
  have hle_ctrl : 8 * st.buckets ≤ ctrl.toNat := by
    have hge : tableCtrlOffset 8 8 st.buckets = 8 * st.buckets :=
      tableCtrlOffset_of_dvd ⟨st.buckets, by simp [tableCtrlAlign, GROUP_WIDTH]⟩
    omega
  have hfr := Reaches.frame Frame (hcall rb cap hsp hcap)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hfr)
  · dsimp only [rehashInPlaceUsizeSpec]
    refine Entails.trans (by sep_perm : _ ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       (ptsToU64 rawTablePtr .full ctrl ∗ ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (st.buckets - 1)) ∗
        ptsToU64 (rawTablePtr + 16#64) .full (BitVec.ofNat 64 st.growthLeft) ∗
        ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 st.items) ∗
        ptsToU64 (vtablePtr + 40#64) dqVtable hasherPc ∗
        SwissBucketsBelowAt 8 usizeEntryRep ctrl st.entries ∗
        ptsTo ctrl .full (st.mirroredCtrl hashFn) ∗ HasherEnv)) ∗ Frame) ?_
    exact sepConj_mono (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hinv, hne, hle_ctrl, hctrl_hi⟩ Entails.rfl)))) Entails.rfl
  · intro pc'
    dsimp only [rehashInPlaceUsizeSpec]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs ?_
    rw [sepConj_assoc]
    refine sepConj_mono Entails.rfl ?_
    rw [sepConj_assoc]
    refine sepConj_mono Entails.rfl ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun st' => Entails.trans ?_ (sepExists_intro _ st')
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hst' => pure_sepConj_intro_left hst' ?_
    have hbuck_eq : st'.buckets = st.buckets := hst'.2.1
    have htab_post : st'.Inv hashFn ∧ 0 < 8 ∧ 0 < 8 ∧ 0 < st'.buckets ∧
        tableCtrlOffset 8 8 st'.buckets ≤ ctrl.toNat ∧
        ctrl.toNat + st'.buckets + GROUP_WIDTH < 2 ^ 63 ∧
        (ctrl - BitVec.ofNat 64 (tableCtrlOffset 8 8 st'.buckets)).toNat % tableCtrlAlign 8 = 0 := by
      rw [hbuck_eq]
      exact ⟨hst'.1, by decide, by decide, hpos, hctrl_off, hctrl_hi, halign⟩
    dsimp only [Frame, ctrlOff, totalBytes]
    refine Entails.trans (by rw [hbuck_eq]; sep_perm : _ ⊢
      ptsToU64 rawTablePtr .full ctrl ∗ ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (st'.buckets - 1)) ∗
      ptsToU64 (rawTablePtr + 16#64) .full (BitVec.ofNat 64 st'.growthLeft) ∗
      ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 st'.items) ∗
      ptsToU64 (vtablePtr + 40#64) dqVtable hasherPc ∗
      (ptsToUninit (ctrl - BitVec.ofNat 64 (tableCtrlOffset 8 8 st'.buckets))
        (tableCtrlOffset 8 8 st'.buckets - 8 * st'.buckets) ∗
       SwissBucketsBelowAt 8 usizeEntryRep ctrl st'.entries ∗
       ptsTo ctrl .full (st'.mirroredCtrl hashFn) ∗
       block (ctrl - BitVec.ofNat 64 (tableCtrlOffset 8 8 st'.buckets))
        (tableAllocBytes 8 8 st'.buckets)) ∗ HasherEnv) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono (pure_sepConj_intro_left htab_post Entails.rfl) Entails.rfl)))))

end

end VerifiedLibraries.RustStd.Collections

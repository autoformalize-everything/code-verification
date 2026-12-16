/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import CaseStudies.Hashbrown.Proofs.V2.SimdStep
public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
import CaseStudies.Hashbrown.Proofs.Pure.SwissTable
import CaseStudies.Hashbrown.Generated.RemoveDecomp
import ProofLib.VDec.V2
import ProofLib.VDec.IR.SimdLib

/-!
# Machine Verification of `hashbrown_remove` (`CaseStudies.Hashbrown.Proofs.Remove`)

Verifies `hashbrown_remove(&mut map, k)` against `hbRemoveSpec` via `ProofLib.VDec.V2` +
`ProofLib.IPM`:
- Unallocated empty path (`entries = []`, `bucketMask = 0`): probes the static 8-byte `0xff`
  empty control group once, misses all `h2Tag` lanes, sees `TAG_EMPTY` via `cmeq8b + umaxv8b`,
  and returns `x0 = 0` without modifying memory.
- Allocated triangular 8-byte NEON probe loop (`hb_remove_outer_loop`, `hb_remove_inner_loop`,
  `hb_remove_blk6`, `hb_remove_blk10`) proved directly on `RemoveDecomp.hbRemoveIR` and lifted to
  `AbiCallOk` via `VDec.V2.liftFn_abiCallOk_decompiled_noRelocs`:
  - On miss (`TAG_EMPTY` reached): returns `x0 = 0` with `entries' = entries` and
    `cliMapErase k m = m`.
  - On match (`entries[idx]? = some (.full k v)`): inspects the 8-byte control groups after `idx`
    and before `idx` (`tz + lz ≤ 7` → `TAG_EMPTY` + `growthLeft + 1`; `tz + lz ≥ 8` →
    `TAG_DELETED` + `+1` tombstone), writes primary and mirror control bytes, decrements `items`,
    reads `v` into `x1`, disposes the bucket slot to `ptsToUninit` via `|==>`, and returns `x0 = 1`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.IPM AtomSep.ABI.V2
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated
open VDec.IR VDec.V2

/-! ## 1. Pure Probe, BitVec, & SwissTable Helpers -/

private theorem assocLookup_eq_cliMapLookup (k : BitVec 64) :
    ∀ m : CliMap, assocLookup k m = cliMapLookup k m
  | [] => rfl
  | (_k', _v') :: rest => by
    unfold assocLookup cliMapLookup
    split
    · rfl
    · exact assocLookup_eq_cliMapLookup k rest

private theorem assocErase_eq_cliMapErase (k : BitVec 64) :
    ∀ m : CliMap, assocErase k m = cliMapErase k m
  | [] => rfl
  | (_k', _v') :: rest => by
    unfold assocErase cliMapErase
    split
    · exact assocErase_eq_cliMapErase k rest
    · rw [assocErase_eq_cliMapErase k rest]

private theorem cliMap_nil_of_entries_nil {m : CliMap}
    (href : RefinesAssocMap [] m) : m = [] := by
  have hlen : m.length = 0 := href.2.1.symm
  cases m with
  | nil => rfl
  | cons _ _ => simp at hlen

private theorem cliMapLookup_none_of_probe_empty
    {entries : List BucketEntry} {k growthLeft items step emptyLane : Nat}
    {m : CliMap} (key : BitVec 64)
    (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hempty_lt : emptyLane < 8)
    (hempty : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) step) emptyLane = TAG_EMPTY)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match : ∀ s l : Nat, s ≤ step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
      ∀ val : BitVec 64,
        entries[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key val)) :
    cliMapLookup key m = none := by
  rw [← assocLookup_eq_cliMapLookup]
  cases hlook : assocLookup key m with
  | none => rfl
  | some val =>
    exfalso
    obtain ⟨idx, hget⟩ := (href.2.2 key val).mp hlook
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, hprobe⟩
    · simp at hget
    · obtain ⟨s, l, _, hl_lt, hnot_pad, hmod, hprev_ne⟩ := hprobe idx key val hget
      rw [hlen] at hnot_pad hmod hprev_ne
      by_cases hgt : step < s
      · exact hprev_ne step emptyLane hgt hempty_lt hempty
      · have hgl_eq : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key := by
          unfold groupLaneByte; rw [hlen]; simp only [hnot_pad, ↓reduceIte, hmod, hget]; rfl
        exact hno_match s l (by omega) hl_lt hgl_eq val (hmod ▸ hget)

private theorem countLeadingZeros_loop_eq (bv : BitVec 64) :
    ∀ k : Nat, Arm64.countLeadingZeros.loop bv k = Pure.clz64.loop bv k
  | 0 => rfl
  | k' + 1 => by
    unfold Arm64.countLeadingZeros.loop Pure.clz64.loop
    split
    · rfl
    · exact countLeadingZeros_loop_eq bv k'

private theorem countLeadingZeros64_eq_clz64 (bv : BitVec 64) :
    Arm64.countLeadingZeros bv = Pure.clz64 bv :=
  countLeadingZeros_loop_eq bv 64

private theorem reverseBits64_eq_rbit64 (bv : BitVec 64) :
    Arm64.reverseBits bv = Pure.rbit64 bv := rfl

private theorem and_two_pow_sub_one_eq (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask_toNat x (by omega), BitVec.toNat_ofNat]
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hlt : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  omega

private theorem bv64_sub_add (a b c : BitVec 64) : a - (b + c) = a - b - c := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem inner_slot_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  have _ := hidx
  unfold bucketSlotAddr
  have h16 : ((BitVec.ofNat 64 idx) <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [show (0xfffffffffffffff0#64 : BitVec 64) = -16#64 from rfl,
      ← BitVec.sub_eq_add_neg, ← bv64_sub_add, h16]

private theorem inner_val_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff8#64 =
      bucketSlotAddr ctrl idx + 8#64 := by
  rw [← inner_slot_addr_eq ctrl hidx, BitVec.add_assoc]
  rfl

private theorem irPackMask8_eq_pure (p : Nat → Bool) :
    VDec.IR.packMask8 p = Pure.packMask8 p := by
  have aux : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((if b0 then 0x01#8 else 0#8) ||| (if b1 then 0x02#8 else 0#8) |||
       (if b2 then 0x04#8 else 0#8) ||| (if b3 then 0x08#8 else 0#8) |||
       (if b4 then 0x10#8 else 0#8) ||| (if b5 then 0x20#8 else 0#8) |||
       (if b6 then 0x40#8 else 0#8) ||| (if b7 then 0x80#8 else 0#8)) =
      Pure.mkByte8 b7 b6 b5 b4 b3 b2 b1 b0 := by decide
  exact aux (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)

private theorem irExpandByteMask_eq_pure (m : BitVec 8) :
    VDec.IR.expandByteMask m = Pure.expandByteMask m := by
  have aux : ∀ x : BitVec 8, VDec.IR.expandByteMask x = Pure.expandByteMask x := by decide +kernel
  exact aux m

private theorem dup8b_h2Tag_trunc32 (key : BitVec 64) :
    ((fxState key >>> 57).truncate 32).truncate 8 = h2Tag key := by
  unfold h2Tag
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem word64OfBytesLE_take_drop {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    Arm64.word64OfBytesLE ((bs.drop off).take 8) 0 = leWord64 bs off := by
  change Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0 = leWord64 bs off
  rw [show AtomSep.Pure.readSlice bs off 8 = leBytes64 (leWord64 bs off) from
    (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).symm]
  exact AtomSep.Pure.word64OfBytesLE_leBytes64 (leWord64 bs off)

private theorem clear_bit8_getLsbD (m8 : BitVec 8) {lane j : Nat}
    (hl : lane < 8) (hj : j < 8) :
    (m8 &&& ~~~(1#8 <<< lane)).getLsbD j = (m8.getLsbD j && (j != lane)) := by
  have h1 : ∀ d < 8, (1#8 : BitVec 8).getLsbD d = decide (d = 0) := by
    intro d hd; match d with | 0 => rfl | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hj, decide_true, Bool.true_and]
  by_cases hlt : j < lane
  · have hne : (j != lane) = true := bne_iff_ne.mpr (by omega)
    simp [hlt, hne]
  · rw [h1 (j - lane) (by omega)]
    by_cases heq : j = lane
    · subst heq; simp
    · have hne : (j != lane) = true := bne_iff_ne.mpr heq
      have hsub : j - lane ≠ 0 := by omega
      simp [hlt, hne, hsub]

private theorem clear_bit8_lt {m8 : BitVec 8} {lane : Nat}
    (hl : lane < 8) (hset : m8.getLsbD lane = true) :
    (m8 &&& ~~~(1#8 <<< lane)).toNat < m8.toNat := by
  have hle : (m8 &&& ~~~(1#8 <<< lane)).toNat ≤ m8.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hne : m8 &&& ~~~(1#8 <<< lane) ≠ m8 := by
    intro heq
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD lane) heq
    rw [clear_bit8_getLsbD m8 hl hl] at hbit
    simp [hset] at hbit
  exact Nat.lt_of_le_of_ne hle (fun h => hne (BitVec.eq_of_toNat_eq h))

private theorem full_of_groupLaneByte_eq_h2Tag {entries : List BucketEntry} {k pos lane : Nat}
    {key : BitVec 64}
    (hlen : entries.length = 2 ^ k)
    (hgl : groupLaneByte entries pos lane = h2Tag key) :
    ∃ k' v' : BitVec 64,
      entries[(pos + lane) % (2 ^ k)]? = some (.full k' v') ∧ h2Tag k' = h2Tag key := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hidx_lt : (pos + lane) % (2 ^ k) < entries.length := by rw [hlen]; exact Nat.mod_lt _ hpow_pos
  have hnot_pad : ¬(entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) := by
    intro hpad
    have : groupLaneByte entries pos lane = TAG_EMPTY := by
      unfold groupLaneByte; simp [hpad]
    exact h2Tag_ne_tagEmpty key (hgl.symm.trans this)
  obtain ⟨e, he⟩ : ∃ e, entries[(pos + lane) % (2 ^ k)]? = some e :=
    ⟨entries[(pos + lane) % (2 ^ k)]'hidx_lt, List.getElem?_eq_getElem hidx_lt⟩
  have hcb : e.ctrlByte = h2Tag key := by
    rw [hlen] at hnot_pad
    unfold groupLaneByte at hgl
    simp only [hlen, hnot_pad, ↓reduceIte, he] at hgl
    exact hgl
  obtain ⟨k', v', rfl, hh2⟩ := isFull_of_ctrlByte_eq_h2Tag hcb
  exact ⟨k', v', he, hh2⟩

private theorem pow2_shape {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · exact Or.inl (by subst h2; rfl)
  · exact Or.inr (by have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 3 ≤ k by omega); omega)

private theorem fullCapacity_lt_pow2 {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) < 2 ^ k := by
  have hlo : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2; omega
  unfold fullCapacity
  split
  · omega
  · split
    · omega
    · have hk4 : 4 ≤ k := by
        match k with | 0 | 1 | 2 | 3 => omega | _ + 4 => omega
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [Nat.pow_add]
      have hm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
      change (2 ^ m * 8) / 8 * 7 < 2 ^ m * 8
      rw [Nat.mul_div_cancel _ (by omega)]
      omega

private theorem probeGroupPos_step_succ (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    (BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) step) + BitVec.ofNat 64 ((step + 1) * 8)) &&&
      BitVec.ofNat 64 (2 ^ k - 1) =
    BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (step + 1)) := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hlt : probeGroupPos hash (2 ^ k) (step + 1) < 2 ^ k := by
    unfold probeGroupPos; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  rw [Nat.mul_comm (step + 1) 8]
  apply BitVec.eq_of_toNat_eq
  rw [probeGroupPos_succ_bv hash hk hstep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## 2. Ownership Opening/Closing, Bucket Focusing, & V2 `CallSpec` -/

private abbrev noKeyInGroup (entries : List BucketEntry) (k pos : Nat) (key : BitVec 64) : Prop :=
  ∀ l < 8, groupLaneByte entries pos l = h2Tag key →
    ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)

private abbrev ctrlBytesOf (k : Nat) (entries : List BucketEntry) : List (BitVec 8) :=
  mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)

private abbrev hbRemoveCallSpec (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) : CallSpec :=
  .fn2_pair
    (pre := fun a0 a1 => ⌜a0 = mapPtr ∧ a1 = k⌝ ∗ U64MapOwn block mapPtr entries m)
    (post := fun _ _ r0 r1 =>
      ∃ₛ entries' : List BucketEntry,
        ⌜entries'.length = entries.length ∧
          entries'.countP BucketEntry.isDeleted ≤
            entries.countP BucketEntry.isDeleted + (if (cliMapLookup k m).isSome then 1 else 0) ∧
          (match cliMapLookup k m with
           | some v => r0 = 1#64 ∧ r1 = v
           | none => r0 = 0#64)⌝ ∗
        U64MapOwn block mapPtr entries' (cliMapErase k m))

private theorem u64MapOwn_open (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) :
    U64MapOwn block mapPtr entries m ⊢
      ∃ₛ h : RawMapHdr,
        ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m⌝ ∗
        ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
        ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
        ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
        TableBackingOwn block h entries := by
  unfold U64MapOwn rawMapHdrOwn ptsToU64
  ipm enter
  ipm have exists h, [pure hp, [hc, hb, hg, hi], hBack] from hyp H
  ipm goal exists h
  ipm goal split left []
  · ipm goal pure; exact hp
  · ipm frame

private theorem u64MapOwn_close (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) (h : RawMapHdr)
    (hp : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m) :
    (ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
     ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
     ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
     ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
     TableBackingOwn block h entries) ⊢
      U64MapOwn block mapPtr entries m := by
  unfold U64MapOwn rawMapHdrOwn ptsToU64
  ipm enter
  ipm goal exists h
  ipm goal split left []
  · ipm goal pure; exact hp
  · ipm frame

private theorem tableBackingOwn_open_alloc (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List BucketEntry) {k : Nat} (hlen : entries.length = 2 ^ k) :
    TableBackingOwn block h entries ⊢
      ⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
        h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
        h.items = BitVec.ofNat 64 h.items.toNat ∧
        h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
        h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ 2 ^ 64⌝ ∗
      block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
      TableBucketsOwn h.ctrl entries ∗
      ptsTo h.ctrl .full (ctrlBytesOf k entries) := by
  have hne : entries.isEmpty = false := by
    cases entries with
    | nil => have := Nat.two_pow_pos k; simp at hlen; omega
    | cons _ _ => rfl
  unfold TableBackingOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
  ipm enter
  ipm have pure hbp from hyp H
  ipm goal split left []
  · ipm goal pure; exact hbp
  · ipm frame

private theorem tableBackingOwn_close_alloc (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List BucketEntry) {k : Nat} (hlen : entries.length = 2 ^ k)
    (hbp : h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
      h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
      h.items = BitVec.ofNat 64 h.items.toNat ∧
      h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
      (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
      h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
      (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
      (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ 2 ^ 64) :
    (block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
     TableBucketsOwn h.ctrl entries ∗
     ptsTo h.ctrl .full (ctrlBytesOf k entries)) ⊢
      TableBackingOwn block h entries := by
  have hne : entries.isEmpty = false := by
    cases entries with
    | nil => have := Nat.two_pow_pos k; simp at hlen; omega
    | cons _ _ => rfl
  unfold TableBackingOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
  ipm enter
  ipm goal split left []
  · ipm goal pure; exact hbp
  · ipm frame

private theorem tableBucketsPrefixOwn_focus_kv (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} {k' v' : BitVec 64} (hget : entries[idx]? = some (.full k' v')) :
    ∀ n, idx < n →
      TableBucketsPrefixOwn ctrl entries n ⊢
        ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
        ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') ∗
        (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') -∗
         ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') -∗
         TableBucketsPrefixOwn ctrl entries n)
  | 0, h => by omega
  | n + 1, h => by
    unfold TableBucketsPrefixOwn
    by_cases heq : n = idx
    · subst heq
      simp only [hget, Option.getD_some, BucketSlotOwn]
      have hsplit : ptsTo (bucketSlotAddr ctrl n) .full (leBytes64 k' ++ leBytes64 v') =
          (ptsTo (bucketSlotAddr ctrl n) .full (leBytes64 k') ∗
           ptsTo (bucketSlotAddr ctrl n + 8#64) .full (leBytes64 v')) := by
        rw [ptsTo_append (by simp [leBytes64])]
        rfl
      rw [hsplit]
      ipm enter
      ipm frame
      ipm intro hK, hV
      ipm frame
    · ipm enter
      ipm have [hK, hV, hBack] by tableBucketsPrefixOwn_focus_kv ctrl entries hget n (by omega)
      ipm frame
      ipm intro hK, hV
      ipm have hPre from hyp hBack with [hyp hK, hyp hV]
      ipm frame

private theorem tableBucketsOwn_focus_kv (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} {k' v' : BitVec 64} (hget : entries[idx]? = some (.full k' v'))
    (hidx : idx < entries.length) :
    TableBucketsOwn ctrl entries ⊢
      ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
      ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') ∗
      (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') -∗
       ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') -∗
       TableBucketsOwn ctrl entries) :=
  tableBucketsPrefixOwn_focus_kv ctrl entries hget entries.length hidx

private theorem tableBucketsPrefixOwn_dispose_slot (ctrl : BitVec 64)
    (entries : List BucketEntry) {idx : Nat} (hidx : idx < entries.length)
    {e' : BucketEntry} (he' : e' = .empty ∨ e' = .deleted) :
    ∀ n : Nat,
      TableBucketsPrefixOwn ctrl entries n ⊢
        |==> TableBucketsPrefixOwn ctrl (entries.set idx e') n
  | 0 => bupd_intro emp
  | n + 1 => by
      unfold TableBucketsPrefixOwn
      have ih := tableBucketsPrefixOwn_dispose_slot ctrl entries hidx he' n
      by_cases h : n = idx
      · subst h
        rw [List.getElem?_set_self hidx]
        have hslot : BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty) ⊢
            |==> BucketSlotOwn (bucketSlotAddr ctrl n) e' := by
          rcases he' with rfl | rfl <;> exact bucketSlotOwn_to_uninit _ _
        exact Entails.trans (sepConj_mono ih hslot) (bupd_sepConj _ _)
      · rw [List.getElem?_set_ne (Ne.symm h)]
        exact Entails.trans (sepConj_mono ih (bupd_intro _)) (bupd_sepConj _ _)

private theorem tableBucketsOwn_dispose_slot (ctrl : BitVec 64)
    (entries : List BucketEntry) {idx : Nat} (hidx : idx < entries.length)
    {e' : BucketEntry} (he' : e' = .empty ∨ e' = .deleted) :
    TableBucketsOwn ctrl entries ⊢ |==> TableBucketsOwn ctrl (entries.set idx e') := by
  unfold TableBucketsOwn; rw [List.length_set]
  exact tableBucketsPrefixOwn_dispose_slot ctrl entries hidx he' entries.length

/-! ## 3. VDec V2 Commit Path (Block 10 & Block 6 → 7/9 → 10) -/

/-- Commit writeback block (`Blk 10`): writes primary & mirror control bytes, reads value `v`,
    decrements `items`, disposes the bucket slot to `ptsToUninit` via `|==>`, and returns `(1, v)`. -/
private theorem hb_remove_blk10 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (ctrl mapPtr key v itemsBv tag64 : BitVec 64)
    (k idx : Nat) (entries : List BucketEntry) (e' : BucketEntry)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hidx : idx < 2 ^ k)
    (he' : e' = .empty ∨ e' = .deleted)
    (htag8 : (tag64.truncate 32).truncate 8 = e'.ctrlByte)
    (hret :
      (ptsTo (mapPtr + 24#64) .full (leBytes64 (itemsBv - 1#64)) ∗
       TableBucketsOwn ctrl (entries.set idx e') ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries.set idx e')) ∗ Frame) ⊢
        post [.i64 1#64, .i64 v]) :
    (ptsTo (mapPtr + 24#64) .full (leBytes64 itemsBv) ∗
     ptsTo ctrl .full (ctrlBytesOf k entries) ∗
     ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) ∗
     ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v) ∗
     (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) -∗
      ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v) -∗
      TableBucketsOwn ctrl entries) ∗ Frame) ⊢
      wpBlock onExit cfg RemoveDecomp.hbRemoveIR allocaBase post 10
        [.i64 ctrl, .i64 (BitVec.ofNat 64 idx), .i64 tag64, .i64 mapPtr,
         .i64 (ctrl + BitVec.ofNat 64 (groupBeforeOffset (2 ^ k) idx)),
         .i64 (ctrl - (BitVec.ofNat 64 idx <<< 4))] tailPost := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
  have hmir_lt : mirrorWriteOffset (2 ^ k) idx < ((ctrlBytesOf k entries).set idx e'.ctrlByte).length := by
    rw [List.length_set, hclen]; exact mirrorWriteOffset_lt hk30
  have hval_addr : (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64 =
      bucketSlotAddr ctrl idx + 8#64 :=
    inner_val_addr_eq ctrl (by omega)
  have htag_eq : BitVec.truncate 8 tag64 = e'.ctrlByte := by
    rw [← htag8]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hctrl_after :
      ((ctrlBytesOf k entries).set idx e'.ctrlByte).set (mirrorWriteOffset (2 ^ k) idx) e'.ctrlByte =
        ctrlBytesOf k (entries.set idx e') := by
    dsimp only [ctrlBytesOf]
    rw [setCtrl_mirrorCtrlBytes e'.ctrlByte hk2 hk30 (by simp [hlen]) hidx, List.map_set]
  ipm enter as [hItems, hCtrl, hK, hV, hBktBack, hFrame]
  wp_steps
  ipm have [hB1, hCtrlBack1] consuming hCtrl by ptsTo_byte idx
  wp_step
  rw [htag_eq]
  ipm have hCtrl from hyp hCtrlBack1 with [val e'.ctrlByte, hyp hB1]
  wp_steps
  rw [show groupBeforeOffset (2 ^ k) idx + 8 = mirrorWriteOffset (2 ^ k) idx from rfl]
  ipm have [hB2, hCtrlBack2] consuming hCtrl by ptsTo_byte (mirrorWriteOffset (2 ^ k) idx)
  wp_step
  rw [htag_eq]
  ipm have hCtrl from hyp hCtrlBack2 with [val e'.ctrlByte, hyp hB2]
  rw [hctrl_after]
  wp_steps
  rw [hval_addr]
  wp_steps
  ipm have hBkt from hyp hBktBack with [hyp hK, hyp hV]
  ipm update hBkt' consuming hBkt by
    tableBucketsOwn_dispose_slot ctrl entries (by rw [hlen]; exact hidx) he'
  wp_ret_raw
  simp only [show (0x1#32 : BitVec 32).zeroExtend 64 = 1#64 from rfl]
  ipm goal apply by hret
  ipm frame

/-- Commit path (`Blk 6 → (Blk 9 | Blk 7) → Blk 10`) once key match at `idx` is confirmed. -/
private theorem hb_remove_blk6 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (ctrl mapPtr key v glBv itemsBv : BitVec 64)
    (k idx : Nat) (entries : List BucketEntry)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hidx : idx < 2 ^ k)
    (hcommit : ∀ (e' : BucketEntry) (gl' : BitVec 64),
      ((e' = .empty ∧ gl' = glBv + 1#64 ∧
          lowestSetBit8 (removeEmptyMaskAfter entries idx) +
            clz8 (removeEmptyMaskBefore entries idx) ≤ 7) ∨
        (e' = .deleted ∧ gl' = glBv)) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 gl') ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 (itemsBv - 1#64)) ∗
       TableBucketsOwn ctrl (entries.set idx e') ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries.set idx e')) ∗ Frame) ⊢
        post [.i64 1#64, .i64 v]) :
    (ptsTo (mapPtr + 16#64) .full (leBytes64 glBv) ∗
     ptsTo (mapPtr + 24#64) .full (leBytes64 itemsBv) ∗
     ptsTo ctrl .full (ctrlBytesOf k entries) ∗
     ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) ∗
     ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v) ∗
     (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) -∗
      ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v) -∗
      TableBucketsOwn ctrl entries) ∗ Frame) ⊢
      wpBlock onExit cfg RemoveDecomp.hbRemoveIR allocaBase post 6
        [.i64 ctrl, .i64 (BitVec.ofNat 64 idx), .i64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .i64 mapPtr, .i64 (ctrl - (BitVec.ofNat 64 idx <<< 4))] tailPost := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hb_cases : entries.length = 4 ∨ 8 ≤ entries.length := by rw [hlen]; exact pow2_shape hk2
  have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
  let gbOff := groupBeforeOffset (2 ^ k) idx
  have hgb_lt : gbOff < 2 ^ k := groupBeforeOffset_lt hk30
  have hgb_bv : (BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 gbOff := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have hlane_eq : ∀ p < 2 ^ k, ∀ l < 8,
      VDec.IR.byteLane64 (leWord64 (ctrlBytesOf k entries) p) l = groupLaneByte entries p l := by
    intro p hp l hl
    have h := byteLane64_leWord64_mirrorCtrlBytes hb_cases (by rw [hlen]; exact hp) hl
    rwa [hlen] at h
  have hmask : ∀ p < 2 ^ k,
      VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 (leWord64 (ctrlBytesOf k entries) p) i == 0xff#8) =
        Pure.packMask8 (fun i => groupLaneByte entries p i == TAG_EMPTY) := fun p hp => by
    rw [VDec.IR.packMask8_congr (q := fun i => groupLaneByte entries p i == TAG_EMPTY) fun i hi => by
      rw [hlane_eq p hp i hi]; rfl]
    exact irPackMask8_eq_pure _
  let tz := lowestSetBit8 (removeEmptyMaskAfter entries idx)
  let lz := clz8 (removeEmptyMaskBefore entries idx)
  have htz_le : tz ≤ 8 := lowestSetBit8_le_eight _
  have hlz_le : lz ≤ 8 := clz8_le_eight _
  have hwAfter : Arm64.word64OfBytesLE (((ctrlBytesOf k entries).drop idx).take 8) 0 =
      leWord64 (ctrlBytesOf k entries) idx :=
    word64OfBytesLE_take_drop (by rw [hclen]; omega)
  have hwBefore : Arm64.word64OfBytesLE (((ctrlBytesOf k entries).drop gbOff).take 8) 0 =
      leWord64 (ctrlBytesOf k entries) gbOff :=
    word64OfBytesLE_take_drop (by rw [hclen]; omega)
  have htz_eq :
      BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits
        (BitVec.truncate 64 (evalCmeq8b ((leWord64 (ctrlBytesOf k entries) idx).zeroExtend 128)
          0xffffffffffffffffffffffffffffffff#128)))) >>> 3 = BitVec.ofNat 64 tz := by
    rw [evalCmeq8b_allFF_eq, hmask idx hidx, Pure.truncate64_zeroExtend128,
        irExpandByteMask_eq_pure, reverseBits64_eq_rbit64, countLeadingZeros64_eq_clz64]
    exact clz64_rbit64_expandByteMask_shr3 _
  have hlz_eq :
      BitVec.ofNat 64 (Arm64.countLeadingZeros
        (BitVec.truncate 64 (evalCmeq8b ((leWord64 (ctrlBytesOf k entries) gbOff).zeroExtend 128)
          0xffffffffffffffffffffffffffffffff#128))) >>> 3 = BitVec.ofNat 64 lz := by
    rw [evalCmeq8b_allFF_eq, hmask gbOff hgb_lt, Pure.truncate64_zeroExtend128,
        irExpandByteMask_eq_pure, countLeadingZeros64_eq_clz64, clz64_expandByteMask_shr3]
    dsimp only [lz, removeEmptyMaskBefore, gbOff]; rw [hlen]
  have htzlz_bv : BitVec.ofNat 64 tz + BitVec.ofNat 64 lz = BitVec.ofNat 64 (tz + lz) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  ipm enter as [hGl, hItems, hCtrl, hK, hV, hBktBack, hFrame]
  wp_steps
  ipm have [hAfter, hCtrlBack1] consuming hCtrl by ptsTo_slice_ro idx 8 (by rw [hclen]; omega)
  wp_step
  ipm have hCtrl from hyp hCtrlBack1 with [hyp hAfter]
  wp_steps
  rw [hgb_bv]
  ipm have [hBefore, hCtrlBack2] consuming hCtrl by ptsTo_slice_ro gbOff 8 (by rw [hclen]; omega)
  wp_step
  ipm have hCtrl from hyp hCtrlBack2 with [hyp hBefore]
  wp_steps
  rw [hwAfter, hwBefore, htz_eq, hlz_eq, htzlz_bv]
  wp_branch
  · intro hbr
    simp only [evalCond, Val.asFlags, AtomSep.conditionHolds_LS_subPState] at hbr
    have hle7 : tz + lz ≤ 7 := by
      have hle := BitVec.le_def.mp (of_decide_eq_true hbr)
      have c7 : (7#64 : BitVec 64).toNat = 7 := rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c7] at hle
      exact hle
    -- Blk 9: growthLeft += 1, tag = 0xff (TAG_EMPTY), fallthrough to Blk 10
    wp_steps
    have hgl_addr : mapPtr + 0x10#64 = mapPtr + 16#64 := rfl
    rw [hgl_addr]
    wp_steps
    wp_jump
    ipm goal apply by hb_remove_blk10
      (Frame := ptsTo (mapPtr + 16#64) .full (leBytes64 (glBv + 1#64)) ∗ Frame)
      ctrl mapPtr key v itemsBv ((0xff#32 : BitVec 32).zeroExtend 64)
      k idx entries .empty hk2 hk30 hlen hidx (Or.inl rfl) rfl
      (by
        ipm enter as [hItems', hBkt', hCtrl', [hGl', hFrame]]
        ipm goal apply by hcommit .empty (glBv + 1#64) (Or.inl ⟨rfl, rfl, hle7⟩)
        ipm frame)
    ipm frame
  · intro hbr
    simp only [evalCond, Val.asFlags, AtomSep.conditionHolds_LS_subPState] at hbr
    -- Blk 7: tag = 0x80 (TAG_DELETED), jump to Blk 10
    wp_steps
    wp_jump
    ipm goal apply by hb_remove_blk10
      (Frame := ptsTo (mapPtr + 16#64) .full (leBytes64 glBv) ∗ Frame)
      ctrl mapPtr key v itemsBv ((0x80#32 : BitVec 32).zeroExtend 64)
      k idx entries .deleted hk2 hk30 hlen hidx (Or.inr rfl) rfl
      (by
        ipm enter as [hItems', hBkt', hCtrl', [hGl', hFrame]]
        ipm goal apply by hcommit .deleted glBv (Or.inr ⟨rfl, rfl⟩)
        ipm frame)
    ipm frame

/-! ## 4. VDec V2 Inner & Outer NEON Probe Loops (Structural Recursion) -/

private theorem hb_remove_inner_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (ctrl mapPtr key step8 : BitVec 64) (w128 h2v : BitVec 128)
    (k pos : Nat) (entries : List BucketEntry)
    (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k)
    (hmatch : ∀ (idx : Nat) (v' : BitVec 64),
      idx < 2 ^ k → entries[idx]? = some (.full key v') →
      (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) ∗
       ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') ∗
       (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) -∗
        ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') -∗
        TableBucketsOwn ctrl entries) ∗ Frame) ⊢
        wpBlock onExit cfg RemoveDecomp.hbRemoveIR allocaBase post 6
          [.i64 ctrl, .i64 (BitVec.ofNat 64 idx), .i64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .i64 mapPtr, .i64 (ctrl - (BitVec.ofNat 64 idx <<< 4))] tailPost)
    (hblock4 : noKeyInGroup entries k pos key →
      (TableBucketsOwn ctrl entries ∗ Frame) ⊢
        wpBlock onExit cfg RemoveDecomp.hbRemoveIR allocaBase post 4
          [.v128 w128, .v128 0xffffffffffffffffffffffffffffffff#128, .i64 key,
           .i64 step8, .i64 (BitVec.ofNat 64 pos), .i64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .i64 ctrl, .v128 h2v, .i64 mapPtr] tailPost) :
    ∀ (cnt : Nat) (m8 : BitVec 8),
      m8.toNat ≤ cnt → m8 ≠ 0#8 →
      (∀ l < 8, m8.getLsbD l = true → groupLaneByte entries pos l = h2Tag key) →
      (∀ l < 8, groupLaneByte entries pos l = h2Tag key → m8.getLsbD l = false →
        ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)) →
      (TableBucketsOwn ctrl entries ∗ Frame) ⊢
        wpBlock onExit cfg RemoveDecomp.hbRemoveIR allocaBase post 2
          [.i64 (VDec.IR.expandByteMask m8 &&& 0x8080808080808080#64),
           .i64 (BitVec.ofNat 64 pos), .i64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .i64 ctrl, .i64 key, .i64 mapPtr, .v128 w128,
           .v128 0xffffffffffffffffffffffffffffffff#128, .i64 step8, .v128 h2v] tailPost
  | 0, m8, hcnt, hm8_ne, _, _ =>
      absurd (BitVec.eq_of_toNat_eq (by have : (0#8 : BitVec 8).toNat = 0 := rfl; omega)) hm8_ne
  | cnt + 1, m8, hcnt, hm8_ne, hsub, hchecked => by
    let mask64 := VDec.IR.expandByteMask m8 &&& 0x8080808080808080#64
    have hspec := rbit_clz_lsr3_msbMask_spec m8 hm8_ne
    let lane := (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask64)) >>> 3).toNat
    have hlane_lt : lane < 8 := hspec.1
    have hlane_set : m8.getLsbD lane = true := hspec.2.1
    have hclear_eq := hspec.2.2.2
    obtain ⟨k', v', hget, _⟩ := full_of_groupLaneByte_eq_h2Tag hlen (hsub lane hlane_lt hlane_set)
    have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    let idx := (pos + lane) % (2 ^ k)
    have hidx_lt : idx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hlane_bv :
        BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask64)) >>> 3 =
          BitVec.ofNat 64 lane :=
      BitVec.eq_of_toNat_eq (by
        simp only [BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64)).symm)
    have hidx_bv :
        (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane) &&& BitVec.ofNat 64 (2 ^ k - 1) =
          BitVec.ofNat 64 idx := by
      rw [and_two_pow_sub_one_eq _ hk30,
          show (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane).toNat = pos + lane by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    have hkey_addr :
        (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx :=
      inner_slot_addr_eq ctrl (by omega : idx < 2 ^ 30)
    ipm enter
    wp_steps
    rw [hlane_bv, hidx_bv, hkey_addr]
    ipm have [hK, hV, hBktBack] by tableBucketsOwn_focus_kv ctrl entries hget (by omega)
    wp_steps
    wp_branch
    · intro hbr
      simp only [evalCond, Val.asFlags, AtomSep.conditionHolds_EQ_subPState] at hbr
      have heq : key = k' := beq_iff_eq.mp hbr
      subst heq
      ipm goal apply by hmatch idx v' hidx_lt hget
      ipm frame
    · intro hbr
      simp only [evalCond, Val.asFlags, AtomSep.conditionHolds_EQ_subPState] at hbr
      have hne : key ≠ k' := beq_eq_false_iff_ne.mp hbr
      ipm have hBkt from hyp hBktBack with [hyp hK, hyp hV]
      wp_steps
      let m8' := m8 &&& ~~~(1#8 <<< lane)
      have hchecked' : ∀ l < 8, groupLaneByte entries pos l = h2Tag key → m8'.getLsbD l = false →
          ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val) := fun l hl hgl' hclr val hfull => by
        rw [clear_bit8_getLsbD m8 hlane_lt hl] at hclr
        by_cases hll : l = lane
        · subst hll; rw [hget] at hfull; cases hfull; exact hne rfl
        · rw [bne_iff_ne.mpr hll, Bool.and_true] at hclr; exact hchecked l hl hgl' hclr val hfull
      wp_branch
      · intro hbr2
        simp only [evalCond, Val.asFlags, AtomSep.conditionHolds_NE_logicalPState] at hbr2
        have hne0 : (mask64 - 1#64) &&& mask64 ≠ 0#64 := bne_iff_ne.mp hbr2
        rw [hclear_eq]
        have hm8'_ne : m8' ≠ 0#8 := fun h0 =>
          hne0 (by rw [hclear_eq, show m8 &&& ~~~(1#8 <<< lane) = 0#8 from h0]; decide)
        have hlt' : m8'.toNat < m8.toNat := clear_bit8_lt hlane_lt hlane_set
        ipm goal apply by hb_remove_inner_loop ctrl mapPtr key step8 w128 h2v k pos entries hk30 hlen hpos
          hmatch hblock4 cnt m8' (by omega) hm8'_ne
          (fun l hl hset => by
            rw [clear_bit8_getLsbD m8 hlane_lt hl, Bool.and_eq_true] at hset
            exact hsub l hl hset.1)
          hchecked'
        ipm frame
      · intro hbr2
        simp only [evalCond, Val.asFlags, AtomSep.conditionHolds_NE_logicalPState] at hbr2
        have heq0 : (mask64 - 1#64) &&& mask64 = 0#64 := bne_eq_false_iff_eq.mp hbr2
        have hm8'_zero : m8' = 0#8 :=
          (expandByteMask_and_msb_eq_zero_iff m8').mp (by rw [← hclear_eq]; exact heq0)
        ipm goal apply by hblock4 fun l hl hgl' => hchecked' l hl hgl' (by rw [hm8'_zero]; simp)
        ipm frame

private theorem hb_remove_outer_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (ctrl mapPtr key glBv itemsBv : BitVec 64) (k : Nat)
    (entries : List BucketEntry) (m : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries glBv.toNat itemsBv.toNat) (href : RefinesAssocMap entries m)
    (hret0 : cliMapLookup key m = none →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 glBv) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 itemsBv) ∗
       TableBucketsOwn ctrl entries ∗
       ptsTo ctrl .full (ctrlBytesOf k entries) ∗ Frame) ⊢
        post [.i64 0#64, .i64 key])
    (hcommit : ∀ (idx : Nat) (v' : BitVec 64) (e' : BucketEntry) (gl' : BitVec 64),
      idx < 2 ^ k → entries[idx]? = some (.full key v') →
      ((e' = .empty ∧ gl' = glBv + 1#64 ∧
          lowestSetBit8 (removeEmptyMaskAfter entries idx) +
            clz8 (removeEmptyMaskBefore entries idx) ≤ 7) ∨
        (e' = .deleted ∧ gl' = glBv)) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 gl') ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 (itemsBv - 1#64)) ∗
       TableBucketsOwn ctrl (entries.set idx e') ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries.set idx e')) ∗ Frame) ⊢
        post [.i64 1#64, .i64 v']) :
    ∀ (rem step : Nat) (posRaw : BitVec 64),
      step + rem = 2 ^ k →
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s < step, noKeyInGroup entries k (probeGroupPos (fxHash key) (2 ^ k) s) key) →
      posRaw &&& BitVec.ofNat 64 (2 ^ k - 1) =
        BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 glBv) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 itemsBv) ∗
       TableBucketsOwn ctrl entries ∗
       ptsTo ctrl .full (ctrlBytesOf k entries) ∗ Frame) ⊢
        wpBlock onExit cfg RemoveDecomp.hbRemoveIR allocaBase post 1
          [.i64 posRaw, .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl,
           .v128 (evalDup8b ((fxState key >>> 57).truncate 32)),
           .v128 0xffffffffffffffffffffffffffffffff#128,
           .i64 key, .i64 (BitVec.ofNat 64 (step * 8)), .i64 mapPtr] tailPost
  | 0, step, _, hrem, hno_empty, _, _ => by
    exfalso
    have hne : entries ≠ [] := fun hnil => by
      have := Nat.two_pow_pos k; rw [hnil] at hlen; simp at hlen; omega
    obtain ⟨s, _, hs_lt, ⟨l, hl, hempty⟩, _⟩ := SwissTableInv_first_empty_group hinv hne (fxHash key)
    rw [hlen] at hs_lt hempty
    exact hno_empty s l (by omega) hl hempty
  | rem + 1, step, posRaw, hrem, hno_empty, hno_match, hpos_mask => by
    let pos := probeGroupPos (fxHash key) (2 ^ k) step
    let w := leWord64 (ctrlBytesOf k entries) pos
    have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hb_cases : entries.length = 4 ∨ 8 ≤ entries.length := by rw [hlen]; exact pow2_shape hk2
    have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
    have hlane_eq : ∀ l < 8, VDec.IR.byteLane64 w l = groupLaneByte entries pos l := fun l hl => by
      have h := byteLane64_leWord64_mirrorCtrlBytes hb_cases (by rw [hlen]; exact hpos_lt) hl
      rwa [hlen] at h
    let matchMask8 := VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 w i == h2Tag key)
    let emptyMask8 := VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 w i == 0xff#8)
    let InnerFrame : SepProp :=
      ptsTo (mapPtr + 16#64) .full (leBytes64 glBv) ∗
      ptsTo (mapPtr + 24#64) .full (leBytes64 itemsBv) ∗
      ptsTo ctrl .full (ctrlBytesOf k entries) ∗ Frame
    have hblock4 : noKeyInGroup entries k pos key →
        (TableBucketsOwn ctrl entries ∗ InnerFrame) ⊢
          wpBlock onExit cfg RemoveDecomp.hbRemoveIR allocaBase post 4
            [.v128 (w.zeroExtend 128), .v128 0xffffffffffffffffffffffffffffffff#128, .i64 key,
             .i64 (BitVec.ofNat 64 (step * 8)), .i64 (BitVec.ofNat 64 pos),
             .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl,
             .v128 (evalDup8b ((fxState key >>> 57).truncate 32)), .i64 mapPtr] tailPost :=
      fun hno_match_cur => by
        ipm enter as [hBkt, hIF]
        wp_steps
        rw [evalCmeq8b_allFF_eq w]
        wp_branch
        · intro hbr
          simp only [evalCond, Val.as64] at hbr
          rw [evalUmaxv8b_expandByteMask_zext64_bit0 emptyMask8] at hbr
          have hempty_ne : emptyMask8 ≠ 0#8 := bne_iff_ne.mp hbr
          wp_steps
          wp_ret_raw
          have ⟨emptyLane, hempty_lt, hempty_eq⟩ : ∃ l < 8, groupLaneByte entries pos l = TAG_EMPTY :=
            Classical.byContradiction fun hnone_l => hempty_ne <|
              (VDec.IR.packMask8_eq_zero_iff _).mpr fun l hl => by
                rw [hlane_eq l hl]
                exact beq_eq_false_iff_ne.mpr fun heq => hnone_l ⟨l, hl, heq⟩
          have hnone := cliMapLookup_none_of_probe_empty key hlen hinv href hempty_lt hempty_eq hno_empty
            (fun s l hs hl hgl val =>
              if hlt : s < step then hno_match s hlt l hl hgl val
              else by
                have hse : s = step := by omega
                subst hse
                exact hno_match_cur l hl hgl val)
          dsimp only [InnerFrame] at *
          ipm have [hGl, hItems, hCtrl, hFrame] from hyp hIF
          ipm goal apply by hret0 hnone
          ipm frame
        · intro hbr
          simp only [evalCond, Val.as64] at hbr
          rw [evalUmaxv8b_expandByteMask_zext64_bit0 emptyMask8] at hbr
          have hempty_zero : emptyMask8 = 0#8 := bne_eq_false_iff_eq.mp hbr
          wp_steps
          wp_jump
          have hno_empty_cur : ∀ l < 8, groupLaneByte entries pos l ≠ TAG_EMPTY := fun l hl heq => by
            have hf0 := (VDec.IR.packMask8_eq_zero_iff _).mp hempty_zero l hl
            rw [hlane_eq l hl, heq] at hf0
            exact absurd hf0 (by decide)
          have hstep8 : BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) :=
            BitVec.eq_of_toNat_eq (by
              have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
              have := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8]
              omega)
          rw [hstep8]
          dsimp only [InnerFrame] at *
          ipm have [hGl, hItems, hCtrl, hFrame] from hyp hIF
          ipm goal apply by hb_remove_outer_loop ctrl mapPtr key glBv itemsBv k entries m hk2 hk30 hlen
            hinv href hret0 hcommit rem (step + 1)
            (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8)) (by omega)
            (fun s l hs hl =>
              if hlt : s < step then hno_empty s l hlt hl
              else by
                have hse : s = step := by omega
                subst hse
                exact hno_empty_cur l hl)
            (fun s hs =>
              if hlt : s < step then hno_match s hlt
              else by
                have hse : s = step := by omega
                subst hse
                exact hno_match_cur)
            (probeGroupPos_step_succ (fxHash key) hk30 (by omega))
          ipm frame
    have hw_eq : Arm64.word64OfBytesLE (((ctrlBytesOf k entries).drop pos).take 8) 0 = w :=
      word64OfBytesLE_take_drop (by rw [hclen]; omega)
    ipm enter as [hGl, hItems, hBkt, hCtrl, hFrame]
    wp_steps
    rw [hpos_mask]
    ipm have [hSlice, hCtrlBack] consuming hCtrl by ptsTo_slice_ro pos 8 (by rw [hclen]; omega)
    wp_step
    ipm have hCtrl from hyp hCtrlBack with [hyp hSlice]
    wp_steps
    rw [hw_eq, evalCmeq8b_dup8b_eq w ((fxState key >>> 57).truncate 32), dup8b_h2Tag_trunc32 key,
        show ((VDec.IR.expandByteMask matchMask8).zeroExtend 128).truncate 64 =
          VDec.IR.expandByteMask matchMask8 from
          BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi]]
    wp_branch
    · intro hbr
      simp only [evalCond, Val.asFlags, AtomSep.conditionHolds_EQ_logicalPState] at hbr
      have hzero : VDec.IR.expandByteMask matchMask8 &&& 0x8080808080808080#64 = 0#64 :=
        beq_iff_eq.mp hbr
      have hmask_zero := (expandByteMask_and_msb_eq_zero_iff matchMask8).mp hzero
      ipm goal apply by hblock4 fun l hl hgl => by
        exfalso
        have hf0 := (VDec.IR.packMask8_eq_zero_iff _).mp hmask_zero l hl
        rw [hlane_eq l hl, hgl] at hf0
        simp at hf0
      dsimp only [InnerFrame]
      ipm frame
    · intro hbr
      simp only [evalCond, Val.asFlags, AtomSep.conditionHolds_EQ_logicalPState] at hbr
      have hnz : VDec.IR.expandByteMask matchMask8 &&& 0x8080808080808080#64 ≠ 0#64 :=
        beq_eq_false_iff_ne.mp hbr
      have hmask_ne : matchMask8 ≠ 0#8 := fun h0 => hnz (by rw [h0]; decide)
      ipm goal apply by hb_remove_inner_loop
        (Frame := InnerFrame)
        ctrl mapPtr key (BitVec.ofNat 64 (step * 8)) (w.zeroExtend 128)
        (evalDup8b ((fxState key >>> 57).truncate 32))
        k pos entries hk30 hlen hpos_lt
        (fun idx v' hidx hget => by
          ipm enter as [hK, hV, hBktBack, hIF]
          dsimp only [InnerFrame] at *
          ipm have [hGl, hItems, hCtrl, hFrame] from hyp hIF
          ipm goal apply by hb_remove_blk6 ctrl mapPtr key v' glBv itemsBv k idx entries hk2 hk30 hlen hidx
            (fun e' gl' hc => hcommit idx v' e' gl' hidx hget hc)
          ipm frame)
        hblock4
        255 matchMask8 (by have := matchMask8.isLt; omega) hmask_ne
        (fun l hl hset => by
          rw [VDec.IR.packMask8_getLsbD _ hl, hlane_eq l hl, beq_iff_eq] at hset
          exact hset)
        (fun l hl hgl hclr => by
          exfalso
          rw [VDec.IR.packMask8_getLsbD _ hl, hlane_eq l hl, hgl] at hclr
          simp at hclr)
      dsimp only [InnerFrame]
      ipm frame

/-! ## 5. Entry Proof & `AtomSep.AbiCallOk` Export -/

/-- Atom-level contract for `hbRemoveAtom` (`hashbrown_remove`). -/
theorem hb_remove_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr key : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbRemoveAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbRemoveAtom.id) ctx
      (hbRemoveSpec block mapPtr key entries m) := by
  refine VDec.V2.liftFn_abiCallOk_decompiled_noRelocs
    hbRemoveAtom RemoveDecomp.hbRemoveMachCFG RemoveDecomp.hbRemoveHints RemoveDecomp.hbRemoveIR
    (hbRemoveCallSpec block mapPtr key entries m)
    hcode RemoveDecomp.hbRemove_decompiled ?_ RemoveDecomp.hbRemove_relocs_eq
    (hchkSpec := by dsimp only [hbRemoveCallSpec, CallSpec.fn2_pair]; decide)
  v2_start
  ipm have pure hx from hyp H1
  rcases hx with ⟨ha0, ha1⟩
  subst a0 a1
  ipm have exists h, [pure hp, hc, hb, hg, hi, hBack] by u64MapOwn_open block mapPtr entries m
  have hinv : SwissTableInv entries h.growthLeft.toNat h.items.toNat := hp.2.2.2.1
  have href : RefinesAssocMap entries m := hp.2.2.2.2
  wp_steps
  wp_jump
  have hseed : (((0xa95#64 &&& 0xffffffff0000ffff#64 ||| 0x27220000#64) &&&
      0xffff0000ffffffff#64 ||| 0xc1b700000000#64) &&& 0xffffffffffff#64 |||
      0x517c000000000000#64) = FX_SEED := by decide
  rw [hseed]
  have hfx_state : key * FX_SEED = fxState key := rfl
  rw [hfx_state]
  by_cases hempty : entries = []
  · subst hempty
    have hm_nil : m = [] := cliMap_nil_of_entries_nil href
    subst hm_nil
    ipm ctx unfold [TableBackingOwn]
    simp only [List.isEmpty_nil, ↓reduceIte]
    ipm have [pure hbp, hCtrl] from hyp hBack
    rcases hbp with ⟨_, hbmask0, hgl0, hit0, hctrl_ne, hctrl_al, hctrl_bnd⟩
    rw [hbmask0]
    wp_steps
    rw [BitVec.and_zero, BitVec.add_zero]
    wp_steps
    have hword_ff : Arm64.word64OfBytesLE (List.replicate 8 TAG_EMPTY) 0 = 0xffffffffffffffff#64 := by
      decide
    rw [hword_ff, evalCmeq8b_dup8b_eq 0xffffffffffffffff#64 ((fxState key >>> 57).truncate 32),
        dup8b_h2Tag_trunc32 key]
    have hmask0 : VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 0xffffffffffffffff#64 i == h2Tag key) = 0#8 := by
      rw [VDec.IR.packMask8_eq_zero_iff]
      intro i hi
      have hbyte : VDec.IR.byteLane64 0xffffffffffffffff#64 i = TAG_EMPTY := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
      rw [hbyte]
      exact beq_eq_false_iff_ne.mpr (h2Tag_ne_tagEmpty key).symm
    rw [hmask0]
    wp_branch
    · intro _
      wp_steps
      rw [evalCmeq8b_allFF_eq 0xffffffffffffffff#64]
      have hall_ff : VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 0xffffffffffffffff#64 i == 0xff#8) = 0xff#8 := by
        decide
      rw [hall_ff]
      wp_branch
      · intro _
        wp_steps
        wp_ret_raw
        ipm goal split right []
        · ipm goal exists []
          ipm goal split left []
          · ipm goal pure; exact ⟨rfl, by simp, trivial⟩
          · rw [← hbmask0]
            ipm goal apply by u64MapOwn_close block mapPtr [] [] h hp
            ipm frame
            unfold TableBackingOwn
            simp only [List.isEmpty_nil, ↓reduceIte]
            ipm goal split left []
            · ipm goal pure; exact ⟨trivial, hbmask0, hgl0, hit0, hctrl_ne, hctrl_al, hctrl_bnd⟩
            · ipm frame
        · ipm frame
      · intro hbr
        simp only [evalCond, Val.as64, evalUmaxv8b_expandByteMask_zext64_bit0] at hbr
        exact absurd hbr (by decide)
    · intro hbr
      simp only [evalCond, Val.asFlags, AtomSep.conditionHolds_EQ_logicalPState] at hbr
      exact absurd hbr (by decide)
  · obtain ⟨k, hk2, hk30, hlen, hitems_cnt, hcap_eq, _, _⟩ :
        ∃ k, 2 ≤ k ∧ k ≤ 30 ∧ entries.length = 2 ^ k ∧
          h.items.toNat = entries.countP BucketEntry.isFull ∧
          h.items.toNat + entries.countP BucketEntry.isDeleted + h.growthLeft.toNat =
            fullCapacity (2 ^ k) ∧
          (entries.filterMap BucketEntry.key?).Nodup ∧ True := by
      rcases hinv with ⟨hnil, _, _⟩ | ⟨k, hk2, hk30, hlen, hitems, hcap, hnd, _⟩
      · exact absurd hnil hempty
      · exact ⟨k, hk2, hk30, hlen, hitems, hcap, hnd, trivial⟩
    ipm have [pure hbp, hBlk, hBkt, hCtrl] consuming hBack by
      tableBackingOwn_open_alloc block h entries hlen
    rcases hbp with
      ⟨hbmask, hgl_bv, hit_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
    simp only [hbmask]
    let Post : List Val → SepProp := fun retVals =>
      (hbRemoveCallSpec block mapPtr key entries m).post
        [AbiVal.gpr mapPtr, AbiVal.gpr key] (List.map abiValOfVal retVals) ∗ emp
    let OuterFrame : SepProp :=
      ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
      ptsTo (mapPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (2 ^ k - 1))) ∗
      block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k))
    have hret0 : cliMapLookup key m = none →
        (ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
         ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
         TableBucketsOwn h.ctrl entries ∗
         ptsTo h.ctrl .full (ctrlBytesOf k entries) ∗ OuterFrame) ⊢
          Post [.i64 0#64, .i64 key] := fun hnone => by
      have herase : cliMapErase key m = m := by
        rw [← assocErase_eq_cliMapErase]
        rw [← assocLookup_eq_cliMapLookup] at hnone
        exact assocErase_of_lookup_none hnone
      dsimp only [Post, hbRemoveCallSpec, CallSpec.fn2_pair, CallSpec.a64, CallSpec.listGetD,
        AbiVal.as64, List.map, abiValOfVal]
      rw [hnone, herase]
      ipm enter as [hGl, hItems, hBkt, hCtrl, hOF]
      dsimp only [OuterFrame] at *
      ipm have [hc, hb, hBlk] from hyp hOF
      rw [← hbmask]
      ipm goal split right []
      · ipm goal exists entries
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, by simp, rfl⟩
        · ipm goal apply by u64MapOwn_close block mapPtr entries m h hp
          ipm frame
          ipm goal apply by tableBackingOwn_close_alloc block h entries hlen
            ⟨hbmask, hgl_bv, hit_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
          ipm frame
      · ipm frame
    have hcommit : ∀ (idx : Nat) (v' : BitVec 64) (e' : BucketEntry) (gl' : BitVec 64),
        idx < 2 ^ k → entries[idx]? = some (.full key v') →
        ((e' = .empty ∧ gl' = h.growthLeft + 1#64 ∧
            lowestSetBit8 (removeEmptyMaskAfter entries idx) +
              clz8 (removeEmptyMaskBefore entries idx) ≤ 7) ∨
          (e' = .deleted ∧ gl' = h.growthLeft)) →
        (ptsTo (mapPtr + 16#64) .full (leBytes64 gl') ∗
         ptsTo (mapPtr + 24#64) .full (leBytes64 (h.items - 1#64)) ∗
         TableBucketsOwn h.ctrl (entries.set idx e') ∗
         ptsTo h.ctrl .full (ctrlBytesOf k (entries.set idx e')) ∗ OuterFrame) ⊢
          Post [.i64 1#64, .i64 v'] := fun idx v' e' gl' hidx hget hcase => by
      have hlook : cliMapLookup key m = some v' := by
        rw [← assocLookup_eq_cliMapLookup]
        exact (href.2.2 key v').mpr ⟨idx, hget⟩
      have hit_pos : 0 < h.items.toNat := by
        have : 0 < entries.countP BucketEntry.isFull :=
          List.countP_pos_iff.mpr ⟨.full key v', List.mem_of_getElem? hget, rfl⟩
        omega
      have hitems_sub : (h.items - 1#64).toNat = h.items.toNat - 1 := by
        have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, c1]; omega), c1]
      have hgl_lt : h.growthLeft.toNat + 1 < 2 ^ 64 := by
        have := fullCapacity_lt_pow2 hk2
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hk30
        omega
      let entries' := entries.set idx e'
      let h' : RawMapHdr := { h with growthLeft := gl', items := h.items - 1#64 }
      have hlen' : entries'.length = 2 ^ k := by rw [List.length_set, hlen]
      have ⟨hdel', hinv', href'⟩ :
          entries'.countP BucketEntry.isDeleted ≤
            entries.countP BucketEntry.isDeleted + 1 ∧
          SwissTableInv entries' h'.growthLeft.toNat h'.items.toNat ∧
          RefinesAssocMap entries' (cliMapErase key m) := by
        rcases hcase with ⟨rfl, rfl, hle7⟩ | ⟨rfl, rfl⟩
        · have hgl_add : (h.growthLeft + 1#64).toNat = h.growthLeft.toNat + 1 := by
            have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
            rw [BitVec.toNat_add, c1, Nat.mod_eq_of_lt hgl_lt]
          have hpres := SwissTableInv_remove_empty hinv href hget hle7
          refine ⟨by rw [hpres.2.2.2]; omega, ?_, ?_⟩
          · dsimp only [entries', h']
            simpa [hgl_add, hitems_sub] using hpres.1
          · rw [← assocErase_eq_cliMapErase]
            exact hpres.2.1
        · have hpres := SwissTableInv_remove_deleted hinv href hget
          refine ⟨by rw [hpres.2.2.2]; omega, ?_, ?_⟩
          · dsimp only [entries', h']
            simpa [hitems_sub] using hpres.1
          · rw [← assocErase_eq_cliMapErase]
            exact hpres.2.1
      dsimp only [Post, hbRemoveCallSpec, CallSpec.fn2_pair, CallSpec.a64, CallSpec.listGetD,
        AbiVal.as64, List.map, abiValOfVal]
      rw [hlook]
      ipm enter as [hGl, hItems, hBkt', hCtrl', hOF]
      dsimp only [OuterFrame] at *
      ipm have [hc, hb, hBlk] from hyp hOF
      rw [← hbmask]
      ipm goal split right []
      · ipm goal exists entries'
        ipm goal split left []
        · ipm goal pure
          exact ⟨by rw [hlen', hlen], by simpa using hdel', ⟨rfl, rfl⟩⟩
        · ipm goal apply by u64MapOwn_close block mapPtr entries' (cliMapErase key m) h'
            ⟨hp.1, hp.2.1, hp.2.2.1, hinv', href'⟩
          ipm frame
          ipm goal apply by tableBackingOwn_close_alloc block h' entries' hlen'
            ⟨hbmask, by simp [BitVec.ofNat_toNat], by simp [BitVec.ofNat_toNat],
              halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
          ipm frame
      · ipm frame
    ipm goal apply by hb_remove_outer_loop (post := Post) (Frame := OuterFrame) h.ctrl mapPtr key
      h.growthLeft h.items k entries m hk2 hk30 hlen hinv href hret0 hcommit
      (2 ^ k) 0 (fxHash key) (by omega)
      (fun _ _ hs => by omega) (fun _ hs => by omega)
      (by rw [and_two_pow_sub_one_eq _ hk30]; unfold probeGroupPos; simp)
    dsimp only [OuterFrame]
    ipm frame

/-- Symbol-level contract for `hashbrown_remove` matching `HashbrownMapOps.remove_ok`. -/
@[fn_spec "hashbrown_remove"]
theorem hb_remove_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbRemoveAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_remove") ctx
      (hbRemoveSpec block mapPtr k entries m) := by
  rw [hpl.sym_hb_remove]
  exact hb_remove_atom_ok block mapPtr k entries m hcode

end CaseStudies.Hashbrown.Proofs.V2

end

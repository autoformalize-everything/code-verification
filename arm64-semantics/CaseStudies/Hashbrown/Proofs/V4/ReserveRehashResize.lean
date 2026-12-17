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
# ProofLib V4 `Shallow` `resize` Branch (`CaseStudies.Hashbrown.Proofs.V4.ReserveRehashResize`)

Verifies the backing-table doubling `resize` branch (Blocks `30..44`, `46..47`, `26`, `49`) of
`reserveRehashAtom` over `Generated.HbReserveRehashV4.hbReserveRehash_l2` using `ProofLib.V4.Shallow`:
- `WorldState SepProp` (`sepPropState`) with 3 origins:
  - Origin 0 = 32B `.mut` `RawMapHdr` (`mapPtr`),
  - Origin 1 = old `ctrl` array (`.mut` `2^k0 + 8`B when allocated, `.immut .discarded` 8B when empty),
  - Origin 2 = new `ctrl` array (`2^newK + 8`B `.mut`, promoted via `interp_mmap_origin` + `wellSized_mmap_origin` after `rust_alloc` + `memset`).
- Old buckets read directly from `oldSlab : FlatSlab` (`rr_load_user_slab`, `flatSlab_readBucket_{key,16}`).
- Old table freed via `world_free_absorb` (coalescing Origin 1 + `oldSlab` into one `17*2^k0+8` `FlatSlab`)
  → `flatSlab_to_ptsToUninit` → `rust_dealloc` (`rrDeallocTableBupdV4Spec`), framing Origin 0 & Origin 2 by `v4_frame`.
- Loops lifted via `RegionLiftTerm` + `regionLiftTerm_loop`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.HbReserveRehashV4

/-! ## 1. Block Argument Builders & 3-Origin World Invariant -/

abbrev rzBlk30Args (mapPtr x3Bv itemsBv oldMaskBv oldBucketsBv newBucketsBv : BitVec 64) : List Val :=
  [.int .w64 mapPtr, .int .w64 x3Bv, .int .w64 itemsBv,
   .int .w64 oldMaskBv, .int .w64 oldBucketsBv, .int .w64 newBucketsBv]

private abbrev rzBlk35Args (mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv newMaskBv : BitVec 64)
    (base remItems : Nat) (mask64 : BitVec 64) : List Val :=
  [.int .w64 mapPtr, .int .w64 itemsBv, .int .w64 oldCtrl,
   .int .w64 oldMaskBv, .int .w64 oldBucketsBv, .int .w64 newCtrl,
   .int .w64 newFcBv, .int .w64 (BitVec.ofNat 64 base), .int .w64 newMaskBv,
   .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 remItems),
   .int .w64 (oldCtrl + BitVec.ofNat 64 base), .int .w64 mask64]

private abbrev rzBlk36Args (mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv newMaskBv : BitVec 64)
    (base remItems : Nat) : List Val :=
  [.int .w64 mapPtr, .int .w64 itemsBv, .int .w64 oldCtrl,
   .int .w64 oldMaskBv, .int .w64 oldBucketsBv, .int .w64 newCtrl,
   .int .w64 newFcBv, .int .w64 (BitVec.ofNat 64 base), .int .w64 newMaskBv,
   .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 remItems),
   .int .w64 (oldCtrl + BitVec.ofNat 64 base)]

private abbrev rzBlk38Args (expandMask mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv newMaskBv : BitVec 64)
    (base remItems tgtPos : Nat) (mask64 srcSlotBase key : BitVec 64) : List Val :=
  [.int .w64 expandMask, .int .w64 mapPtr, .int .w64 itemsBv, .int .w64 oldCtrl,
   .int .w64 oldMaskBv, .int .w64 oldBucketsBv, .int .w64 newCtrl,
   .int .w64 newFcBv, .int .w64 (BitVec.ofNat 64 base), .int .w64 newMaskBv,
   .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 remItems),
   .int .w64 (oldCtrl + BitVec.ofNat 64 base), .int .w64 mask64,
   .int .w64 (BitVec.ofNat 64 tgtPos), .int .w64 srcSlotBase, .int .w64 (key * Pure.FX_SEED)]

private abbrev rzBlk42Args (mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv newMaskBv : BitVec 64)
    (base remItems pos stride : Nat) (mask64 srcSlotBase key : BitVec 64) : List Val :=
  [.int .w64 mapPtr, .int .w64 itemsBv, .int .w64 oldCtrl,
   .int .w64 oldMaskBv, .int .w64 oldBucketsBv, .int .w64 newCtrl,
   .int .w64 newFcBv, .int .w64 (BitVec.ofNat 64 base), .int .w64 newMaskBv,
   .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 remItems),
   .int .w64 (oldCtrl + BitVec.ofNat 64 base), .int .w64 mask64,
   .int .w64 (BitVec.ofNat 64 pos), .int .w64 srcSlotBase,
   .int .w64 (key * Pure.FX_SEED), .int .w64 (BitVec.ofNat 64 stride)]

private abbrev rzBlk46Args (mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv newMaskBv : BitVec 64) :
    List Val :=
  [.int .w64 mapPtr, .int .w64 itemsBv, .int .w64 oldCtrl,
   .int .w64 oldMaskBv, .int .w64 oldBucketsBv, .int .w64 newCtrl,
   .int .w64 newFcBv, .int .w64 newMaskBv]

/-- 3-origin Shallow world invariant for `resize` (`Origin 0 = hdr`, `Origin 1 = oldCtrl`, `Origin 2 = newCtrl`). -/
private abbrev RzWorldOk3 (mapPtr newCtrl : BitVec 64) (h : RawMapHdr) (oldO : Origin)
    (newK : Nat) (newBs : Bytes) (U : SepProp) (w : WorldState SepProp) : Prop :=
  w.mem.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some oldO, some ⟨.mut, ⟨newCtrl, 2 ^ newK + 8⟩⟩] ∧
  w.mem.bytes 0 = rawMapHdrBytes h ∧
  w.mem.bytes 2 = newBs ∧
  w.mem.WellSized ∧
  w.user = U

/-! ## 2. Blocks 46, 47, 26, 49 (Write Header via Origin 0, Free Old Table via `world_free_absorb`, Return) -/

private theorem resize_finish_region {pool : Nat → Nat → Nat → Bool → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr newPtr : BitVec 64) (h : RawMapHdr)
    (entries newEntries : List Pure.BucketEntry) (mapM : CliMap)
    (newK netBudget liveUsed : Nat) (sc : Bool)
    (oldO : Origin) (oldSlabOpt : Option FlatSlab)
    (hnewK_2 : 2 ≤ newK) (hnewK_30 : newK ≤ 30)
    (hlen_new : newEntries.length = 2 ^ newK)
    (hdel0_new : newEntries.countP Pure.BucketEntry.isDeleted = 0)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hnew_ne : newPtr ≠ 0#64) (hnew_al : newPtr.toNat % 16 = 0)
    (hnew_uva : newPtr.toNat + Pure.tableAllocBytes (2 ^ newK) ≤ USER_VA_LIMIT)
    (hnew_u64 : newPtr.toNat + Pure.tableAllocBytes (2 ^ newK) ≤ 2 ^ 64)
    (hinv_old : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hinv_new : Pure.SwissTableInv newEntries (Pure.fullCapacity (2 ^ newK) - mapM.length) mapM.length)
    (href_new : Pure.RefinesAssocMap newEntries mapM)
    (hmlen_lt : mapM.length < Pure.fullCapacity (2 ^ newK))
    (hbud_old : liveTableCost entries ≤ liveUsed)
    (hbud_fit : liveUsed + liveTableCost newEntries ≤ netBudget)
    (hOldState :
      (entries = [] ∧ h.bucketMask = 0#64 ∧ oldO = ⟨.immut .discarded, ⟨h.ctrl, 8⟩⟩ ∧ oldSlabOpt = none) ∨
      (∃ (k0 : Nat) (oldSlab : FlatSlab),
        2 ≤ k0 ∧ k0 ≤ 29 ∧ entries.length = 2 ^ k0 ∧
        h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) ≠ 0#64 ∧
        h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤ 2 ^ 64 ∧
        oldO = ⟨.mut, ⟨h.ctrl, 2 ^ k0 + 8⟩⟩ ∧
        oldSlabOpt = some oldSlab ∧
        oldSlab.base = h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) ∧
        oldSlab.len = 16 * 2 ^ k0))
    (hpost : rrPost pool block mapPtr entries mapM netBudget liveUsed sc ⊢
      post [.int .w64 0xffffffffffffffff#64])
    (w : WorldState SepProp) (F : SepProp) :
    let newCtrl := newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)
    let newMask := BitVec.ofNat 64 (2 ^ newK - 1)
    let newFc := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK))
    let oldBuckets := if entries = [] then 1#64 else BitVec.ofNat 64 entries.length
    let Ucore := TableBucketsOwn newCtrl newEntries ∗
      block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
      pool netBudget (liveUsed + liveTableCost newEntries) (liveTableCount entries + 1) sc
    let U := match oldSlabOpt with
      | none => Ucore
      | some oldSlab =>
          (block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (Pure.tableAllocBytes entries.length) ∗
            Ucore) ∗ oldSlab.interp (L := rrAtomIpm)
    RzWorldOk3 mapPtr newCtrl h oldO newK (ctrlBytesOf newK newEntries) U w →
    (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
      rrWpBlock (rrEnvCtx pool block) ab post tailPost onExit 46
        (rzBlk46Args mapPtr (BitVec.ofNat 64 mapM.length) h.ctrl h.bucketMask oldBuckets newCtrl newFc newMask) := by
  intro newCtrl newMask newFc oldBuckets Ucore U ⟨hOrig, hB0, hB2, hWs, hUser⟩
  have ⟨hnb4, hnb30⟩ := pow2_bounds_of_inv hnewK_2 hnewK_30
  have hne_new : newEntries ≠ [] := fun hn => by rw [hn] at hlen_new; simp at hlen_new; omega
  have hfc_lt := rr_fullCapacity_pow2_lt_u64 hnewK_2 hnewK_30
  have hitems_len : mapM.length = h.items.toNat :=
    (Pure.SwissTableInv_items_eq_length hinv_old href_old).symm
  have hfc_sub_eq :
      newFc - BitVec.ofNat 64 mapM.length =
        BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length) := by
    apply BitVec.eq_of_toNat_eq
    have hle : BitVec.ofNat 64 mapM.length ≤ newFc := by
      dsimp only [newFc]
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    dsimp only [newFc]
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  let newGl := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length)
  let h1 : RawMapHdr := { ctrl := newCtrl, bucketMask := newMask, growthLeft := newGl, items := h.items }
  have hgl1_nat : h1.growthLeft.toNat = Pure.fullCapacity (2 ^ newK) - mapM.length := by
    dsimp only [h1, newGl]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnew_ctrl_nat : newCtrl.toNat = newPtr.toNat + 16 * 2 ^ newK := by
    dsimp only [newCtrl]; unfold Pure.tableAllocBytes at hnew_u64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnew_base_eq : newCtrl - BitVec.ofNat 64 (16 * 2 ^ newK) = newPtr :=
    BitVec.add_sub_cancel newPtr (BitVec.ofNat 64 (16 * 2 ^ newK))
  have hcnt_new : liveTableCount newEntries = 1 := by
    unfold liveTableCount; rw [List.isEmpty_eq_false_iff.mpr hne_new]; rfl
  have hpack_post :
      (ptsTo mapPtr .full (rawMapHdrBytes h1) ∗
        ptsTo newCtrl .full (ctrlBytesOf newK newEntries) ∗
        TableBucketsOwn newCtrl newEntries ∗
        block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
        pool netBudget (liveUsed - liveTableCost entries + liveTableCost newEntries)
          (liveTableCount newEntries) sc ∗ F) ⊢
        rrWpBlock (rrEnvCtx pool block) ab post tailPost onExit 26 [] := by
    refine rr_blk26_ret_wp ?_
    refine Entails.trans (Q := rrPost pool block mapPtr entries mapM netBudget liveUsed sc ∗ F) ?_
      (Entails.trans (sepConj_elim_left _ _) hpost)
    unfold rrPost
    refine Entails.trans ?_ (sepConj_mono_left F (sepExists_intro _ newEntries))
    refine Entails.trans ?_ (sepConj_mono_left F (sepExists_intro _ h1))
    have hback_close :
        (block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
          TableBucketsOwn newCtrl newEntries ∗
          ptsTo newCtrl .full (ctrlBytesOf newK newEntries)) ⊢
          TableBackingOwn block h1 newEntries := by
      refine Entails.trans ?_ (rr_tableBackingOwn_close_nonempty block h1 newEntries hne_new)
      dsimp only [h1, ctrlBytesOf]; rw [hlen_new, hnew_base_eq]
      exact pure_sepConj_intro_left
        ⟨rfl, by rw [hgl1_nat],
          by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
          hnew_ne, hnew_al, hnew_ctrl_nat, hnew_uva, hnew_u64⟩
        Entails.rfl
    rw [← rawMapHdrOwn_eq_ptsTo]
    refine Entails.trans
      (Q := (rawMapHdrOwn mapPtr .full h1 ∗
              ((block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
                TableBucketsOwn newCtrl newEntries ∗
                ptsTo newCtrl .full (ctrlBytesOf newK newEntries)) ∗
              pool netBudget (liveUsed - liveTableCost entries + liveTableCost newEntries)
                (liveTableCount newEntries) sc)) ∗ F)
      (by sep_perm) ?_
    refine sepConj_mono_left F ?_
    refine pure_sepConj_intro_left
      ⟨hne_new, by rw [hgl1_nat]; omega, hdel0_new, by omega,
        hmap_ne, hmap_al, hmap_bnd, by rw [hgl1_nat, ← hitems_len]; exact hinv_new, href_new⟩ ?_
    exact sepConj_mono_right _ (sepConj_mono_left _ hback_close)
  -- Block 46: 3× `rr_store_hdr64` on Origin 0 (framing Origin 1 & Origin 2 by `rfl`!)
  have ho0 : w.mem.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩) := by rw [hOrig]; rfl
  rr_enter rr_l2_blk46
  rr_steps
  refine rr_store_hdr64 (off := 0) (v := newCtrl) ho0 (by simp [envGet, Val.as64]) rfl hmap_bnd (by omega) hWs
    fun hOrigA hWsA => ?_
  dsimp only [WorldState.withMem]
  let stA := w.mem.writeSlice ⟨0, 0, 8⟩ (leBytes64 newCtrl)
  have ho0A : stA.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩) := by rw [hOrigA, hOrig]; rfl
  rr_steps
  refine rr_store_hdr64 (off := 8) (v := newMask) ho0A rfl rfl hmap_bnd (by omega) hWsA
    fun hOrigB hWsB => ?_
  dsimp only [WorldState.withMem]
  let stB := stA.writeSlice ⟨0, 8, 8⟩ (leBytes64 newMask)
  have ho0B : stB.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩) := by rw [hOrigB, hOrigA, hOrig]; rfl
  rr_steps
  refine rr_store_hdr64 (off := 16) (v := newFc - BitVec.ofNat 64 mapM.length) ho0B rfl rfl hmap_bnd (by omega) hWsB
    fun hOrigC hWsC => ?_
  dsimp only [WorldState.withMem]
  let stC := stB.writeSlice ⟨0, 16, 8⟩ (leBytes64 (newFc - BitVec.ofNat 64 mapM.length))
  have hOrigC_full : stC.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some oldO, some ⟨.mut, ⟨newCtrl, 2 ^ newK + 8⟩⟩] :=
    hOrigC.trans (hOrigB.trans (hOrigA.trans hOrig))
  have hB0_C : stC.bytes 0 = rawMapHdrBytes h1 := by
    have h0 : stA.bytes 0 = rawMapHdrBytes { h with ctrl := newCtrl } := by
      dsimp only [stA, MemState.writeSlice, MemState.writeOrigin]
      simp only [beq_self_eq_true, ↓reduceIte]; rw [hB0]; exact rr_spliceBytes_rawMapHdr_0 h newCtrl
    have h1' : stB.bytes 0 = rawMapHdrBytes { h with ctrl := newCtrl, bucketMask := newMask } := by
      dsimp only [stB, MemState.writeSlice, MemState.writeOrigin]
      simp only [beq_self_eq_true, ↓reduceIte]; rw [h0]
      exact rr_spliceBytes_rawMapHdr_8 { h with ctrl := newCtrl } newMask
    dsimp only [stC, MemState.writeSlice, MemState.writeOrigin]
    simp only [beq_self_eq_true, ↓reduceIte]; rw [h1', hfc_sub_eq]
    exact rr_spliceBytes_rawMapHdr_16 { h with ctrl := newCtrl, bucketMask := newMask } newGl
  have hB1_C : stC.bytes 1 = w.mem.bytes 1 := by
    dsimp only [stC, stB, stA]; v4_frame
  have hB2_C : stC.bytes 2 = ctrlBytesOf newK newEntries := by
    dsimp only [stC, stB, stA]; rw [← hB2]; v4_frame
  rr_steps
  rcases hOldState with ⟨rfl, hmask0, rfl, rfl⟩ |
    ⟨k0, oldSlab, hk0_2, hk0_29, hlen0, hmask_eq, hop_ne, hoctrl_nat, hop_u64, rfl, rfl, hSlabBase, hSlabLen⟩
  · -- Empty old table (`h.bucketMask = 0`): branch to Block 26 → 49 directly
    rr_condBr
    · intro _
      rw [interpWorld_atom_eq, sepPropState_interp, hUser]
      dsimp only [U, Ucore]
      rw [show liveTableCost ([] : List Pure.BucketEntry) = 0 from rfl, Nat.sub_zero] at hpack_post
      rw [show liveTableCount ([] : List Pure.BucketEntry) = 0 from rfl, Nat.zero_add, ← hcnt_new]
      refine Entails.trans ?_ hpack_post
      have hInterpC : interp (L := rrAtomIpm) stC =
          (ptsTo mapPtr .full (rawMapHdrBytes h1) ∗
            (ptsTo h.ctrl .discarded (stC.bytes 1) ∗
              (ptsTo newCtrl .full (ctrlBytesOf newK newEntries) ∗ emp))) := by
        unfold interp; rw [hOrigC_full]
        dsimp only [interpFrom, Kind.dq]
        rw [hB0_C, hB2_C]; rfl
      rw [hInterpC]
      refine Entails.trans
        (Q := (ptsTo mapPtr .full (rawMapHdrBytes h1) ∗
                ptsTo newCtrl .full (ctrlBytesOf newK newEntries) ∗
                TableBucketsOwn newCtrl newEntries ∗
                block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
                pool netBudget (liveUsed + liveTableCost newEntries) (liveTableCount newEntries) sc ∗ F) ∗
              ptsTo h.ctrl .discarded (stC.bytes 1))
        (by sep_perm) ?_
      exact sepConj_elim_left _ _
    · intro hfalse; exfalso; rw [hmask0] at hfalse; simp at hfalse
  · -- Non-empty old table: Block 47 coalesces Origin 1 + `oldSlab` via `world_free_absorb` → `rust_dealloc`!
    have ⟨hob4, hob30⟩ := pow2_bounds_of_inv hk0_2 (by omega)
    have hne_ent : entries ≠ [] := fun hn => by rw [hn] at hlen0; simp at hlen0; omega
    have hmask_ne : h.bucketMask ≠ 0#64 := by
      rw [hmask_eq]; intro hz
      have hnat := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
      change 2 ^ k0 - 1 = 0 at hnat; omega
    rr_condBr
    · intro hz; exfalso; exact hmask_ne (eq_of_beq hz)
    · intro _
      let oldPtr := h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)
      let oldReq := Pure.tableAllocBytes (2 ^ k0)
      have hcost_old : liveTableCost entries = Pure.tableAllocCost oldReq := by
        simp [liveTableCost, hne_ent, hlen0, oldReq]
      have hcnt_old : liveTableCount entries = 1 := by simp [liveTableCount, hne_ent]
      have haddr_req := rr_rehash_dealloc_addr_eq h.ctrl hk0_2 (by omega)
      have hob_eq : oldBuckets = BitVec.ofNat 64 (2 ^ k0) := by
        dsimp only [oldBuckets]; simp only [hne_ent, ↓reduceIte, hlen0]
      -- Coalesce `oldSlab` (`[oldPtr, h.ctrl)`) + Origin 1 (`[h.ctrl, h.ctrl + 2^k0 + 8)`) + empty `suf`
      let sufBase := oldPtr + BitVec.ofNat 64 oldReq
      let suf : FlatSlab := FlatSlab.ofBytes sufBase [] (by simp; exact Nat.le_of_lt sufBase.isLt)
      have hSufInterp : suf.interp (L := rrAtomIpm) = emp := by
        unfold FlatSlab.interp
        rw [FlatSlab.ofBytes_toBytes]; exact ptsTo_nil _ .full
      have ho1_C : stC.origins[1]? = some (some ⟨.mut, ⟨h.ctrl, 2 ^ k0 + 8⟩⟩) := by rw [hOrigC_full]; rfl
      have hOldBase : h.ctrl = oldSlab.base + BitVec.ofNat 64 oldSlab.len := by
        rw [hSlabBase, hSlabLen]; exact (BitVec.sub_add_cancel h.ctrl _).symm
      have hOldSuf : oldSlab.base + BitVec.ofNat 64 (oldSlab.len + (2 ^ k0 + 8)) = suf.base := by
        rw [hSlabBase, hSlabLen]
        dsimp only [suf, sufBase, FlatSlab.ofBytes, oldPtr, oldReq, Pure.tableAllocBytes]
        congr 2; omega
      have hOldNw : oldSlab.base.toNat + (oldSlab.len + (2 ^ k0 + 8) + suf.len) ≤ 2 ^ 64 := by
        dsimp only [suf, FlatSlab.ofBytes]; rw [List.length_nil, hSlabBase, hSlabLen]
        unfold Pure.tableAllocBytes at hop_u64; omega
      let wNoSlab : WorldState SepProp :=
        ⟨stC, block oldPtr oldReq ∗ Ucore⟩
      have hAbs := world_free_absorb (stSpec := sepPropState) (w := wNoSlab) (oid := 1)
        (o := ⟨.mut, ⟨h.ctrl, 2 ^ k0 + 8⟩⟩) ho1_C rfl hWsC oldSlab suf hOldBase hOldSuf hOldNw (F := F)
      dsimp only at hAbs
      let merged := oldSlab.absorb (stC.bytes 1) suf (by rw [hWsC 1 _ ho1_C]; exact hOldSuf)
        (by rw [hWsC 1 _ ho1_C]; exact hOldNw)
      have hMergedBase : merged.base = oldPtr := hSlabBase
      have hMergedLen : merged.len = oldReq := by
        have hLen1 : (stC.bytes 1).length = 2 ^ k0 + 8 := hWsC 1 _ ho1_C
        dsimp only [merged, FlatSlab.absorb, FlatSlab.merge, suf, FlatSlab.ofBytes, oldReq, Pure.tableAllocBytes]
        rw [List.length_nil, hSlabLen, hLen1]; omega
      have hUninit : merged.interp (L := rrAtomIpm) ⊢ |==> ptsToUninit oldPtr oldReq := by
        have hu := flatSlab_to_ptsToUninit merged
        rwa [hMergedBase, hMergedLen] at hu
      refine Entails.trans
        (Q := interpWorld (L := rrAtomIpm) sepPropState (wNoSlab.withMem (stC.free 1)) ∗
          merged.interp (L := rrAtomIpm) ∗ F)
        ?_ ?_
      · refine Entails.trans
          (Q := interpWorld (L := rrAtomIpm) sepPropState wNoSlab ∗
            (oldSlab.interp (L := rrAtomIpm) ∗ suf.interp (L := rrAtomIpm)) ∗ F)
          ?_ hAbs
        rw [interpWorld_atom_eq, interpWorld_atom_eq, sepPropState_interp, sepPropState_interp,
            hUser, hSufInterp]
        dsimp only [U, wNoSlab, oldPtr, oldReq]; rw [hlen0]; sep_perm
      -- Step Block 47: `rust_dealloc(oldPtr, oldReq, 8)` via `rrDeallocTableBupdV4Spec`
      rr_enter rr_l2_blk47
      rr_steps
      have hdealloc_call :
          arm64V4Arch.hasCall (rrEnvCtx pool block) 3 4
            (rrDeallocTableBupdV4Spec pool block oldPtr oldReq netBudget
              (liveUsed + liveTableCost newEntries) 2 sc) :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, oldPtr, oldReq, netBudget,
          liveUsed + liveTableCost newEntries, 2, sc, rfl⟩)))
      refine wpOps_call_void_erased hdealloc_call
        (F := interp (L := rrAtomIpm) (stC.free 1) ∗
          TableBucketsOwn newCtrl newEntries ∗
          block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗ F)
        (postBody := pool netBudget (liveUsed + liveTableCost newEntries - Pure.tableAllocCost oldReq) (2 - 1) sc)
        ?_
        (by dsimp only [rrDeallocTableBupdV4Spec]; exact sepConj_elim_right _ _)
        (fun r rs => by dsimp only [rrDeallocTableBupdV4Spec]; exact Entails.trans (sepConj_elim_left _ _) (pure_elim fun h => nomatch h)) ?_
      · simp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, rrDeallocTableBupdV4Spec]
        rw [interpWorld_atom_eq, sepPropState_interp]
        dsimp only [WorldState.withMem, wNoSlab, Ucore]
        rw [hcnt_old]
        refine Entails.trans
          (Q := (merged.interp (L := rrAtomIpm) ∗ block oldPtr oldReq ∗
              pool netBudget (liveUsed + liveTableCost newEntries) 2 sc) ∗
            (interp (L := rrAtomIpm) (stC.free 1) ∗
              TableBucketsOwn newCtrl newEntries ∗
              block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗ F))
          (by sep_perm) ?_
        refine sepConj_mono_left _ ?_
        refine pure_sepConj_intro_left ?_ (sepConj_mono_left _ hUninit)
        rw [hob_eq]
        exact ⟨haddr_req.1, hop_ne, ⟨k0, hk0_2, by omega, rfl⟩, by decide,
          by rw [← hcost_old]; omega, hbud_fit⟩
      · rr_br
        rw [show liveUsed + liveTableCost newEntries - Pure.tableAllocCost oldReq =
            liveUsed - liveTableCost entries + liveTableCost newEntries by rw [← hcost_old]; omega,
            show (2 : Nat) - 1 = liveTableCount newEntries by rw [hcnt_new]]
        refine Entails.trans ?_ hpack_post
        have hInterpFree : interp (L := rrAtomIpm) (stC.free 1) =
            (ptsTo mapPtr .full (rawMapHdrBytes h1) ∗
              (ptsTo newCtrl .full (ctrlBytesOf newK newEntries) ∗ emp)) := by
          unfold interp MemState.free; rw [hOrigC_full]
          dsimp only [List.set, interpFrom, Kind.dq]
          rw [hB0_C, hB2_C]; rfl
        change (pool _ _ _ _ ∗ _) ⊢ _
        rw [hInterpFree]; sep_perm

/-! ## 3. Block 36 Group-Advance Loop & Blocks 42–43 Destination Probe Loop (`regionLiftTerm_loop`) -/

private theorem resize_advance_loop_region {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (w0 : WorldState SepProp)
    (mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv newMaskBv : BitVec 64)
    (k0 newK remItems : Nat) (entries : List Pure.BucketEntry) (mapM : Pure.AssocMap)
    (accEntries : List Pure.BucketEntry) (mAcc : Pure.AssocMap)
    (hk2 : 2 ≤ k0) (hk29 : k0 ≤ 29) (hlen : entries.length = 2 ^ k0)
    (hctrl_nw : oldCtrl.toNat + (2 ^ k0 + 8) ≤ 2 ^ 64)
    (ho1 : w0.mem.origins[1]? = some (some ⟨.mut, ⟨oldCtrl, 2 ^ k0 + 8⟩⟩))
    (hB1 : w0.mem.bytes 1 = ctrlBytesOf k0 entries) (hWs : w0.mem.WellSized) :
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbReserveRehash_l2 ab
      post tailPost onExit sepPropState
      { entry := 36, bodyBlocks := [36], exits := [37] }
      (fun args w =>
        w = w0 ∧
        ∃ base : Nat, base < 2 ^ k0 ∧
          ResizeScanInv k0 newK entries mapM base 0#8 remItems accEntries mAcc ∧
          args = rzBlk36Args mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv newMaskBv
            base remItems)
      (fun exitBlk exitArgs w' =>
        w' = w0 ∧ exitBlk = 37 ∧
        ∃ (base' : Nat) (m8' : BitVec 8),
          m8' ≠ 0#8 ∧
          ResizeScanInv k0 newK entries mapM base' m8' remItems accEntries mAcc ∧
          exitArgs = rzBlk35Args mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv newMaskBv
            base' remItems (Pure.expandHighBitMask m8')) := by
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 (by omega)
  refine regionLiftTerm_loop _
    (fun args _ => 2 ^ k0 - (args.getD 7 (.int .w64 0#64)).as64.toNat) _ fun meas => ?_
  intro args w F ⟨⟨hW, base, hbase_lt, hinv, hArgs⟩, hMeas⟩ hExit
  subst hW; subst hArgs
  dsimp only [rzBlk36Args, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Val.as64] at hMeas ⊢
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hMeas
  have ⟨hk3, hlt16, hinv'⟩ := ResizeScanInv_advance_group hinv
  have hbase_eq : BitVec.ofNat 64 base + 8#64 = BitVec.ofNat 64 (base + 8) := by
    rw [← BitVec.ofNat_add]
  have hptr_eq : oldCtrl + BitVec.ofNat 64 base + 8#64 = oldCtrl + BitVec.ofNat 64 (base + 8) := by
    rw [BitVec.add_assoc, hbase_eq]
  rr_enter rr_l2_blk36
  rr_steps
  refine rr_load_ctrl64 (oid := 1) (off := base + 8) ho1 rfl hptr_eq hctrl_nw (by omega) hWs ?_
  rw [hB1]
  rr_steps
  rw [rr_v4_cmge_mirrorCtrlBytes_eq hk2 hlen (by omega), hbase_eq, hptr_eq]
  let m8' := rrGroupFullMask entries (base + 8)
  by_cases hm8_0 : m8' = 0#8
  · rr_condBr
    · intro _
      have hinv0 : ResizeScanInv k0 newK entries mapM (base + 8) 0#8 remItems accEntries mAcc := by
        rwa [← hm8_0]
      refine hExit 36 _ w (by simp) (Or.inl ⟨rfl, ⟨rfl, base + 8, by omega, hinv0, rfl⟩, ?_⟩)
      dsimp only [rzBlk36Args, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, Val.as64]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · intro hfalse; exfalso
      change (Pure.expandHighBitMask m8' == 0#64) = false at hfalse
      rw [hm8_0] at hfalse; revert hfalse; decide
  · have hexp_ne : Pure.expandHighBitMask m8' ≠ 0#64 := fun hz =>
      hm8_0 ((Pure.expandHighBitMask_eq_zero_iff m8').mp hz)
    rr_condBr
    · intro hz; exfalso; exact hexp_ne (eq_of_beq hz)
    · intro _
      exact hExit 37 _ w (by simp) (Or.inr ⟨by simp, rfl, rfl, base + 8, m8', hm8_0, hinv', rfl⟩)

private theorem resize_dst_probe_loop_region {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (w0 : WorldState SepProp)
    (mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv newMaskBv
      mask64 srcSlotBase key : BitVec 64)
    (base remItems newK tgtStep : Nat) (accEntries : List Pure.BucketEntry)
    (hnewK_3 : 3 ≤ newK) (hnewK_30 : newK ≤ 30) (hlen_acc : accEntries.length = 2 ^ newK)
    (hnew_mask : newMaskBv = BitVec.ofNat 64 (2 ^ newK - 1))
    (hnew_nw : newCtrl.toNat + (2 ^ newK + 8) ≤ 2 ^ 64)
    (ho2 : w0.mem.origins[2]? = some (some ⟨.mut, ⟨newCtrl, 2 ^ newK + 8⟩⟩))
    (hB2 : w0.mem.bytes 2 = ctrlBytesOf newK accEntries) (hWs : w0.mem.WellSized)
    (htgt_lt : tgtStep < 2 ^ newK)
    (htgt_some : ∃ lane < 8,
      (Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) tgtStep) lane).getLsbD 7 = true)
    (htgt_prev : ∀ s l : Nat, s < tgtStep → l < 8 →
      (Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) s) l).getLsbD 7 = false) :
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbReserveRehash_l2 ab
      post tailPost onExit sepPropState
      { entry := 42, bodyBlocks := [42, 43], exits := [38] }
      (fun args w =>
        w = w0 ∧
        ∃ step : Nat, step < tgtStep ∧
          args = rzBlk42Args mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv newMaskBv
            base remItems (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) step) (8 * (step + 1))
            mask64 srcSlotBase key)
      (fun exitBlk exitArgs w' =>
        w' = w0 ∧ exitBlk = 38 ∧
        let tgtPos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) tgtStep
        exitArgs = rzBlk38Args (Pure.expandByteMask (rrGroupSpecialMask accEntries tgtPos))
          mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv newMaskBv
          base remItems tgtPos mask64 srcSlotBase key) := by
  have hk2 : 2 ≤ newK := by omega
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hnewK_30
  refine regionLiftTerm_loop _
    (fun args _ => tgtStep - (args.getD 16 (.int .w64 0#64)).as64.toNat / 8) _ fun meas => ?_
  intro args w F ⟨⟨hW, step, hstep_lt_tgt, hArgs⟩, hMeas⟩ hExit
  subst hW; subst hArgs; subst hnew_mask
  dsimp only [rzBlk42Args, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Val.as64] at hMeas ⊢
  have hstep_lt : step < 2 ^ newK := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show 8 * (step + 1) / 8 = step + 1 by omega] at hMeas
  let step' := step + 1
  let pos' := Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) step'
  have hpos'_lt : pos' < 2 ^ newK := Nat.mod_lt _ (Nat.two_pow_pos newK)
  have hpos'_bv :
      (BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) step) +
          BitVec.ofNat 64 (8 * (step + 1))) &&&
        BitVec.ofNat 64 (2 ^ newK - 1) = BitVec.ofNat 64 pos' := by
    apply BitVec.eq_of_toNat_eq
    rw [Pure.probeGroupPos_succ_bv (Pure.fxHash key) hnewK_30 hstep_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rr_enter rr_l2_blk42
  rr_steps
  refine rr_load_ctrl64 (oid := 2) (off := pos') ho2 rfl (congrArg (newCtrl + ·) hpos'_bv) hnew_nw (by omega) hWs ?_
  rw [hB2]
  rr_steps
  rw [rr_v4_cmlt_mirrorCtrlBytes_eq hk2 hlen_acc hpos'_lt, hpos'_bv]
  by_cases hHit : step' = tgtStep
  · have hm8_ne : rrGroupSpecialMask accEntries pos' ≠ 0#8 := by
      obtain ⟨l, hl, hbit⟩ := htgt_some
      intro hz
      have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
      unfold rrGroupSpecialMask at hget
      rw [Pure.packMask8_getLsbD _ hl] at hget
      dsimp only [pos'] at hget; rw [hHit, hbit] at hget; simp at hget
    have hexp_ne : Pure.expandByteMask (rrGroupSpecialMask accEntries pos') ≠ 0#64 := fun hz =>
      hm8_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
    rr_condBr
    · intro _
      dsimp only [pos']; rw [hHit]
      exact hExit 38 _ w (by simp) (Or.inr ⟨by simp, rfl, rfl, rfl⟩)
    · intro hfalse; exfalso; exact hexp_ne (bne_eq_false_iff_eq.mp hfalse)
  · have hst_lt : step' < tgtStep := by omega
    have hm8_0 : rrGroupSpecialMask accEntries pos' = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro l hl
      unfold rrGroupSpecialMask
      rw [Pure.packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
      exact htgt_prev step' l hst_lt hl
    have hexp0 : Pure.expandByteMask (rrGroupSpecialMask accEntries pos') = 0#64 := by
      rw [hm8_0]; rfl
    rr_condBr
    · intro htrue; exfalso; rw [hexp0] at htrue; simp at htrue
    · intro _
      rr_enter rr_l2_blk43
      rr_br
      have hstr_eq : BitVec.ofNat 64 (8 * (step + 1)) + 8#64 = BitVec.ofNat 64 (8 * (step' + 1)) := by
        rw [← BitVec.ofNat_add]; congr 1
      rw [hstr_eq]
      refine hExit 42 _ w (by simp) (Or.inl ⟨rfl, ⟨rfl, step', hst_lt, rfl⟩, ?_⟩)
      dsimp only [rzBlk42Args, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, Val.as64]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show 8 * (step' + 1) / 8 = step' + 1 by omega]; omega

/-! ## 4. Main `resize` Copy Loop (`regionLiftTerm_loop` over Blocks `35, 37, 41, 38, 39, 40`) -/

private theorem resize_copy_loop_region {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv : BitVec 64)
    (h : RawMapHdr) (k0 newK : Nat) (entries : List Pure.BucketEntry) (mapM : Pure.AssocMap)
    (oldSlab : FlatSlab) (Uconst : SepProp)
    (hk2 : 2 ≤ k0) (hk29 : k0 ≤ 29) (hnewK_eq : newK = k0 + 1)
    (hlen0 : entries.length = 2 ^ k0)
    (hOldSlab : FlatSlabMatchesEntries oldCtrl entries oldSlab)
    (hold_nat : 16 * 2 ^ k0 ≤ oldCtrl.toNat) (hold_nw : oldCtrl.toNat + (2 ^ k0 + 8) ≤ 2 ^ 64)
    (hnew_nw : newCtrl.toNat + (2 ^ newK + 8) ≤ 2 ^ 64) :
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbReserveRehash_l2 ab
      post tailPost onExit sepPropState
      { entry := 35, bodyBlocks := [35, 36, 37, 38, 39, 40, 41, 42, 43], exits := [46] }
      (fun args w =>
        ∃ (remItems base : Nat) (m8 : BitVec 8)
          (accEntries : List Pure.BucketEntry) (mAcc : Pure.AssocMap),
          ResizeScanInv k0 newK entries mapM base m8 remItems accEntries mAcc ∧
          args = rzBlk35Args mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv
            (BitVec.ofNat 64 (2 ^ newK - 1)) base remItems (Pure.expandHighBitMask m8) ∧
          RzWorldOk3 mapPtr newCtrl h ⟨.mut, ⟨oldCtrl, 2 ^ k0 + 8⟩⟩ newK (ctrlBytesOf newK accEntries)
            ((TableBucketsOwn newCtrl accEntries ∗ Uconst) ∗ oldSlab.interp (L := rrAtomIpm)) w ∧
          w.mem.bytes 1 = ctrlBytesOf k0 entries)
      (fun exitBlk exitArgs w' =>
        exitBlk = 46 ∧
        exitArgs = rzBlk46Args mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv
          (BitVec.ofNat 64 (2 ^ newK - 1)) ∧
        ∃ accF : List Pure.BucketEntry,
          accF.length = 2 ^ newK ∧
          accF.countP Pure.BucketEntry.isDeleted = 0 ∧
          Pure.SwissTableInv accF (Pure.fullCapacity (2 ^ newK) - mapM.length) mapM.length ∧
          Pure.RefinesAssocMap accF mapM ∧
          RzWorldOk3 mapPtr newCtrl h ⟨.mut, ⟨oldCtrl, 2 ^ k0 + 8⟩⟩ newK (ctrlBytesOf newK accF)
            ((TableBucketsOwn newCtrl accF ∗ Uconst) ∗ oldSlab.interp (L := rrAtomIpm)) w' ∧
          w'.mem.bytes 1 = ctrlBytesOf k0 entries) := by
  have hnewK_3 : 3 ≤ newK := by omega
  have hnewK_2 : 2 ≤ newK := by omega
  have hnewK_30 : newK ≤ 30 := by omega
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 (by omega)
  have ⟨hnb4, hnb30⟩ := pow2_bounds_of_inv hnewK_2 hnewK_30
  refine regionLiftTerm_loop _
    (fun args _ => (args.getD 10 (.int .w64 0#64)).as64.toNat) _ fun meas => ?_
  intro args w F ⟨⟨remItems, base, m8, accEntries, mAcc, hinv, hArgs, hWOk, hB1⟩, hMeas⟩ hExit
  subst hArgs
  rcases hWOk with ⟨hOrig, hB0, hB2, hWs, hUser⟩
  have hWOk' : RzWorldOk3 mapPtr newCtrl h ⟨.mut, ⟨oldCtrl, 2 ^ k0 + 8⟩⟩ newK (ctrlBytesOf newK accEntries)
      ((TableBucketsOwn newCtrl accEntries ∗ Uconst) ∗ oldSlab.interp (L := rrAtomIpm)) w :=
    ⟨hOrig, hB0, hB2, hWs, hUser⟩
  have hrem1 : 1 ≤ remItems := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨remItems', rfl⟩ : ∃ r, remItems = r + 1 := ⟨remItems - 1, by omega⟩
  have hrem_ub : remItems' + 1 ≤ 2 ^ 30 := by
    have hle := hinv.2.2.2.2.2.2.1; have hsum := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hfc := rr_fullCapacity_le (2 ^ k0); omega
  dsimp only [rzBlk35Args, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Val.as64] at hMeas ⊢
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hMeas
  have ho1 : w.mem.origins[1]? = some (some ⟨.mut, ⟨oldCtrl, 2 ^ k0 + 8⟩⟩) := by rw [hOrig]; rfl
  have ho2 : w.mem.origins[2]? = some (some ⟨.mut, ⟨newCtrl, 2 ^ newK + 8⟩⟩) := by rw [hOrig]; rfl
  -- Shared Block 37 continuation once a non-zero group mask `m8'` is active
  have hBlk37 : ∀ (base' : Nat) (m8' : BitVec 8), m8' ≠ 0#8 →
      ResizeScanInv k0 newK entries mapM base' m8' (remItems' + 1) accEntries mAcc →
      (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
        rrWpBlock envCtx ab post tailPost onExit 37
          (rzBlk35Args mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv
            (BitVec.ofNat 64 (2 ^ newK - 1)) base' (remItems' + 1) (Pure.expandHighBitMask m8')) := by
    intro base' m8' hm8_ne hinv'
    have hlen_acc : accEntries.length = 2 ^ newK := hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hinv_acc := hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hlane_lt, hsrc_lt, key, val, hlt_src, hent_src, _, _⟩ :=
      ResizeScanInv_current_item hinv' hm8_ne
    let lane := Pure.lowestSetBit8 m8'
    let srcIdx := base' + lane
    have hacc_ne : accEntries ≠ [] := fun hn => by rw [hn] at hlen_acc; simp at hlen_acc; omega
    let hash := Pure.fxHash key
    let h1Pos := hash.toNat % 2 ^ newK
    have hh1_lt : h1Pos < 2 ^ newK := Nat.mod_lt _ (Nat.two_pow_pos newK)
    obtain ⟨tgtStep, _, htgt_lt_len, htgt_some_len, htgt_prev_len⟩ :=
      Pure.SwissTableInv_first_special_group hinv_acc hacc_ne hash
    have htgt_lt : tgtStep < 2 ^ newK := by rwa [hlen_acc] at htgt_lt_len
    have htgt_some : ∃ l < 8,
        (Pure.groupLaneByte accEntries (Pure.probeGroupPos hash (2 ^ newK) tgtStep) l).getLsbD 7 = true := by
      rwa [hlen_acc] at htgt_some_len
    have htgt_prev : ∀ s l : Nat, s < tgtStep → l < 8 →
        (Pure.groupLaneByte accEntries (Pure.probeGroupPos hash (2 ^ newK) s) l).getLsbD 7 = false := by
      rwa [hlen_acc] at htgt_prev_len
    let tgtPos := Pure.probeGroupPos hash (2 ^ newK) tgtStep
    have htgtPos_lt : tgtPos < 2 ^ newK := Nat.mod_lt _ (Nat.two_pow_pos newK)
    let tgtM8 := rrGroupSpecialMask accEntries tgtPos
    have htgtM8_ne : tgtM8 ≠ 0#8 := by
      obtain ⟨l, hl, hbit⟩ := htgt_some
      intro hz
      have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
      unfold tgtM8 rrGroupSpecialMask at hget
      rw [Pure.packMask8_getLsbD _ hl] at hget
      dsimp only [tgtPos] at hget; rw [hbit] at hget; simp at hget
    have hsrc_bv :
        BitVec.ofNat 64 base' +
          (evalUnOp .clz .w64 (evalUnOp .rbit .w64 (Pure.expandHighBitMask m8')) >>> 3) =
          BitVec.ofNat 64 srcIdx := by
      dsimp only [evalUnOp, W.bits]
      rw [bvClz_bvRbit_expandHighBitMask_shr3, ← BitVec.ofNat_add]
    have hSrcAddr : oldSlab.base + BitVec.ofNat 64 (16 * (entries.length - 1 - srcIdx)) =
        bucketSlotAddr oldCtrl srcIdx :=
      flatSlab_bucketSlot_addr (by rw [hlen0]; exact hold_nat) hlt_src hOldSlab.1
    have hSrcSub : (oldCtrl - (BitVec.ofNat 64 srcIdx <<< 4)) + 0xfffffffffffffff0#64 =
        bucketSlotAddr oldCtrl srcIdx :=
      rr_slot_addr_sub_eq oldCtrl (by omega)
    -- Continuation at Block 38 once `tgtPos` and `tgtM8` are found
    have hBlk38 : ∀ a38,
        a38 = rzBlk38Args (Pure.expandByteMask tgtM8) mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv
          newCtrl newFcBv (BitVec.ofNat 64 (2 ^ newK - 1)) base' (remItems' + 1) tgtPos
          (Pure.expandHighBitMask m8') (oldCtrl - (BitVec.ofNat 64 srcIdx <<< 4)) key →
        (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
          rrWpBlock envCtx ab post tailPost onExit 38 a38 := by
      intro a38 ha38; subst ha38
      obtain ⟨hdst_lane_lt, hdst_lane_bit, _⟩ := Pure.lowestSetBit8_spec htgtM8_ne
      let dstLane := Pure.lowestSetBit8 tgtM8
      let dstIdx := (tgtPos + dstLane) % 2 ^ newK
      have hdst_lt : dstIdx < 2 ^ newK := Nat.mod_lt _ (Nat.two_pow_pos newK)
      have hdst_bv :
          (BitVec.ofNat 64 tgtPos +
              (evalUnOp .clz .w64 (evalUnOp .rbit .w64 (Pure.expandByteMask tgtM8)) >>> 3)) &&&
            BitVec.ofNat 64 (2 ^ newK - 1) = BitVec.ofNat 64 dstIdx := by
        dsimp only [evalUnOp, W.bits]
        rw [bvClz_bvRbit_expandByteMask_shr3, rr_and_mask_eq _ hnewK_30]
        have hadd : (BitVec.ofNat 64 tgtPos + BitVec.ofNat 64 dstLane).toNat = tgtPos + dstLane := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [hadd]
      have hdst_spec : (accEntries[dstIdx]'(by omega)).isSpecial = true := by
        have hbit' : (Pure.groupLaneByte accEntries tgtPos dstLane).getLsbD 7 = true := by
          have hb : tgtM8.getLsbD dstLane = true := hdst_lane_bit
          unfold tgtM8 rrGroupSpecialMask at hb
          rwa [Pure.packMask8_getLsbD _ hdst_lane_lt] at hb
        have hge8 : 8 ≤ accEntries.length := by
          rw [hlen_acc]; have : 2 ^ 3 ≤ 2 ^ newK := Nat.pow_le_pow_right (by decide : 0 < 2) hnewK_3; omega
        rw [Pure.groupLaneByte_of_ge_eight hge8] at hbit'
        have hget_eq : accEntries[(tgtPos + dstLane) % accEntries.length]'(Nat.mod_lt _ (by omega)) =
            accEntries[dstIdx]'(by omega) := by congr 1; simp [dstIdx, hlen_acc]
        rwa [hget_eq, Pure.ctrlByte_getLsbD_7] at hbit'
      have hreach :
          ∃ step l : Nat, step < 2 ^ newK ∧ l < 8 ∧
            (Pure.probeGroupPos hash (2 ^ newK) step + l) % 2 ^ newK = dstIdx ∧
            (∀ s l' : Nat, s < step → l' < 8 →
              Pure.groupLaneByte accEntries (Pure.probeGroupPos hash (2 ^ newK) s) l' ≠ Pure.TAG_EMPTY) := by
        refine ⟨tgtStep, dstLane, htgt_lt, hdst_lane_lt, rfl, fun s l' hs hl' he => ?_⟩
        have hf := htgt_prev s l' hs hl'; rw [he] at hf; exact Bool.noConfusion hf
      obtain ⟨hdst_empty, hlen_acc', hdel0_acc', hmir_acc', hstep_post⟩ :=
        ResizeScanInv_copy_step hinv' hm8_ne ⟨hlt_src, hent_src⟩ hdst_lt hdst_spec hreach
      -- Step Block 38: read `newCtrl[dstIdx]` from Origin 2
      rr_enter rr_l2_blk38
      rr_steps
      refine rr_load_ctrl8 (oid := 2) (idx := dstIdx) ho2 rfl (congrArg (newCtrl + ·) hdst_bv) hnew_nw (by omega) hWs
        (by rw [hB2]; exact rr_ctrlBytesOf_getElem? hnewK_2 hlen_acc hdst_lt) ?_
      rw [hdst_bv]
      rr_steps
      have hbit31_f :
          ((((accEntries[dstIdx]'(by omega)).ctrlByte.signExtend 32).zeroExtend 64 &&& 0x80000000#64) == 0#64) = false := by
        have hbit := Pure.signExtend32_zeroExtend64_getLsbD_31 (accEntries[dstIdx]'(by omega)).ctrlByte
        rw [Pure.ctrlByte_getLsbD_7, hdst_spec] at hbit
        have hne : (((accEntries[dstIdx]'(by omega)).ctrlByte.signExtend 32).zeroExtend 64 &&& 0x80000000#64) ≠ 0#64 := fun hz => by
          have h31 := congrArg (fun v : BitVec 64 => v.getLsbD 31) hz
          rw [BitVec.getLsbD_and, hbit] at h31; simp at h31
        simp [hne]
      rr_condBr
      · intro htrue; exfalso; rw [hbit31_f] at htrue; exact Bool.noConfusion htrue
      · -- Block 39: store `h2Tag key` + mirror in Origin 2, load 16B from `oldSlab`, store 16B into `TableBucketsOwn newCtrl`
        intro _
        have htag_b : (((key * Pure.FX_SEED) >>> 57).truncate 8) = Pure.h2Tag key :=
          rr_mul_fxSeed_shr57_trunc8 key
        have hmir_lt : Pure.mirrorWriteOffset (2 ^ newK) dstIdx < 2 ^ newK + 8 :=
          Pure.mirrorWriteOffset_lt hnewK_30
        rr_enter rr_l2_blk39
        rr_steps
        refine rr_store_ctrl8 (oid := 2) (idx := dstIdx) (b := Pure.h2Tag key) ho2 rfl
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]; rw [htag_b])
          hnew_nw (by omega) hWs fun hOrigA hWsA => ?_
        dsimp only [WorldState.withMem]
        let stA := w.mem.writeOrigin 2 ((w.mem.bytes 2).set dstIdx (Pure.h2Tag key))
        have ho2A : stA.origins[2]? = some (some ⟨.mut, ⟨newCtrl, 2 ^ newK + 8⟩⟩) := by rw [hOrigA, hOrig]; rfl
        rr_steps
        refine rr_store_ctrl8 (oid := 2) (idx := Pure.mirrorWriteOffset (2 ^ newK) dstIdx) (b := Pure.h2Tag key)
          ho2A (rr_mirror_write_addr_eq newCtrl hnewK_30)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]; rw [htag_b])
          hnew_nw hmir_lt hWsA fun hOrigB hWsB => ?_
        dsimp only [WorldState.withMem]
        let stB := stA.writeOrigin 2 ((stA.bytes 2).set (Pure.mirrorWriteOffset (2 ^ newK) dstIdx) (Pure.h2Tag key))
        have hOrigB_full : stB.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨oldCtrl, 2 ^ k0 + 8⟩⟩,
            some ⟨.mut, ⟨newCtrl, 2 ^ newK + 8⟩⟩] := hOrigB.trans (hOrigA.trans hOrig)
        have hB0_B : stB.bytes 0 = rawMapHdrBytes h := by dsimp only [stB, stA]; rw [← hB0]; v4_frame
        have hB1_B : stB.bytes 1 = ctrlBytesOf k0 entries := by dsimp only [stB, stA]; rw [← hB1]; v4_frame
        have hB2_B : stB.bytes 2 = ctrlBytesOf newK (accEntries.set dstIdx (.full key val)) := by
          dsimp only [stB, stA, MemState.writeOrigin]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [hB2]; exact hmir_acc'.symm
        rr_steps
        -- Load 16B `(key, val)` from `oldSlab` in `w.user` via `rr_load_user_slab`!
        rw [hUser]
        refine rr_load_user_slab (s := oldSlab) (off := 16 * (entries.length - 1 - srcIdx))
          (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, Val.as64]; rw [hSrcSub]; exact hSrcAddr.symm)
          (by rw [hOldSlab.2.1]; change _ + 16 ≤ _; omega) ?_
        rw [hSrcAddr, flatSlab_readBucket_16 hOldSlab (by rw [List.getElem?_eq_getElem hlt_src, hent_src])]
        rr_steps
        -- Store 16B `(key, val)` into `TableBucketsOwn newCtrl accEntries` (in `w.user`) via `wpOps_store_uninit_erased`
        have hDstSub : (newCtrl - (BitVec.ofNat 64 dstIdx <<< 4)) + 0xfffffffffffffff0#64 =
            bucketSlotAddr newCtrl dstIdx := rr_slot_addr_sub_eq newCtrl (by omega)
        have hfoc_dst := tableBucketsOwn_focus newCtrl accEntries (idx := dstIdx) (by omega)
        have hunf_dst := tableBucketsOwn_unfocus newCtrl accEntries (idx := dstIdx) (by omega) (.full key val)
        dsimp only [BucketSlotOwn] at hunf_dst
        rw [interpWorld_atom_eq, sepPropState_interp]
        dsimp only
        rw [hfoc_dst, hdst_empty]
        dsimp only [BucketSlotOwn]
        refine Entails.trans
          (Q := ptsToUninit (bucketSlotAddr newCtrl dstIdx) 16 ∗
            (interp (L := rrAtomIpm) stB ∗
              ((TableBucketsHole newCtrl accEntries dstIdx accEntries.length ∗ Uconst) ∗
                oldSlab.interp (L := rrAtomIpm)) ∗ F))
          (by sep_perm) ?_
        refine wpOps_store_uninit_erased (A := arm64V4Arch) (w := .w128) (a := bucketSlotAddr newCtrl dstIdx) ?_ ?_
        · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]
          exact hDstSub
        change (ptsTo _ .full _ ∗ _) ⊢ _
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        rw [rr_val_encodeLE_w128_pair]
        let accEntries' := accEntries.set dstIdx (.full key val)
        let wB : WorldState SepProp :=
          ⟨stB, (TableBucketsOwn newCtrl accEntries' ∗ Uconst) ∗ oldSlab.interp (L := rrAtomIpm)⟩
        refine Entails.trans (Q := interpWorld (L := rrAtomIpm) sepPropState wB ∗ F)
          (by rw [interpWorld_atom_eq, sepPropState_interp]; dsimp only [wB, accEntries']; rw [← hunf_dst]; sep_perm) ?_
        rr_steps
        have hsub1 : BitVec.ofNat 64 (remItems' + 1) - 1#64 = BitVec.ofNat 64 remItems' := by
          apply BitVec.eq_of_toNat_eq
          have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (remItems' + 1) := by
            rw [BitVec.le_def, BitVec.toNat_ofNat]; change 1 ≤ (remItems' + 1) % 2 ^ 64; omega
          rw [BitVec.toNat_sub_of_le hle1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [hsub1, Pure.clearLowest_expandHighBitMask]
        by_cases hrem0 : remItems' = 0
        · subst hrem0
          obtain ⟨hswissF, hrefF⟩ := hstep_post.1 rfl
          rr_condBr
          · intro hne; exfalso; simp at hne
          · intro _
            rr_enter rr_l2_blk40
            rr_br
            exact hExit 46 _ wB (by simp) (Or.inr ⟨by simp, rfl, rfl, accEntries', hlen_acc', hdel0_acc',
              hswissF, hrefF, ⟨hOrigB_full, hB0_B, hB2_B, hWsB, rfl⟩, hB1_B⟩)
        · have hinv_next :
              ResizeScanInv k0 newK entries mapM base' ((m8' - 1#8) &&& m8') remItems'
                accEntries' (Pure.assocInsert key val mAcc) := by
            have h := hstep_post.2 (by omega); rwa [Nat.add_sub_cancel] at h
          have hne_bv : BitVec.ofNat 64 (remItems' + 1) ≠ 1#64 := fun hz => by
            have hnat := congrArg BitVec.toNat hz
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
            change remItems' + 1 = 1 at hnat; omega
          rr_condBr
          · intro _
            refine hExit 35 _ wB (by simp) (Or.inl ⟨rfl,
              ⟨remItems', base', (m8' - 1#8) &&& m8', accEntries', Pure.assocInsert key val mAcc,
                hinv_next, rfl, ⟨hOrigB_full, hB0_B, hB2_B, hWsB, rfl⟩, hB1_B⟩, ?_⟩)
            dsimp only [rzBlk35Args, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, Val.as64]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          · intro hfalse; exfalso; exact hne_bv (bne_eq_false_iff_eq.mp hfalse)
    -- Step Block 37: read `key` from `oldSlab` in `w.user`, hash, probe `newCtrl + h1Pos` in Origin 2
    rr_enter rr_l2_blk37
    rr_steps
    have hW_eq : w = ⟨w.mem, (TableBucketsOwn newCtrl accEntries ∗ Uconst) ∗ oldSlab.interp (L := rrAtomIpm)⟩ := by
      cases w; simp at hUser; simp [hUser]
    rw [hW_eq]
    refine rr_load_user_slab (s := oldSlab) (off := 16 * (entries.length - 1 - srcIdx))
      (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some, Val.as64]; rw [hsrc_bv, hSrcSub]; exact hSrcAddr.symm)
      (by rw [hOldSlab.2.1]; change _ + 8 ≤ _; omega) ?_
    rw [hSrcAddr, flatSlab_readBucket_key hOldSlab (by rw [List.getElem?_eq_getElem hlt_src, hent_src]), ← hW_eq]
    rr_steps
    have hh1_bv :
        ((key * Pure.FX_SEED) ^^^ ((key * Pure.FX_SEED) >>> 32)) &&&
          BitVec.ofNat 64 (2 ^ newK - 1) = BitVec.ofNat 64 h1Pos :=
      rr_and_mask_eq (Pure.fxHash key) hnewK_30
    refine rr_load_ctrl64 (oid := 2) (off := h1Pos) ho2 rfl (congrArg (newCtrl + ·) hh1_bv) hnew_nw (by omega) hWs ?_
    rw [hB2]
    rr_steps
    rw [rr_v4_cmlt_mirrorCtrlBytes_eq hnewK_2 hlen_acc hh1_lt, hh1_bv, hsrc_bv]
    cases hts : tgtStep with
    | zero =>
      have hpos0 : h1Pos = tgtPos := by dsimp only [h1Pos, hash, tgtPos]; rw [hts, Pure.probeGroupPos_zero]
      have hm8_0 : rrGroupSpecialMask accEntries h1Pos = tgtM8 := by dsimp only [tgtM8]; rw [hpos0]
      have hexp_ne : Pure.expandByteMask (rrGroupSpecialMask accEntries h1Pos) ≠ 0#64 := by
        rw [hm8_0]; intro hz; exact htgtM8_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
      rr_condBr
      · intro hz; exfalso; exact hexp_ne (eq_of_beq hz)
      · intro _
        rw [hm8_0, hpos0]; exact hBlk38 _ rfl
    | succ remSteps =>
      have hm8_0 : rrGroupSpecialMask accEntries h1Pos = 0#8 := by
        apply BitVec.eq_of_getLsbD_eq; intro l hl
        unfold rrGroupSpecialMask
        rw [Pure.packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
        have h0 : h1Pos = Pure.probeGroupPos hash (2 ^ newK) 0 := (Pure.probeGroupPos_zero _ _).symm
        rw [h0, htgt_prev 0 l (by omega) hl]
      have hexp0 : Pure.expandByteMask (rrGroupSpecialMask accEntries h1Pos) = 0#64 := by
        rw [hm8_0]; rfl
      rr_condBr
      · intro _
        rr_enter rr_l2_blk41
        rr_steps
        rr_br
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * (0 + 1)) from rfl]
        refine resize_dst_probe_loop_region w mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv
          newCtrl newFcBv (BitVec.ofNat 64 (2 ^ newK - 1)) (Pure.expandHighBitMask m8')
          (oldCtrl - (BitVec.ofNat 64 srcIdx <<< 4)) key base' (remItems' + 1) newK tgtStep
          accEntries hnewK_3 hnewK_30 hlen_acc rfl hnew_nw ho2 hB2 hWs htgt_lt htgt_some htgt_prev
          _ w F ⟨rfl, 0, by omega, by simp [rzBlk42Args, h1Pos, hash, Pure.probeGroupPos_zero]⟩
          fun b a' w' _ ⟨hw', hb38, ha38⟩ => by subst hw'; subst hb38; exact hBlk38 a' ha38
      · intro hfalse; exfalso; rw [hexp0] at hfalse; simp at hfalse
  -- Step Block 35: if `mask64 ≠ 0` → Block 37, else → Block 36 (`resize_advance_loop_region`)
  rr_enter rr_l2_blk35
  rr_steps
  by_cases hm8_0 : m8 = 0#8
  · subst hm8_0
    rr_condBr
    · intro hne; exfalso; simp [Pure.expandHighBitMask] at hne
    · intro _
      have hbase_lt : base < 2 ^ k0 := hinv.2.2.2.2.2.2.2.2.1
      refine resize_advance_loop_region w mapPtr itemsBv oldCtrl oldMaskBv oldBucketsBv
        newCtrl newFcBv (BitVec.ofNat 64 (2 ^ newK - 1)) k0 newK (remItems' + 1) entries mapM
        accEntries mAcc hk2 hk29 hlen0 hold_nw ho1 hB1 hWs
        _ w F ⟨rfl, base, hbase_lt, hinv, rfl⟩
        fun b a' w' _ ⟨hw', hb37, base', m8', hm8_ne, hinv', ha37⟩ => by
          subst hw'; subst hb37; subst ha37; exact hBlk37 base' m8' hm8_ne hinv'
  · have hexp_ne : Pure.expandHighBitMask m8 ≠ 0#64 := fun hz =>
      hm8_0 ((Pure.expandHighBitMask_eq_zero_iff m8).mp hz)
    rr_condBr
    · intro _; exact hBlk37 base m8 hm8_0 hinv
    · intro hfalse; exfalso; exact hexp_ne (bne_eq_false_iff_eq.mp hfalse)

/-! ## 5. Public Entry Theorem (`resize_entry_region`, Block 30) -/

/-- Full Shallow `resize` branch starting at Block 30 over 2-origin `w0`: allocates new `2^newK`-bucket
    table, clears control bytes via `memset`, promotes `newCtrl` into Origin 2 via `interp_mmap_origin`,
    migrates items via `resize_copy_loop_region` if `mapM.length > 0`, updates `mapPtr`, and frees old table
    via `world_free_absorb` + `rust_dealloc`. -/
theorem resize_entry_region {pool : Nat → Nat → Nat → Bool → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr x3Bv : BitVec 64) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (mapM : CliMap)
    (newK netBudget liveUsed : Nat) (sc : Bool)
    (oldO : Origin) (oldSlabOpt : Option FlatSlab)
    (hnewK_2 : 2 ≤ newK) (hnewK_30 : newK ≤ 30)
    (hnewK_rel : (entries = [] ∧ newK = 2) ∨
      (∃ k0, 2 ≤ k0 ∧ k0 ≤ 29 ∧ entries.length = 2 ^ k0 ∧ newK = k0 + 1))
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hinv_old : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hbud_old : liveTableCost entries ≤ liveUsed)
    (hbud_fit : liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)) ≤ netBudget)
    (hOldState :
      (entries = [] ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
        oldO = ⟨.immut .discarded, ⟨h.ctrl, 8⟩⟩ ∧ oldSlabOpt = none) ∨
      (∃ (k0 : Nat) (oldSlab : FlatSlab),
        2 ≤ k0 ∧ k0 ≤ 29 ∧ entries.length = 2 ^ k0 ∧
        h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) ≠ 0#64 ∧
        h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤ 2 ^ 64 ∧
        oldO = ⟨.mut, ⟨h.ctrl, 2 ^ k0 + 8⟩⟩ ∧
        oldSlabOpt = some oldSlab ∧
        FlatSlabMatchesEntries h.ctrl entries oldSlab))
    (hpost : rrPost pool block mapPtr entries mapM netBudget liveUsed sc ⊢
      post [.int .w64 0xffffffffffffffff#64])
    (w0 : WorldState SepProp) (F : SepProp)
    (hOrig0 : w0.mem.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some oldO])
    (hB0 : w0.mem.bytes 0 = rawMapHdrBytes h)
    (hB1 : ∀ k0, entries.length = 2 ^ k0 → w0.mem.bytes 1 = ctrlBytesOf k0 entries)
    (hWs0 : w0.mem.WellSized)
    (hUser0 : w0.user =
      match oldSlabOpt with
      | none => pool netBudget liveUsed (liveTableCount entries) sc
      | some oldSlab =>
          (block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (Pure.tableAllocBytes entries.length) ∗
            pool netBudget liveUsed (liveTableCount entries) sc) ∗
          oldSlab.interp (L := rrAtomIpm)) :
    let oldBuckets := if entries = [] then 1#64 else BitVec.ofNat 64 entries.length
    (interpWorld (L := rrAtomIpm) sepPropState w0 ∗ F) ⊢
      rrWpBlock (rrEnvCtx pool block) ab post tailPost onExit 30
        (rzBlk30Args mapPtr x3Bv (BitVec.ofNat 64 mapM.length) h.bucketMask oldBuckets
          (BitVec.ofNat 64 (2 ^ newK))) := by
  intro oldBuckets
  have ⟨hnb4, hnb30⟩ := pow2_bounds_of_inv hnewK_2 hnewK_30
  let buckets := 2 ^ newK
  let bBv := BitVec.ofNat 64 buckets
  let req := Pure.tableAllocBytes buckets
  have hb_nat : bBv.toNat = buckets := by
    dsimp only [bBv, buckets]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hlsl4_nat : (bBv <<< 4).toNat = 16 * buckets := by
    rw [BitVec.toNat_shiftLeft, hb_nat, Nat.shiftLeft_eq]
    change (buckets * 16) % 2 ^ 64 = 16 * buckets; omega
  have hadd8_nat : (bBv + 8#64).toNat = buckets + 8 := by
    rw [BitVec.toNat_add, hb_nat]; change (buckets + 8) % 2 ^ 64 = buckets + 8; omega
  have hreq_nat : ((bBv + 8#64) + (bBv <<< 4)).toNat = req := by
    rw [BitVec.toNat_add, hadd8_nat, hlsl4_nat]
    dsimp only [req]; unfold Pure.tableAllocBytes
    change (buckets + 8 + 16 * buckets) % 2 ^ 64 = 17 * buckets + 8; omega
  have hlive_lt2 : liveTableCount entries < 2 := by unfold liveTableCount; split <;> omega
  have hOldFin :
      (entries = [] ∧ h.bucketMask = 0#64 ∧ oldO = ⟨.immut .discarded, ⟨h.ctrl, 8⟩⟩ ∧ oldSlabOpt = none) ∨
      (∃ (k0 : Nat) (oldSlab : FlatSlab),
        2 ≤ k0 ∧ k0 ≤ 29 ∧ entries.length = 2 ^ k0 ∧
        h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) ≠ 0#64 ∧
        h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤ 2 ^ 64 ∧
        oldO = ⟨.mut, ⟨h.ctrl, 2 ^ k0 + 8⟩⟩ ∧
        oldSlabOpt = some oldSlab ∧
        oldSlab.base = h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) ∧
        oldSlab.len = 16 * 2 ^ k0) := by
    rcases hOldState with ⟨rfl, hm0, _, _, rfl, rfl⟩ |
      ⟨k0, oldSlab, hk0_2, hk0_29, hlen0, hm, hne, hct, hu, rfl, rfl, hM⟩
    · exact Or.inl ⟨rfl, hm0, rfl, rfl⟩
    · exact Or.inr ⟨k0, oldSlab, hk0_2, hk0_29, hlen0, hm, hne, hct, hu, rfl, rfl,
        by rw [hM.1, hlen0], by rw [hM.2.1, hlen0]⟩
  -- Block 30: compute `req`, overflow check → Block 45 unreachable
  rr_enter rr_l2_blk30
  rr_steps
  rr_condBr
  · intro hovf; exfalso
    have hge : 2 ^ 64 ≤ (bBv + 8#64).toNat + (bBv <<< 4).toNat := of_decide_eq_true hovf
    rw [hadd8_nat, hlsl4_nat] at hge; omega
  · -- Block 31: `req > 0x7ffffffffffffff8` → Block 45 unreachable
    intro _
    rr_enter rr_l2_blk31
    rr_steps
    rr_condBr
    · intro hhi; exfalso
      have hgt : (0x7ffffffffffffff8#64 : BitVec 64).toNat < ((bBv + 8#64) + (bBv <<< 4)).toNat := by
        rw [BitVec.ult, decide_eq_true_eq] at hhi; exact hhi
      rw [hreq_nat] at hgt; dsimp only [req, Pure.tableAllocBytes] at hgt
      simp only [BitVec.toNat_ofNat] at hgt; omega
    · -- Block 32: `rust_no_alloc_shim` (`sym=0, cc=1`) + `rust_alloc` (`sym=1, cc=2`)
      intro _
      rr_enter rr_l2_blk32
      rr_steps
      have hnoalloc_call : arm64V4Arch.hasCall (rrEnvCtx pool block) 0 1 rrNoAllocShimV4Spec :=
        Or.inl ⟨rfl, rfl, rfl⟩
      refine wpOps_call_void_erased hnoalloc_call
        (F := interpWorld (L := rrAtomIpm) sepPropState w0 ∗ F) (postBody := emp)
        (by
          change _ ⊢ (⌜[] = []⌝ ∗ (interpWorld (L := rrAtomIpm) sepPropState w0 ∗ F))
          exact pure_sepConj_intro_left rfl Entails.rfl)
        (by change ⌜[] = []⌝ ⊢ emp; exact affine_elim _)
        (fun r rs => by dsimp only [rrNoAllocShimV4Spec]; exact pure_elim fun h => nomatch h) ?_
      change (emp ∗ _) ⊢ _
      rw [emp_sepConj]
      rr_steps
      -- Split `pool` out of `w0.user` for `rust_alloc`
      let Uother : SepProp :=
        match oldSlabOpt with
        | none => emp
        | some oldSlab =>
            block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (Pure.tableAllocBytes entries.length) ∗
              oldSlab.interp (L := rrAtomIpm)
      have hUserSplit : w0.user = (pool netBudget liveUsed (liveTableCount entries) sc ∗ Uother) := by
        rw [hUser0]; cases oldSlabOpt <;> dsimp only [Uother]
        · exact (sepConj_emp _).symm
        · exact Entails.antisymm (by sep_perm) (by sep_perm)
      have halloc_call :
          arm64V4Arch.hasCall (rrEnvCtx pool block) 1 2
            (rrAllocTableV4Spec pool block netBudget liveUsed (liveTableCount entries) sc) :=
        Or.inr (Or.inl ⟨rfl, rfl, netBudget, liveUsed, liveTableCount entries, sc, rfl⟩)
      refine wpOps_call_ret64_erased halloc_call
        (F := interp (L := rrAtomIpm) w0.mem ∗ Uother ∗ F)
        (postBody := fun newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + req ≤ USER_VA_LIMIT ∧ newPtr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit newPtr req ∗ block newPtr req ∗
          pool netBudget (liveUsed + Pure.tableAllocCost req) (liveTableCount entries + 1) sc)
        ?_
        (fun newPtr => by
          simp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, rrAllocTableV4Spec, BitVec.zero_or]
          rw [hreq_nat]; exact Entails.refl _)
        (fun rets hNe => by
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, rrAllocTableV4Spec]
          split
          · exact False.elim (hNe _ rfl)
          · exact Entails.refl _) ?_
      · simp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, rrAllocTableV4Spec, BitVec.zero_or]
        rw [interpWorld_atom_eq, sepPropState_interp, hUserSplit]
        refine Entails.trans
          (Q := pool netBudget liveUsed (liveTableCount entries) sc ∗
            (interp (L := rrAtomIpm) w0.mem ∗ Uother ∗ F))
          (by sep_perm) ?_
        refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl)
        rw [hreq_nat]
        exact ⟨⟨newK, hnewK_2, hnewK_30, rfl⟩, by decide, hlive_lt2, hbud_fit⟩
      · intro newPtr
        change ((⌜_⌝ ∗ _) ∗ _) ⊢ _
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hnew_ne, hnew_al, hnew_uva, hnew_u64⟩ => ?_
        rr_steps
        rr_condBr
        · intro hcbz; exfalso; exact hnew_ne (eq_of_beq hcbz)
        · -- Block 33: split `ptsToUninit newPtr req`, `memset(newCtrl, 0xff, buckets + 8)`, load `oldCtrl` from Origin 0,
          -- promote `newCtrl` into **Origin 2** via `interp_mmap_origin` + `wellSized_mmap_origin`!
          intro _
          rr_enter rr_l2_blk33
          rr_steps
          let newCtrl := newPtr + BitVec.ofNat 64 (16 * buckets)
          let newMask := BitVec.ofNat 64 (buckets - 1)
          let newFc := BitVec.ofNat 64 (Pure.fullCapacity buckets)
          have hlsl4_eq : (bBv <<< 4) = BitVec.ofNat 64 (16 * buckets) := by
            apply BitVec.eq_of_toNat_eq
            rw [hlsl4_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hnew_ctrl_nat : newCtrl.toNat = newPtr.toNat + 16 * buckets := by
            dsimp only [newCtrl, buckets, req, Pure.tableAllocBytes] at hnew_u64 ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hnew_ctrl_bnd : newCtrl.toNat + (buckets + 8) ≤ 2 ^ 64 := by
            dsimp only [buckets, req, Pure.tableAllocBytes] at hnew_u64 ⊢
            rw [hnew_ctrl_nat]; omega
          rw [split_fresh_table_uninit newPtr buckets hnew_u64]
          have hmemset_call : arm64V4Arch.hasCall (rrEnvCtx pool block) 2 3 rrMemsetUninitV4Spec :=
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          let initNewEntries := List.replicate buckets Pure.BucketEntry.empty
          let initNewCtrlBs := List.replicate (buckets + 8) Pure.TAG_EMPTY
          have hff8 : BitVec.truncate 8 (0xff#64 : BitVec 64) = Pure.TAG_EMPTY := rfl
          refine wpOps_call_ret64_erased hmemset_call
            (F := TableBucketsOwn newCtrl initNewEntries ∗ block newPtr req ∗
              pool netBudget (liveUsed + Pure.tableAllocCost req) (liveTableCount entries + 1) sc ∗
              interp (L := rrAtomIpm) w0.mem ∗ Uother ∗ F)
            (postBody := fun _ => ptsTo newCtrl .full initNewCtrlBs)
            ?_
            (fun rv => by
              simp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, rrMemsetUninitV4Spec, BitVec.zero_or]
              dsimp only [bBv, buckets] at hlsl4_eq hadd8_nat
              rw [hlsl4_eq, hadd8_nat, hff8]
              exact sepConj_elim_left _ _)
            (fun rets hNe => by
              dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, rrMemsetUninitV4Spec]
              split
              · exact False.elim (hNe _ rfl)
              · exact Entails.refl _) ?_
          · simp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, rrMemsetUninitV4Spec, BitVec.zero_or]
            dsimp only [bBv, buckets] at hlsl4_eq hadd8_nat
            rw [hlsl4_eq, hadd8_nat]
            refine Entails.trans (Q := ptsToUninit newCtrl (buckets + 8) ∗ _) (by sep_perm) ?_
            exact sepConj_mono_left _ (pure_sepConj_intro_left hnew_ctrl_bnd Entails.rfl)
          · intro rv
            change (ptsTo newCtrl .full initNewCtrlBs ∗ _) ⊢ _
            -- Promote `newCtrl` into `w0.mem` as **Origin 2** via `interp_mmap_origin` + `wellSized_mmap_origin`!
            have hmir_rep : initNewCtrlBs = ctrlBytesOf newK initNewEntries := by
              dsimp only [initNewCtrlBs, initNewEntries, ctrlBytesOf, buckets]
              have hm := replicate_tagEmpty_eq_mirrorCtrlBytes hnewK_2
              rwa [List.length_replicate] at hm
            have hlen_initBs : initNewCtrlBs.length = 2 ^ newK + 8 := by simp [initNewCtrlBs, buckets]
            let st1 := (w0.mem.alloc ⟨.mut, ⟨newCtrl, 2 ^ newK + 8⟩⟩ initNewCtrlBs).1
            have hws1 : st1.WellSized := by
              have hw := wellSized_mmap_origin hWs0 .mut newCtrl initNewCtrlBs
              simpa [st1, hlen_initBs] using hw
            have hOrig1 : st1.origins =
                [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some oldO, some ⟨.mut, ⟨newCtrl, 2 ^ newK + 8⟩⟩] := by
              dsimp only [st1, MemState.alloc]; rw [hOrig0]; rfl
            have hB0_1 : st1.bytes 0 = rawMapHdrBytes h := by
              dsimp only [st1, MemState.alloc]; rw [hOrig0]; exact hB0
            have hB1_1 : ∀ k0, entries.length = 2 ^ k0 → st1.bytes 1 = ctrlBytesOf k0 entries := fun k0 hlen0 => by
              dsimp only [st1, MemState.alloc]; rw [hOrig0]; exact hB1 k0 hlen0
            have hB2_1 : st1.bytes 2 = ctrlBytesOf newK initNewEntries := by
              dsimp only [st1, MemState.alloc]; rw [hOrig0]; simp [hmir_rep]
            have hcost_any : ∀ e : List Pure.BucketEntry, e.length = 2 ^ newK →
                liveTableCost e = Pure.tableAllocCost req := fun e hle => by
              have hne : e ≠ [] := fun hn => by rw [hn] at hle; simp at hle; omega
              simp [liveTableCost, hne, hle, req, buckets]
            have hrep_len : initNewEntries.length = 2 ^ newK := List.length_replicate
            let Ucore1 := TableBucketsOwn newCtrl initNewEntries ∗ block newPtr req ∗
              pool netBudget (liveUsed + Pure.tableAllocCost req) (liveTableCount entries + 1) sc
            let U1 := match oldSlabOpt with
              | none => Ucore1
              | some oldSlab =>
                  (block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (Pure.tableAllocBytes entries.length) ∗
                    Ucore1) ∗ oldSlab.interp (L := rrAtomIpm)
            let w1 : WorldState SepProp := ⟨st1, U1⟩
            refine Entails.trans (Q := interpWorld (L := rrAtomIpm) sepPropState w1 ∗ F) ?_ ?_
            · rw [interpWorld_atom_eq, sepPropState_interp]
              have hMmap : (interp (L := rrAtomIpm) w0.mem ∗ ptsTo newCtrl .full initNewCtrlBs) ⊢
                  interp (L := rrAtomIpm) st1 := by
                have hM := interp_mmap_origin (L := rrAtomIpm) w0.mem .mut newCtrl initNewCtrlBs
                rw [hlen_initBs] at hM; exact hM
              refine Entails.trans
                (Q := (interp (L := rrAtomIpm) w0.mem ∗ ptsTo newCtrl .full initNewCtrlBs) ∗ (U1 ∗ F))
                ?_ (Entails.trans (sepConj_mono_left _ hMmap) (by dsimp only [w1]; sep_perm))
              cases oldSlabOpt <;> dsimp only [U1, Ucore1, Uother] <;> sep_perm
            -- Load `oldCtrl = *(mapPtr)` from Origin 0!
            have ho0_1 : st1.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩) := by rw [hOrig1]; rfl
            refine rr_load_hdr64 (w := w1) (off := 0) (v := h.ctrl) ho0_1
              (by simp [envGet, Val.as64, BitVec.zero_or]) hmap_bnd (by omega) hws1
              (by dsimp only [w1, MemState.readSlice]; rw [hB0_1, rawMapHdrBytes_take_0, val_decodeLE_w64]) ?_
            rr_steps
            have hsub1_eq : bBv - 1#64 = newMask := by
              apply BitVec.eq_of_toNat_eq
              have h1 : (1#64 : BitVec 64) ≤ bBv := by rw [BitVec.le_def, hb_nat]; change 1 ≤ buckets; omega
              dsimp only [newMask]
              rw [BitVec.toNat_sub_of_le h1, hb_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hfc_eq :
                (if (BitVec.ofNat 64 (2 ^ newK)).ult 9#64 = true then BitVec.ofNat 64 (2 ^ newK) - 1#64
                 else ((BitVec.ofNat 64 (2 ^ newK) >>> 3) <<< 3) - (BitVec.ofNat 64 (2 ^ newK) >>> 3)) = newFc := by
              have hfc := hw_fullCapacity_pow2 hnewK_2 hnewK_30
              have hult : (BitVec.ofNat 64 (2 ^ newK)).ult 9#64 =
                  ConditionHolds .CC (subPState (BitVec.ofNat 64 (2 ^ newK)) 9#64) :=
                Bool.eq_iff_iff.mpr (by simp [BitVec.ult_iff_lt])
              dsimp only [newFc, buckets]; rw [hult]; exact hfc
            dsimp only [bBv, buckets] at hlsl4_eq hsub1_eq
            rw [hlsl4_eq, hfc_eq, hsub1_eq]
            by_cases hm0 : mapM.length = 0
            · -- `mapM.length = 0`: jump directly to Block 46 (`resize_finish_region`)!
              have hmap_nil : mapM = [] := List.eq_nil_of_length_eq_zero hm0
              have hrep_del0 : initNewEntries.countP Pure.BucketEntry.isDeleted = 0 := by
                dsimp only [initNewEntries]; rw [List.countP_replicate]; rfl
              have hinv_rep : Pure.SwissTableInv initNewEntries
                  (Pure.fullCapacity (2 ^ newK) - mapM.length) mapM.length := by
                rw [hm0, Nat.sub_zero]; exact swissTableInv_replicate_empty hnewK_2 hnewK_30
              have href_rep : Pure.RefinesAssocMap initNewEntries mapM := by
                rw [hmap_nil]; exact refinesAssocMap_replicate_empty buckets
              have hfc_pos : 0 < Pure.fullCapacity (2 ^ newK) := by
                unfold Pure.fullCapacity; split <;> (try split) <;> omega
              rr_condBr
              · intro _
                rw [BitVec.zero_or, BitVec.zero_or]
                exact resize_finish_region mapPtr newPtr h entries initNewEntries mapM
                  newK netBudget liveUsed sc oldO oldSlabOpt hnewK_2 hnewK_30 hrep_len hrep_del0
                  hmap_ne hmap_al hmap_bnd hnew_ne hnew_al hnew_uva hnew_u64 hinv_old href_old
                  hinv_rep href_rep (by omega) hbud_old
                  (by rw [hcost_any _ hrep_len]; exact hbud_fit) hOldFin hpost w1 F
                  (by
                    refine ⟨hOrig1, hB0_1, hB2_1, hws1, ?_⟩
                    cases oldSlabOpt <;> dsimp only [w1, U1, Ucore1, req, buckets] <;>
                      rw [hcost_any _ hrep_len])
              · intro hfalse; exfalso; rw [hm0] at hfalse; simp at hfalse
            · -- `mapM.length > 0`: Block 34 → `resize_copy_loop_region` → `resize_finish_region`!
              rcases hOldState with ⟨rfl, _, _, hi0, _, _⟩ |
                ⟨k0, oldSlab, hk0_2, hk0_29, hlen0, hmask_eq, hop_ne, hoctrl_nat, hop_u64, rfl, rfl, hOldSlab⟩
              · exfalso
                have hitems0 : mapM.length = h.items.toNat :=
                  (Pure.SwissTableInv_items_eq_length hinv_old href_old).symm
                rw [hi0] at hitems0; exact hm0 (hitems0.trans rfl)
              have hnewK_eq : newK = k0 + 1 := by
                rcases hnewK_rel with ⟨hnil, _⟩ | ⟨k0', _, _, hlen', heq⟩
                · rw [hnil] at hlen0; simp at hlen0; have := Nat.two_pow_pos k0; omega
                · rw [hlen0] at hlen'
                  have hk_eq : k0 = k0' := by
                    by_cases hlt : k0 < k0'
                    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt; omega
                    · by_cases hgt : k0' < k0
                      · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt; omega
                      · omega
                  omega
              have ⟨hob4, hob30⟩ := pow2_bounds_of_inv hk0_2 (by omega)
              have hitems_lt : mapM.length < 2 ^ 64 := by
                have := Pure.SwissTableInv_items_eq_length hinv_old href_old
                have := h.items.isLt; omega
              have hmlen_ne : BitVec.ofNat 64 mapM.length ≠ 0#64 := fun hz => by
                have hnat := congrArg BitVec.toNat hz
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hitems_lt] at hnat
                change mapM.length = 0 at hnat; omega
              have hold_nat : 16 * 2 ^ k0 ≤ h.ctrl.toNat := by omega
              have hold_nw : h.ctrl.toNat + (2 ^ k0 + 8) ≤ 2 ^ 64 := by
                unfold Pure.tableAllocBytes at hop_u64; omega
              rr_condBr
              · intro hz; exfalso; exact hmlen_ne (eq_of_beq hz)
              · intro _
                rw [BitVec.zero_or]
                have ho1_1 : st1.origins[1]? = some (some ⟨.mut, ⟨h.ctrl, 2 ^ k0 + 8⟩⟩) := by rw [hOrig1]; rfl
                rr_enter rr_l2_blk34
                refine rr_load_ctrl64 (oid := 1) (off := 0) ho1_1 rfl (by simp [envGet, Val.as64])
                  hold_nw (by omega) hws1 ?_
                rw [hB1_1 k0 hlen0]
                rr_steps
                rr_br
                rw [rr_fxSeed_insertBits_eq, rr_v4_cmge_mirrorCtrlBytes_eq hk0_2 hlen0 (by omega),
                    BitVec.zero_or, BitVec.zero_or]
                have hscan0 : ResizeScanInv k0 newK entries mapM 0 (rrGroupFullMask entries 0)
                    mapM.length initNewEntries [] := by
                  subst hnewK_eq
                  exact ResizeScanInv_of_init hk0_2 hk0_29 hlen0 hinv_old href_old (by omega)
                have hmlen_lt_new : mapM.length < Pure.fullCapacity (2 ^ newK) := by
                  have hfc_gt := fullCapacity_double_gt hk0_2 hk0_29
                  have hle_fc : mapM.length ≤ Pure.fullCapacity (2 ^ k0) := hscan0.2.2.2.2.2.2.1
                  subst hnewK_eq; omega
                let Uconst := block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (Pure.tableAllocBytes entries.length) ∗
                  block newPtr req ∗
                  pool netBudget (liveUsed + Pure.tableAllocCost req) (liveTableCount entries + 1) sc
                have hU1_eq : w1.user = ((TableBucketsOwn newCtrl initNewEntries ∗ Uconst) ∗ oldSlab.interp (L := rrAtomIpm)) := by
                  dsimp only [w1, U1, Ucore1, Uconst]
                  exact Entails.antisymm (by sep_perm) (by sep_perm)
                refine resize_copy_loop_region mapPtr (BitVec.ofNat 64 mapM.length) h.ctrl h.bucketMask
                  oldBuckets newCtrl newFc h k0 newK entries mapM oldSlab Uconst
                  hk0_2 hk0_29 hnewK_eq hlen0 hOldSlab hold_nat hold_nw hnew_ctrl_bnd
                  _ w1 F
                  ⟨mapM.length, 0, rrGroupFullMask entries 0, initNewEntries, [], hscan0,
                    by simp [rzBlk35Args, newCtrl, newMask, buckets],
                    ⟨hOrig1, hB0_1, hB2_1, hws1, hU1_eq⟩, hB1_1 k0 hlen0⟩
                  fun b a' wF _ ⟨hb46, ha46, accF, hlenF, hdel0F, hinvF, hrefF, hWOkF, _⟩ => ?_
                subst hb46; subst ha46
                exact resize_finish_region mapPtr newPtr h entries accF mapM
                  newK netBudget liveUsed sc ⟨.mut, ⟨h.ctrl, 2 ^ k0 + 8⟩⟩ (some oldSlab)
                  hnewK_2 hnewK_30 hlenF hdel0F
                  hmap_ne hmap_al hmap_bnd hnew_ne hnew_al hnew_uva hnew_u64 hinv_old href_old
                  hinvF hrefF hmlen_lt_new hbud_old
                  (by rw [hcost_any accF hlenF]; exact hbud_fit) hOldFin hpost wF F
                  ⟨hWOkF.1, hWOkF.2.1, hWOkF.2.2.1, hWOkF.2.2.2.1, by
                    rw [hWOkF.2.2.2.2, hcost_any accF hlenF]
                    dsimp only [Uconst, req, buckets]
                    exact Entails.antisymm (by sep_perm) (by sep_perm)⟩

end CaseStudies.Hashbrown.Proofs.V4

end

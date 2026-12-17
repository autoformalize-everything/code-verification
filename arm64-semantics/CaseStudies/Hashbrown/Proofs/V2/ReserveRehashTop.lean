/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V2.ReserveRehash
public import CaseStudies.Hashbrown.Proofs.MapSpecs
import ProofLib.VDec.V2
import CaseStudies.Hashbrown.Generated.ReserveRehashDecomp
import CaseStudies.Hashbrown.Proofs.V2.ReserveRehashV2Base
import CaseStudies.Hashbrown.Proofs.V2.ReserveRehashInPlace
import CaseStudies.Hashbrown.Proofs.V2.ReserveRehashResize

/-!
# VDec V2 Machine-Code Proof of `RawTable::reserve_rehash` (`CaseStudies.Hashbrown.Proofs.ReserveRehashTop`)

Verifies `reserveRehashAtom` (`RawTable::reserve_rehash(mapPtr, 1, _, 1)`, 284 insns, 51 blocks)
directly over `ReserveRehashDecomp.hbReserveRehashIR` via `ProofLib.VDec.V2` + `ProofLib.IPM`:
- Shared V2 specs and live-veneer bridge in `ReserveRehashV2Base`,
- Tombstone-stripping `rehash_in_place` branch in `ReserveRehashInPlace`,
- Backing-table doubling `resize` branch in `ReserveRehashResize`,
- Entry capacity/load-factor dispatch (Blocks `0..3`, `27..29`) exporting
  `reserve_rehash_one_atom_ok` and `@[fn_spec "..."] reserve_rehash_one_sym_ok`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Generated.ReserveRehashDecomp
open VDec.IR VDec.V2

/-! ## 4. Top-Level Entry Dispatch & Public Theorems (`reserve_rehash_one_atom_ok`, `reserve_rehash_one_sym_ok`) -/

/-- Atom-level proof of `RawTable::reserve_rehash(mapPtr, 1, _, 1)` (`reserveRehashAtom`). -/
theorem reserve_rehash_one_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (MuslRust.memmoveSpec .full dstBs srcBs)) :
    AbiCallOk onExit (pl.atomAddr reserveRehashAtom.id) ctx
      (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) := by
  let mcs := 96 + Nat.max m.mallocStackNeed m.freeStackNeed
  refine AbiCallOk.conseq
    (show (reserveRehashOneCallSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed).toAbiSpec.stackNeed ≤
        (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
          m.mallocStackNeed m.freeStackNeed).stackNeed by
      dsimp only [reserveRehashOneSpec, reserveRehashOneCallSpec, CallSpec.toAbiSpec,
        CallSpec.fn4, CallSig.c]; omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine lift_hbReserveRehash_v2 hpl_app hcode mcs
    (reserveRehashOneCallSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
      m.mallocStackNeed m.freeStackNeed)
    (by dsimp only [reserveRehashOneCallSpec, CallSpec.fn4, mcs]; congr 1; omega) ?_
  v2_start as [#hctx [%hpre hmap hpool]]
  rcases hpre with ⟨hx0, hx1, hx3, hfull_or_nil, hbud⟩
  subst a0 a1 a3
  ipm have exists h, [pure hmap_pure, [hhdr, hback]] consuming hmap by
    rr_u64MapOwn_open m.Block mapPtr entries mapM
  rcases hmap_pure with ⟨hmap_ne, hmap_al, hmap_bnd, hinv_old, href_old⟩
  have hitems_len : mapM.length = h.items.toNat :=
    (Pure.SwissTableInv_items_eq_length hinv_old href_old).symm
  have hitems_bv : h.items = BitVec.ofNat 64 mapM.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hitems_len, Nat.mod_eq_of_lt h.items.isLt]
  have hhdr_open : rawMapHdrOwn mapPtr .full h ⊢
      ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
      ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
      ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
      ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) := Entails.rfl
  have hhdr_close :
      (ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
        ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
        ptsTo (mapPtr + 24#64) .full (leBytes64 h.items)) ⊢
      rawMapHdrOwn mapPtr .full h := Entails.rfl
  ipm have [hh0, [hh1, [hh2, hh3]]] consuming hhdr by hhdr_open
  -- Block 0: load `items = *(mapPtr + 24)`, compute `items + 1`, overflow check -> Block 45 unreachable
  wp_steps
  have hitems_lt_u64 : h.items.toNat + 1 < 2 ^ 64 := by
    rcases hinv_old with ⟨_, _, hi0⟩ | ⟨k0, hk0_2, hk0_30, hlen0, _, hcap, _, _⟩
    · omega
    · have ⟨_, hb30⟩ := pow2_bounds_of_inv hk0_2 hk0_30
      have hfc_le := rr_fullCapacity_le (2 ^ k0)
      omega
  wp_branch hcs0
  · exfalso
    simp only [conditionHolds_CS_addPState, decide_eq_true_eq] at hcs0
    change 2 ^ 64 ≤ h.items.toNat + 1 at hcs0; omega
  · -- Block 1: load `mask = *(mapPtr + 8)`, compute `buckets`, `fc`, `fc >>> 1`, compare `items + 1 ≤ fc >>> 1`
    wp_steps
    ipm have hhdr consuming [hh0, hh1, hh2, hh3] by hhdr_close
    by_cases hent_nil : entries = []
    · subst hent_nil
      ipm have [pure hnil, hback] consuming hback by rr_tableBackingOwn_nil_facts m.Block h
      rcases hnil with ⟨hmask0, _, hitems0⟩
      have hm0_len : mapM.length = 0 := by rw [hitems_len, hitems0]; rfl
      have hfc0 :
          (if ConditionHolds .CC (subPState 0#64 8#64) = true
           then 0#64
           else (0#64 + 1#64) >>> 3 <<< 3 - (0#64 + 1#64) >>> 3) = 0#64 := by decide
      rw [hmask0, hitems0, hfc0]
      wp_branch hls
      · exfalso; revert hls; decide
      · -- Block 2 -> Block 3 -> Block 30 (`newBuckets = 4`, `newK = 2`)
        wp_steps
        wp_branch hge15
        · exfalso; revert hge15; decide
        · wp_steps
          wp_jump
          have hcost4 : Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ 2)) = 0 := by decide
          have hnb4_eq :
              (if ConditionHolds .CC (subPState (if ConditionHolds .LS (subPState (0#64 + 1#64) (0#64 + 1#64)) = true
                  then 0#64 + 1#64 else 0#64 + 1#64) 4#64) = true
               then BitVec.zeroExtend 64 4#32
               else ((if ConditionHolds .LS (subPState (0#64 + 1#64) (0#64 + 1#64)) = true
                  then 0#64 + 1#64 else 0#64 + 1#64) &&& 8#64) + 8#64) =
                BitVec.ofNat 64 (2 ^ 2) := by decide
          have h01 : (0#64 : BitVec 64) + 1#64 = 1#64 := rfl
          rw [hnb4_eq, h01]
          have hres := resize_entry_wp (onExit := onExit) (allocaBase := allocaBase)
            (post := fun _ =>
              (∃ₛ (entries₁ : List Pure.BucketEntry) (h₁ : RawMapHdr),
                ⌜entries₁ ≠ [] ∧
                  0 < h₁.growthLeft.toNat ∧
                  entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
                  liveUsed - liveTableCost ([] : List Pure.BucketEntry) + liveTableCost entries₁ ≤ netBudget ∧
                  mapPtr ≠ 0#64 ∧
                  mapPtr.toNat % 8 = 0 ∧
                  mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                  Pure.SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
                  Pure.RefinesAssocMap entries₁ mapM⌝ ∗
                rawMapHdrOwn mapPtr .full h₁ ∗
                TableBackingOwn m.Block h₁ entries₁ ∗
                ta.Pool netBudget (liveUsed - liveTableCost ([] : List Pure.BucketEntry) + liveTableCost entries₁)
                  (liveTableCount entries₁) sc) ∗ emp)
            (tailPost := fun _ =>
              ∃ₛ (entries₁ : List Pure.BucketEntry) (h₁ : RawMapHdr),
                ⌜entries₁ ≠ [] ∧
                  0 < h₁.growthLeft.toNat ∧
                  entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
                  liveUsed - liveTableCost ([] : List Pure.BucketEntry) + liveTableCost entries₁ ≤ netBudget ∧
                  mapPtr ≠ 0#64 ∧
                  mapPtr.toNat % 8 = 0 ∧
                  mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                  Pure.SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
                  Pure.RefinesAssocMap entries₁ mapM⌝ ∗
                rawMapHdrOwn mapPtr .full h₁ ∗
                TableBackingOwn m.Block h₁ entries₁ ∗
                ta.Pool netBudget (liveUsed - liveTableCost ([] : List Pure.BucketEntry) + liveTableCost entries₁)
                  (liveTableCount entries₁) sc)
            m ta mapPtr 1#64 h [] mapM 2 netBudget liveUsed sc
            hpl_rs hpl_app hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
            hm_ctx hmemset (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)
            hmap_ne hmap_al hmap_bnd hinv_old href_old hbud.1
            (by rw [hcost4, Nat.add_zero]; exact hbud.2.1) (by rw [sepConj_emp]; exact Entails.rfl)
          simp only [↓reduceIte] at hres
          rw [hmask0, hm0_len] at hres
          ipm goal apply by hres
          ipm frame [hctx, hhdr, hback, hpool]
    · -- Non-empty table (`entries.length = 2 ^ k0`)
      obtain ⟨k0, hk0_2, hk0_30, hlen0, _, hcap_old, _, _⟩ :
          ∃ k0 : Nat, 2 ≤ k0 ∧ k0 ≤ 30 ∧ entries.length = 2 ^ k0 ∧
            h.items.toNat = entries.countP Pure.BucketEntry.isFull ∧
            h.items.toNat + entries.countP Pure.BucketEntry.isDeleted + h.growthLeft.toNat =
              Pure.fullCapacity (2 ^ k0) ∧
            (entries.filterMap Pure.BucketEntry.key?).Nodup ∧
            True := by
        rcases hinv_old with ⟨hnil, _, _⟩ | ⟨k0, hk2, hk30, hln, hfi, hcs, hnd, _⟩
        · exact False.elim (hent_nil hnil)
        · exact ⟨k0, hk2, hk30, hln, hfi, hcs, hnd, trivial⟩
      have ⟨hob4, hob30⟩ := pow2_bounds_of_inv hk0_2 hk0_30
      have hfc_lt := rr_fullCapacity_pow2_lt_u64 hk0_2 hk0_30
      have hfc_le_pow := rr_fullCapacity_le (2 ^ k0)
      ipm have [pure hne_f, hback] consuming hback by
        rr_tableBackingOwn_nonempty_facts m.Block h entries hent_nil hlen0
      rcases hne_f with ⟨hmask_eq, _⟩
      have hitems_le_fc : mapM.length ≤ Pure.fullCapacity (2 ^ k0) := by omega
      have hadd1_items : BitVec.ofNat 64 mapM.length + 1#64 = BitVec.ofNat 64 (mapM.length + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hmask_add1 : BitVec.ofNat 64 (2 ^ k0 - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k0) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hfc_hw := rr_fullCapacity_mask_hw hk0_2 hk0_30
      have hhalf_eq :
          BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) >>> 1 =
            BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
      rw [hmask_eq, hitems_bv, hadd1_items, hmask_add1]
      have hfc_cond :
          (if ConditionHolds .CC (subPState (BitVec.ofNat 64 (2 ^ k0 - 1)) 8#64) = true
           then BitVec.ofNat 64 (2 ^ k0 - 1)
           else BitVec.ofNat 64 (2 ^ k0) >>> 3 <<< 3 - BitVec.ofNat 64 (2 ^ k0) >>> 3) =
            BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) := by
        have h2 := hfc_hw.2
        rw [hmask_add1] at h2
        simpa [conditionHolds_CC_subPState] using h2
      rw [hfc_cond, hhalf_eq]
      by_cases hrehash_fit : mapM.length + 1 ≤ Pure.fullCapacity (2 ^ k0) / 2
      · -- `rehash_in_place` branch -> Block 4
        have hls_t :
            ConditionHolds .LS
              (subPState (BitVec.ofNat 64 (mapM.length + 1))
                (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) / 2))) = true := by
          rw [conditionHolds_LS_subPState, decide_eq_true_eq, BitVec.le_def,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact hrehash_fit
        wp_branch hls
        · ipm goal apply by rehash_in_place_branch_wp m ta mapPtr h entries mapM k0 netBudget liveUsed sc
            hmemmove hk0_2 hk0_30 hlen0 hmap_ne hmap_al hmap_bnd hinv_old href_old
            hbud.2.1 hbud.1 hrehash_fit (by rw [sepConj_emp]; exact Entails.rfl)
          ipm frame [hctx, hhdr, hback, hpool]
        · exfalso; rw [hls_t] at hls; exact Bool.noConfusion hls
      · -- `resize` branch -> Block 2
        have hls_f :
            ConditionHolds .LS
              (subPState (BitVec.ofNat 64 (mapM.length + 1))
                (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) / 2))) = false := by
          rw [conditionHolds_LS_subPState, decide_eq_false_iff_not, BitVec.le_def,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact hrehash_fit
        wp_branch hls
        · exfalso; rw [hls_f] at hls; exact Bool.noConfusion hls
        · have hfull_del :
              entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
                Pure.fullCapacity entries.length := by
            rcases hfull_or_nil with rfl | hfd
            · exact False.elim (hent_nil rfl)
            · exact hfd
          have hcnt_full : entries.countP Pure.BucketEntry.isFull = mapM.length := by
            rw [hitems_len]
            exact (Pure.SwissTableInv_items_eq_countP_full hinv_old).symm
          obtain ⟨hlen_29, hbud_dbl⟩ :=
            hbud.2.2 (by rw [hlen0, hcnt_full]; omega) hent_nil hfull_del
          have hk0_29 : k0 ≤ 29 := by
            by_cases hk29 : k0 ≤ 29
            · exact hk29
            · exfalso
              have hge30 : 30 ≤ k0 := by omega
              have : 2 ^ 30 ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide : 0 < 2) hge30
              rw [hlen0] at hlen_29; omega
          have hdbl_pow : 2 * entries.length = 2 ^ (k0 + 1) := by
            rw [hlen0, Nat.pow_succ, Nat.mul_comm]
          rw [hdbl_pow] at hbud_dbl
          -- Block 2: compute `cap = fullCapacity (2 ^ k0) + 1`, compare against 15
          wp_steps
          have hfc_add1 :
              BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) + 1#64 =
                BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
          have hcsinc_eq :
              (if ConditionHolds .LS
                  (subPState (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1))
                    (BitVec.ofNat 64 (mapM.length + 1))) = true
               then BitVec.ofNat 64 (mapM.length + 1)
               else BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1)) =
                BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) := by
            by_cases heq : mapM.length = Pure.fullCapacity (2 ^ k0)
            · rw [heq]; simp
            · have hls_f2 :
                  ConditionHolds .LS
                    (subPState (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1))
                      (BitVec.ofNat 64 (mapM.length + 1))) = false := by
                rw [conditionHolds_LS_subPState, decide_eq_false_iff_not, BitVec.le_def,
                    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              simp [hls_f2]
          rw [hfc_add1, hcsinc_eq]
          have hob_eq : BitVec.ofNat 64 (2 ^ k0) = (if entries = [] then 1#64 else BitVec.ofNat 64 entries.length) := by
            simp only [hent_nil, ↓reduceIte, hlen0]
          by_cases hk4 : 4 ≤ k0
          · -- Large table (`4 ≤ k0 ≤ 29`): `cap = fullCapacity (2^k0) + 1 ≥ 15` -> Blocks 27, 28, 29, 30
            have hfc15 : 15 ≤ Pure.fullCapacity (2 ^ k0) + 1 := by
              have hpow16 : 16 ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
              unfold Pure.fullCapacity
              split <;> (try split) <;> omega
            have hcs15 :
                ConditionHolds .CS
                  (subPState (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1)) 15#64) = true := by
              rw [conditionHolds_CS_subPState, decide_eq_true_eq, BitVec.le_def]
              change 15 ≤ (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1)).toNat
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact hfc15
            wp_branch hge15
            · wp_steps
              have hlsr61 : BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) >>> 61 = 0#64 := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    Nat.shiftRight_eq_div_pow]
                change (Pure.fullCapacity (2 ^ k0) + 1) / 2 ^ 61 = 0; omega
              wp_branch hnz61
              · exfalso; rw [hlsr61] at hnz61; simp at hnz61
              · wp_steps
                have hmagic_eq :
                    ((((((0x2493#64 &&& 0xffffffff0000ffff#64) ||| 0x92490000#64) &&&
                          0xffff0000ffffffff#64) ||| 0x492400000000#64) &&&
                        0xffffffffffff#64) ||| 0x2492000000000000#64 : BitVec 64) =
                      0x2492492492492493#64 := rfl
                have hdbl_mask := rr_hw_double_large_mask hk4 hk0_29
                rw [hmagic_eq]
                have hmask_raw :
                    0xffffffffffffffff#64 >>>
                      ((BitVec.ofNat 64
                        (countLeadingZeros
                          (((((((BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) <<< 3).zeroExtend 128 *
                                  (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64) +
                              (((BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) <<< 3) -
                                ((((BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) <<< 3).zeroExtend 128 *
                                    (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64)) >>> 1)) >>> 2) -
                            1#64))).toNat % 64) =
                      BitVec.ofNat 64 (2 ^ (k0 + 1) - 1) := by
                  simpa [shift64] using hdbl_mask
                rw [hmask_raw]
                have hhi_f :
                    ConditionHolds .HI
                      (subPState (BitVec.ofNat 64 (2 ^ (k0 + 1) - 1)) 0xffffffffffffffe#64) = false := by
                  rw [conditionHolds_HI_subPState, decide_eq_false_iff_not, BitVec.lt_def,
                      BitVec.toNat_ofNat]
                  have hle30 : 2 ^ (k0 + 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                  rw [Nat.mod_eq_of_lt (by omega)]
                  simp only [BitVec.toNat_ofNat]; omega
                wp_branch hhi
                · exfalso; rw [hhi_f] at hhi; exact Bool.noConfusion hhi
                · wp_steps
                  wp_jump
                  have hnewb : BitVec.ofNat 64 (2 ^ (k0 + 1) - 1) + 1#64 = BitVec.ofNat 64 (2 ^ (k0 + 1)) := by
                    apply BitVec.eq_of_toNat_eq
                    have hle30 : 2 ^ (k0 + 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
                  rw [hnewb, ← hmask_eq, hob_eq]
                  ipm goal apply by resize_entry_wp m ta mapPtr 1#64 h entries mapM (k0 + 1) netBudget liveUsed sc
                    hpl_rs hpl_app hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
                    hm_ctx hmemset (by omega) (by omega) (Or.inr ⟨k0, hk0_2, hk0_29, hlen0, rfl⟩)
                    hmap_ne hmap_al hmap_bnd hinv_old href_old hbud.1 hbud_dbl (by rw [sepConj_emp]; exact Entails.rfl)
                  ipm frame [hctx, hhdr, hback, hpool]
            · exfalso; rw [hcs15] at hge15; exact Bool.noConfusion hge15
          · -- Small table (`k0 ∈ {2, 3}`): `cap ∈ {4, 8} < 15` -> Block 3 -> Block 30 (`newK = k0 + 1`)
            have hk_cases : k0 = 2 ∨ k0 = 3 := by omega
            rcases hk_cases with rfl | rfl
            · wp_branch hge15
              · exfalso; revert hge15; decide
              · wp_steps
                wp_jump
                have hnb8 :
                    (if ConditionHolds .CC (subPState (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ 2) + 1)) 4#64) = true
                     then BitVec.zeroExtend 64 4#32
                     else (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ 2) + 1) &&& 8#64) + 8#64) =
                      BitVec.ofNat 64 (2 ^ (2 + 1)) := by decide
                rw [hnb8, ← hmask_eq, hob_eq]
                ipm goal apply by resize_entry_wp m ta mapPtr 1#64 h entries mapM (2 + 1) netBudget liveUsed sc
                  hpl_rs hpl_app hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
                  hm_ctx hmemset (by decide) (by decide) (Or.inr ⟨2, by decide, by decide, hlen0, rfl⟩)
                  hmap_ne hmap_al hmap_bnd hinv_old href_old hbud.1 hbud_dbl (by rw [sepConj_emp]; exact Entails.rfl)
                ipm frame [hctx, hhdr, hback, hpool]
            · wp_branch hge15
              · exfalso; revert hge15; decide
              · wp_steps
                wp_jump
                have hnb16 :
                    (if ConditionHolds .CC (subPState (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ 3) + 1)) 4#64) = true
                     then BitVec.zeroExtend 64 4#32
                     else (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ 3) + 1) &&& 8#64) + 8#64) =
                      BitVec.ofNat 64 (2 ^ (3 + 1)) := by decide
                rw [hnb16, ← hmask_eq, hob_eq]
                ipm goal apply by resize_entry_wp m ta mapPtr 1#64 h entries mapM (3 + 1) netBudget liveUsed sc
                  hpl_rs hpl_app hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
                  hm_ctx hmemset (by decide) (by decide) (Or.inr ⟨3, by decide, by decide, hlen0, rfl⟩)
                  hmap_ne hmap_al hmap_bnd hinv_old href_old hbud.1 hbud_dbl (by rw [sepConj_emp]; exact Entails.rfl)
                ipm frame [hctx, hhdr, hback, hpool]

/-- Public symbol-level `@[fn_spec]` contract for `RawTable::reserve_rehash(mapPtr, 1, _, 1)`,
    discharging `hreserve` in `hb_insert_with_reserve_ok`. -/
@[fn_spec "_RINvMs6_NtCs89ugn4b1LpI_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCshFcXHcRlu86_18hashbrown_verified13FxBuildHasherE0EB1F_"]
theorem reserve_rehash_one_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (MuslRust.memmoveSpec .full dstBs srcBs)) :
    AbiCallOk onExit (pl.symAddr reserveRehashSym) ctx
      (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) := by
  rw [hpl_app.sym_reserve_rehash]
  exact reserve_rehash_one_atom_ok m ta mapPtr k entries mapM netBudget liveUsed sc
    hpl_rs hpl_app hcode hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
    hm_ctx hmemset hmemmove

end CaseStudies.Hashbrown.Proofs.V2

end

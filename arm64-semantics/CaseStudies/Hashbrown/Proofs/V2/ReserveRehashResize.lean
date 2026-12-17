/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import CaseStudies.Hashbrown.Proofs.V2.SimdStep
public import CaseStudies.Hashbrown.Proofs.V2.ReserveRehashV2Base

/-!
# VDec V2 `resize` Branch (`CaseStudies.Hashbrown.Proofs.ReserveRehashResize`)

Verifies the backing-table doubling `resize` branch (Blocks `30..44`, `46..47`, `26`, `49`) of
`reserveRehashAtom` over `ReserveRehashDecomp.hbReserveRehashIR`, exporting `resize_entry_wp`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Generated.ReserveRehashDecomp
open VDec.IR VDec.V2

/-! ## 3. VDec V2 `resize` Branch (Blocks `30..44`, `46..47`) -/

/-- Blocks 46, 47, 26, 49: writes `(newCtrl, newMask, newFc - items)` into `mapPtr`, deallocates
    the old backing table if `entries ≠ []`, and returns `-1#64`. -/
private theorem resize_finish_wp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    (mapPtr newPtr : BitVec 64) (h : RawMapHdr)
    (entries newEntries : List Pure.BucketEntry) (mapM : CliMap)
    (newK netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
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
    let newCtrl := newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)
    let newMask := BitVec.ofNat 64 (2 ^ newK - 1)
    let newFc := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK))
    let oldBuckets := if entries = [] then 1#64 else BitVec.ofNat 64 entries.length
    (ctx ∗
      ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
      ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
      ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
      ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
      TableBackingOwn m.Block h entries ∗
      m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
      TableBucketsOwn newCtrl newEntries ∗
      ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
      ta.Pool netBudget (liveUsed + liveTableCost newEntries) (liveTableCount entries + 1) sc) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 46
        [.i64 newFc, .i64 (BitVec.ofNat 64 mapM.length), .i64 mapPtr,
         .i64 newCtrl, .i64 newMask, .i64 h.bucketMask, .i64 oldBuckets, .i64 h.ctrl] tailPost := by
  intro mcs cfg newCtrl newMask newFc oldBuckets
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
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    dsimp only [newFc]
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  let h1 : RawMapHdr :=
    { ctrl := newCtrl
      bucketMask := newMask
      growthLeft := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length)
      items := h.items }
  have hgl1_nat : h1.growthLeft.toNat = Pure.fullCapacity (2 ^ newK) - mapM.length := by
    dsimp only [h1]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnew_ctrl_nat : newCtrl.toNat = newPtr.toNat + 16 * 2 ^ newK := by
    dsimp only [newCtrl]
    have hu64 : newPtr.toNat + (17 * 2 ^ newK + 8) ≤ 2 ^ 64 := hnew_u64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnew_base_eq : newCtrl - BitVec.ofNat 64 (16 * 2 ^ newK) = newPtr :=
    BitVec.add_sub_cancel newPtr (BitVec.ofNat 64 (16 * 2 ^ newK))
  have hcnt_new : liveTableCount newEntries = 1 := by
    unfold liveTableCount; rw [List.isEmpty_eq_false_iff.mpr hne_new]; rfl
  have hsym1 : cfg.symAddr 1 = pl.symAddr rustDeallocSym := hbReserveRehash_symAddr_1 pl mcs
  ipm enter as [pers hctx, [hh0, [hh1, [hh2, [hh3, [hOldBack, [hNewBlk, [hNewBuckets, [hNewCtrl, hpool]]]]]]]]]
  wp_steps
  rw [hfc_sub_eq]
  have hpack_post :
      (ptsTo mapPtr .full (leBytes64 newCtrl) ∗
        ptsTo (mapPtr + 8#64) .full (leBytes64 newMask) ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length))) ∗
        ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
        m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
        TableBucketsOwn newCtrl newEntries ∗
        ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
        ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost newEntries)
          (liveTableCount newEntries) sc) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 26 [] tailPost := by
    ipm enter as [hp0, [hp1, [hp2, [hp3, [hpBlk, [hpB, [hpC, hpPool]]]]]]]
    wp_steps
    wp_jump
    wp_steps
    wp_ret_raw
    ipm goal apply by hpost
    ipm goal exists newEntries, h1
    ipm goal split
    · exact ⟨hne_new, by rw [hgl1_nat]; omega, hdel0_new, by omega,
        hmap_ne, hmap_al, hmap_bnd, by rw [hgl1_nat, ← hitems_len]; exact hinv_new, href_new⟩
    · ipm goal split left [hp0, hp1, hp2, hp3]
      · ipm ctx unfold [rawMapHdrOwn, ptsToU64]; dsimp only [h1]; ipm frame!
      · ipm goal split left [hpBlk, hpB, hpC]
        · ipm goal apply by rr_tableBackingOwn_close_nonempty m.Block h1 newEntries hne_new
          dsimp only [h1]
          rw [hlen_new, hnew_base_eq]
          ipm goal split
          · exact ⟨rfl, by rw [hgl1_nat],
              by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
              hnew_ne, hnew_al, hnew_ctrl_nat, hnew_uva, hnew_u64⟩
          · ipm frame!
        · ipm goal exact hpPool
  by_cases hent_nil : entries = []
  · subst hent_nil
    ipm have [pure hnil, hOldBack] consuming hOldBack by rr_tableBackingOwn_nil_facts m.Block h
    rcases hnil with ⟨hmask0, _, _⟩
    ipm ctx clear [hOldBack]
    wp_branch hz
    · rw [show liveTableCost ([] : List Pure.BucketEntry) = 0 from rfl, Nat.sub_zero] at hpack_post
      rw [show liveTableCount ([] : List Pure.BucketEntry) = 0 from rfl, Nat.zero_add, ← hcnt_new]
      ipm goal apply by hpack_post
      ipm frame [hh0, hh1, hh2, hh3, hNewBlk, hNewBuckets, hNewCtrl, hpool]
    · exfalso; rw [hmask0] at hz; simp at hz
  · rcases hinv_old with ⟨hnil, _, _⟩ | ⟨k0, hk0_2, hk0_30, hlen0, _, _, _, _⟩
    · exact False.elim (hent_nil hnil)
    have ⟨hob4, hob30⟩ := pow2_bounds_of_inv hk0_2 hk0_30
    ipm have [pure hbp, [hOldBlk, [hOldBuckets, hOldCtrl]]] consuming hOldBack by
      rr_tableBackingOwn_open_nonempty m.Block h entries hent_nil
    rcases hbp with ⟨hmask_eq, _, _, hop_ne, hop_al, hoctrl_nat, hop_uva, hop_u64⟩
    rw [hlen0] at hmask_eq hop_ne hop_al hoctrl_nat hop_uva hop_u64 ⊢
    have hmask_ne : h.bucketMask ≠ 0#64 := by
      rw [hmask_eq]; intro hz
      have h := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
      change 2 ^ k0 - 1 = 0 at h; omega
    wp_branch hz
    · exfalso; exact hmask_ne (eq_of_beq hz)
    · wp_steps
      have hcb_old_len :
          (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)).length = 2 ^ k0 + 8 :=
        mirrorCtrlBytes_length (by simp [hlen0]) (pow2_ge4_cases hk0_2)
      have hOldMod := allocatedTableRaw_to_uninit h.ctrl entries
        (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte))
        (by rw [hlen0]; omega)
        (by rw [hlen0]; unfold Pure.tableAllocBytes at hop_u64 ⊢; omega)
        (by rw [hlen0]; exact hcb_old_len)
      rw [hlen0] at hOldMod
      ipm update hOldUninit consuming [hOldBuckets, hOldCtrl] by hOldMod
      let oldPtr := h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)
      let oldReq := Pure.tableAllocBytes (2 ^ k0)
      have hcost_old : liveTableCost entries = Pure.tableAllocCost oldReq := by
        simp [liveTableCost, hent_nil, hlen0, oldReq]
      have hcnt_old : liveTableCount entries = 1 := by
        simp [liveTableCount, hent_nil]
      have hdeallocV2 :
          ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
            (rrDeallocTableCallSpec ta.Pool m.Block oldPtr oldReq netBudget
              (liveUsed + liveTableCost newEntries) 2 sc m.freeStackNeed) :=
        fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
          (rust_dealloc_table_ok m ta oldPtr oldReq netBudget
            (liveUsed + liveTableCost newEntries) 2 sc
            hpl_rs hpl_app hshim_dealloc hrdl_dealloc hm_ctx)
      have haddr_req := rr_rehash_dealloc_addr_eq h.ctrl hk0_2 hk0_30
      have hob_eq : oldBuckets = BitVec.ofNat 64 (2 ^ k0) := by
        dsimp only [oldBuckets]; simp only [hent_nil, ↓reduceIte, hlen0]
      rw [hcnt_old]
      ipm have pers hdeallocSpec consuming hctx by hsym1 ▸ hdeallocV2
      wp_call (rrDeallocTableCallSpec ta.Pool m.Block oldPtr oldReq netBudget
        (liveUsed + liveTableCost newEntries) 2 sc m.freeStackNeed)
      · dsimp only [rrDeallocTableCallSpec, CallSpec.fn3_void, CallSig.c, mcs, Nat.max]
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)
      ipm ctx clear [hdeallocSpec]
      ipm ctx unfold [rrDeallocTableCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
      ipm goal split left [hOldUninit, hOldBlk, hpool]
      · ipm goal split
        · rw [hob_eq]
          exact ⟨haddr_req.1, hop_ne, ⟨k0, hk0_2, hk0_30, rfl⟩, by decide,
            by rw [← hcost_old]; omega, hbud_fit⟩
        · ipm frame [hOldUninit, hOldBlk, hpool]
      ipm intro hpool'
      wp_jump
      rw [show liveUsed + liveTableCost newEntries - Pure.tableAllocCost oldReq =
          liveUsed - liveTableCost entries + liveTableCost newEntries by rw [← hcost_old]; omega,
          show (2 : Nat) - 1 = liveTableCount newEntries by rw [hcnt_new]]
      ipm goal apply by hpack_post
      ipm frame [hh0, hh1, hh2, hh3, hNewBlk, hNewBuckets, hNewCtrl, hpool']

/-- Block 36 loop: advances `base += 8` reading `cmgeZero8b &&& 0x8080...` until finding a group
    with a non-zero full-slot mask, then enters Block 37. -/
private theorem resize_advance_loop_wp {onExit : ProcessOutcome → Prop}
    {cfg : VDec.V2.CallCfg} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    {Frame : SepProp}
    (oldCtrl newCtrl mapPtr newFcBv itemsBv oldMaskBv oldBucketsBv : BitVec 64)
    (k0 newK remItems : Nat) (entries : List Pure.BucketEntry) (mapM : Pure.AssocMap)
    (accEntries : List Pure.BucketEntry) (mAcc : Pure.AssocMap)
    (hcont : ∀ (base' : Nat) (m8' : BitVec 8),
      m8' ≠ 0#8 →
      ResizeScanInv k0 newK entries mapM base' m8' remItems accEntries mAcc →
      (ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗ Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 37
        [.i64 (Pure.expandHighBitMask m8'), .i64 (BitVec.ofNat 64 base'), .i64 oldCtrl,
         .i64 Pure.FX_SEED, .i64 (BitVec.ofNat 64 (2 ^ newK - 1)), .i64 newCtrl,
         .i64 (BitVec.ofNat 64 remItems), .i64 (oldCtrl + BitVec.ofNat 64 base'),
         .i64 newFcBv, .i64 itemsBv, .i64 mapPtr, .i64 oldMaskBv, .i64 oldBucketsBv] tailPost) :
    ∀ (groupsLeft base : Nat),
      base + 8 * groupsLeft = 2 ^ k0 →
      ResizeScanInv k0 newK entries mapM base 0#8 remItems accEntries mAcc →
      (ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗ Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 36
        [.i64 (oldCtrl + BitVec.ofNat 64 base), .i64 (BitVec.ofNat 64 base), .i64 oldCtrl,
         .i64 Pure.FX_SEED, .i64 (BitVec.ofNat 64 (2 ^ newK - 1)), .i64 newCtrl,
         .i64 (BitVec.ofNat 64 remItems), .i64 newFcBv, .i64 itemsBv, .i64 mapPtr,
         .i64 oldMaskBv, .i64 oldBucketsBv] tailPost
  | 0, base, hsum, hinv => by
    have ⟨_, hlt16, _⟩ := ResizeScanInv_advance_group hinv
    omega
  | groupsLeft' + 1, base, hsum, hinv => by
    have ⟨hk3, hlt16, hinv'⟩ := ResizeScanInv_advance_group hinv
    have hk2 : 2 ≤ k0 := hinv.1
    have hk29 : k0 ≤ 29 := hinv.2.1
    have hlen : entries.length = 2 ^ k0 := hinv.2.2.2.1
    have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 (by omega)
    have hcb_len :
        (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)).length = 2 ^ k0 + 8 :=
      mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)
    have hbase_eq : BitVec.ofNat 64 base + 8#64 = BitVec.ofNat 64 (base + 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    ipm enter as [hOldCtrl, hF]
    wp_steps
    ipm have [hgrp, hback] consuming hOldCtrl by ptsTo_slice_ro (base + 8) 8
    wp_step
    ipm have hOldCtrl from hyp hback with [hyp hgrp]
    wp_steps
    have hword_eq :
        AsmCore.word64OfBytesLE
          (((Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)).drop (base + 8)).take 8) 0 =
          Pure.leWord64 (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) (base + 8) :=
      rr_asmWord64_take_drop (by omega)
    rw [hword_eq, rr_evalCmgeZero8b_eq_pure,
        show (0x8080808080808080#64 : BitVec 64) = Pure.BITMASK_MASK from rfl,
        rr_cmge_mirrorCtrlBytes_eq hk2 hlen (by omega), hbase_eq]
    let m8' := rrGroupFullMask entries (base + 8)
    by_cases hm8_0 : m8' = 0#8
    · have heq_t : ConditionHolds .EQ (logicalPState (Pure.expandHighBitMask m8')) = true := by
        unfold ConditionHolds logicalPState
        rw [hm8_0]; decide
      wp_branch heq
      · have hinv0 : ResizeScanInv k0 newK entries mapM (base + 8) 0#8 remItems accEntries mAcc := by
          rwa [← hm8_0]
        ipm goal apply by resize_advance_loop_wp (Frame := Frame) oldCtrl newCtrl mapPtr newFcBv itemsBv
          oldMaskBv oldBucketsBv k0 newK remItems entries mapM accEntries mAcc hcont
          groupsLeft' (base + 8) (by omega) hinv0
        ipm frame [hOldCtrl, hF]
      · exfalso; rw [heq_t] at heq; exact Bool.noConfusion heq
    · have hexp_ne : Pure.expandHighBitMask m8' ≠ 0#64 := fun hz =>
        hm8_0 ((Pure.expandHighBitMask_eq_zero_iff m8').mp hz)
      have heq_f : ConditionHolds .EQ (logicalPState (Pure.expandHighBitMask m8')) = false := by
        unfold ConditionHolds logicalPState; simp [hexp_ne]
      wp_branch heq
      · exfalso; rw [heq_f] at heq; exact Bool.noConfusion heq
      · ipm goal apply by hcont (base + 8) m8' hm8_0 hinv'
        ipm frame [hOldCtrl, hF]

/-- Blocks 42–43 triangular destination probe loop inside `resize`: probes `newCtrl` from `(step, pos)`
    with `stride = 8 * (step + 1)` until hitting `tgtStep` with a non-zero special mask, entering Block 38. -/
private theorem resize_dst_probe_loop_wp {onExit : ProcessOutcome → Prop}
    {cfg : VDec.V2.CallCfg} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    {Frame : SepProp}
    (oldCtrl newCtrl mapPtr newFcBv itemsBv oldMaskBv oldBucketsBv
      srcSlotBase mask64 baseBv groupPtr remItemsBv key : BitVec 64)
    (newK tgtStep : Nat) (accEntries : List Pure.BucketEntry)
    (hnewK_3 : 3 ≤ newK) (hnewK_30 : newK ≤ 30)
    (hlen_acc : accEntries.length = 2 ^ newK)
    (htgt_lt : tgtStep < 2 ^ newK)
    (htgt_some : ∃ lane < 8,
      (Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) tgtStep) lane).getLsbD 7 = true)
    (htgt_prev : ∀ s l : Nat, s < tgtStep → l < 8 →
      (Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) s) l).getLsbD 7 = false)
    (hcont :
      let tgtPos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) tgtStep
      let tgtM8 := rrGroupSpecialMask accEntries tgtPos
      (ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗ Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 38
        [.i64 (Pure.expandByteMask tgtM8), .i64 (BitVec.ofNat 64 tgtPos),
         .i64 (BitVec.ofNat 64 (2 ^ newK - 1)), .i64 newCtrl, .i64 (key * Pure.FX_SEED),
         .i64 remItemsBv, .i64 srcSlotBase, .i64 mask64, .i64 baseBv, .i64 oldCtrl,
         .i64 Pure.FX_SEED, .i64 groupPtr, .i64 newFcBv, .i64 itemsBv, .i64 mapPtr,
         .i64 oldMaskBv, .i64 oldBucketsBv] tailPost) :
    ∀ (rem step : Nat),
      step + rem + 1 = tgtStep →
      let pos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) step
      (ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗ Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 42
        [.i64 (BitVec.ofNat 64 pos), .i64 (BitVec.ofNat 64 (8 * (step + 1))),
         .i64 (BitVec.ofNat 64 (2 ^ newK - 1)), .i64 newCtrl, .i64 (key * Pure.FX_SEED),
         .i64 remItemsBv, .i64 srcSlotBase, .i64 mask64, .i64 baseBv, .i64 oldCtrl,
         .i64 Pure.FX_SEED, .i64 groupPtr, .i64 newFcBv, .i64 itemsBv, .i64 mapPtr,
         .i64 oldMaskBv, .i64 oldBucketsBv] tailPost
  | rem, step, hrem => by
    have hk2 : 2 ≤ newK := by omega
    have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hnewK_30
    have hstep_lt : step < 2 ^ newK := by omega
    let step' := step + 1
    let pos' := Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) step'
    have hpos'_lt : pos' < 2 ^ newK := by
      dsimp only [pos', Pure.probeGroupPos]; exact Nat.mod_lt _ (Nat.two_pow_pos newK)
    have hpos'_bv :
        (BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) step) +
            BitVec.ofNat 64 (8 * (step + 1))) &&&
          BitVec.ofNat 64 (2 ^ newK - 1) = BitVec.ofNat 64 pos' := by
      apply BitVec.eq_of_toNat_eq
      rw [Pure.probeGroupPos_succ_bv (Pure.fxHash key) hnewK_30 hstep_lt,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcb_len :
        (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).length =
          2 ^ newK + 8 :=
      mirrorCtrlBytes_length (by simp [hlen_acc]) (pow2_ge4_cases hk2)
    ipm enter as [hNewCtrl, hF]
    wp_steps
    rw [hpos'_bv]
    ipm have [hgrp, hback] consuming hNewCtrl by ptsTo_slice_ro pos' 8
    wp_step
    ipm have hNewCtrl from hyp hback with [hyp hgrp]
    wp_steps
    have hword_eq :
        AsmCore.word64OfBytesLE
          (((Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).drop pos').take 8) 0 =
          Pure.leWord64 (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) pos' :=
      rr_asmWord64_take_drop (by omega)
    rw [hword_eq, rr_evalCmltZero8b_eq_pure, rr_cmlt_mirrorCtrlBytes_eq hk2 hlen_acc hpos'_lt]
    cases rem with
    | zero =>
      have hst_eq : step' = tgtStep := by omega
      have hm8_ne : rrGroupSpecialMask accEntries pos' ≠ 0#8 := by
        obtain ⟨l, hl, hbit⟩ := htgt_some
        intro hz
        have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
        unfold rrGroupSpecialMask at hget
        rw [Pure.packMask8_getLsbD _ hl] at hget
        dsimp only [pos'] at hget
        rw [hst_eq, hbit] at hget
        simp at hget
      have hexp_ne : Pure.expandByteMask (rrGroupSpecialMask accEntries pos') ≠ 0#64 := fun hz =>
        hm8_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
      wp_branch hne
      · dsimp only [pos']; rw [hst_eq]
        ipm goal apply by hcont
        ipm frame [hNewCtrl, hF]
      · exfalso; exact hexp_ne (by simpa [bne_iff_ne] using hne)
    | succ rem' =>
      have hst_lt : step' < tgtStep := by omega
      have hm8_0 : rrGroupSpecialMask accEntries pos' = 0#8 := by
        apply BitVec.eq_of_getLsbD_eq; intro l hl
        unfold rrGroupSpecialMask
        rw [Pure.packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
        exact htgt_prev step' l hst_lt hl
      have hexp0 : Pure.expandByteMask (rrGroupSpecialMask accEntries pos') = 0#64 := by
        rw [hm8_0]; rfl
      wp_branch hne
      · exfalso; rw [hexp0] at hne; simp at hne
      · wp_steps
        wp_jump
        have hstr_eq :
            BitVec.ofNat 64 (8 * (step + 1)) + 8#64 = BitVec.ofNat 64 (8 * (step' + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          dsimp only [step']; omega
        rw [hstr_eq]
        ipm goal apply by resize_dst_probe_loop_wp (Frame := Frame) oldCtrl newCtrl mapPtr newFcBv itemsBv
          oldMaskBv oldBucketsBv srcSlotBase mask64 baseBv groupPtr remItemsBv key
          newK tgtStep accEntries hnewK_3 hnewK_30 hlen_acc htgt_lt htgt_some htgt_prev hcont
          rem' step' (by omega)
        ipm frame [hNewCtrl, hF]

/-- Main `resize` copy loop (Blocks 35, 37, 41, 38, 39, 40) by structural recursion on `remItems`.
    Migrates all `remItems` live entries from `oldCtrl` into `newCtrl` and exits to Block 46. -/
private theorem resize_copy_loop_wp {onExit : ProcessOutcome → Prop}
    {cfg : VDec.V2.CallCfg} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    {Frame : SepProp}
    (oldCtrl newCtrl mapPtr newFcBv itemsBv oldMaskBv oldBucketsBv : BitVec 64)
    (k0 newK : Nat) (entries : List Pure.BucketEntry) (mapM : Pure.AssocMap)
    (hdone : ∀ (accF : List Pure.BucketEntry),
      accF.length = 2 ^ newK →
      accF.countP Pure.BucketEntry.isDeleted = 0 →
      Pure.SwissTableInv accF (Pure.fullCapacity (2 ^ newK) - mapM.length) mapM.length →
      Pure.RefinesAssocMap accF mapM →
      (TableBucketsOwn oldCtrl entries ∗
        ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
        TableBucketsOwn newCtrl accF ∗
        ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accF.map Pure.BucketEntry.ctrlByte)) ∗
        Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 46
        [.i64 newFcBv, .i64 itemsBv, .i64 mapPtr, .i64 newCtrl,
         .i64 (BitVec.ofNat 64 (2 ^ newK - 1)), .i64 oldMaskBv, .i64 oldBucketsBv,
         .i64 oldCtrl] tailPost) :
    ∀ (remItems base : Nat) (m8 : BitVec 8)
      (accEntries : List Pure.BucketEntry) (mAcc : Pure.AssocMap),
      ResizeScanInv k0 newK entries mapM base m8 remItems accEntries mAcc →
      (TableBucketsOwn oldCtrl entries ∗
        ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
        TableBucketsOwn newCtrl accEntries ∗
        ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗
        Frame) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 35
        [.i64 (Pure.expandHighBitMask m8), .i64 (BitVec.ofNat 64 base), .i64 oldCtrl,
         .i64 Pure.FX_SEED, .i64 (BitVec.ofNat 64 (2 ^ newK - 1)), .i64 newCtrl,
         .i64 (oldCtrl + BitVec.ofNat 64 base), .i64 (BitVec.ofNat 64 remItems),
         .i64 newFcBv, .i64 itemsBv, .i64 mapPtr, .i64 oldMaskBv, .i64 oldBucketsBv] tailPost
  | 0, _, _, _, _, hinv => by
    have hrem1 := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  | remItems' + 1, base, m8, accEntries, mAcc, hinv => by
    have hblk37 :
        ∀ (base' : Nat) (m8' : BitVec 8),
          m8' ≠ 0#8 →
          ResizeScanInv k0 newK entries mapM base' m8' (remItems' + 1) accEntries mAcc →
          (TableBucketsOwn oldCtrl entries ∗
            ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
            TableBucketsOwn newCtrl accEntries ∗
            ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗
            Frame) ⊢
          VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 37
            [.i64 (Pure.expandHighBitMask m8'), .i64 (BitVec.ofNat 64 base'), .i64 oldCtrl,
             .i64 Pure.FX_SEED, .i64 (BitVec.ofNat 64 (2 ^ newK - 1)), .i64 newCtrl,
             .i64 (BitVec.ofNat 64 (remItems' + 1)), .i64 (oldCtrl + BitVec.ofNat 64 base'),
             .i64 newFcBv, .i64 itemsBv, .i64 mapPtr, .i64 oldMaskBv, .i64 oldBucketsBv] tailPost := by
      intro base' m8' hm8_ne hinv'
      rcases hinv' with ⟨hk2, hk29, hnewK_eq, hlen0, hnd0, href0, hle_fc, hbase_div,
        hbase_lt, hk2_base, hk3_base, hsubmask, hrem1, hrem_cnt, hrem_sum, hlen_acc,
        hdel0_acc, hinv_acc, href_acc, hlook_acc⟩
      have hinv' : ResizeScanInv k0 newK entries mapM base' m8' (remItems' + 1) accEntries mAcc :=
        ⟨hk2, hk29, hnewK_eq, hlen0, hnd0, href0, hle_fc, hbase_div, hbase_lt, hk2_base,
          hk3_base, hsubmask, hrem1, hrem_cnt, hrem_sum, hlen_acc, hdel0_acc, hinv_acc,
          href_acc, hlook_acc⟩
      have hnewK_3 : 3 ≤ newK := by omega
      have hnewK_2 : 2 ≤ newK := by omega
      have hnewK_30 : newK ≤ 30 := by omega
      have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 (by omega)
      have ⟨hnb4, hnb30⟩ := pow2_bounds_of_inv hnewK_2 hnewK_30
      have hcb_acc_len :
          (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).length =
            2 ^ newK + 8 :=
        mirrorCtrlBytes_length (by simp [hlen_acc]) (pow2_ge4_cases hnewK_2)
      obtain ⟨hlane_lt, hsrc_lt, key, val, hlt_src, hent_src, _, _⟩ :=
        ResizeScanInv_current_item hinv' hm8_ne
      let lane := Pure.lowestSetBit8 m8'
      obtain ⟨srcIdx, hsrc_def⟩ : ∃ s, s = base' + lane := ⟨_, rfl⟩
      have hsrc_lt' : srcIdx < 2 ^ k0 := by rw [hsrc_def]; exact hsrc_lt
      have hlt_src' : srcIdx < entries.length := by rw [hsrc_def]; exact hlt_src
      have hent_src' : entries[srcIdx]'hlt_src' = .full key val := by
        simpa [hsrc_def] using hent_src
      let hash := Pure.fxHash key
      obtain ⟨h1Pos, hh1_def⟩ : ∃ p, p = hash.toNat % 2 ^ newK := ⟨_, rfl⟩
      have hh1_lt : h1Pos < 2 ^ newK := by rw [hh1_def]; exact Nat.mod_lt _ (Nat.two_pow_pos newK)
      have hacc_ne : accEntries ≠ [] := fun hn => by rw [hn] at hlen_acc; simp at hlen_acc; omega
      obtain ⟨tgtStep, _, htgt_lt_len, htgt_some_len, htgt_prev_len⟩ :=
        Pure.SwissTableInv_first_special_group hinv_acc hacc_ne hash
      have htgt_lt : tgtStep < 2 ^ newK := by rwa [hlen_acc] at htgt_lt_len
      have htgt_some : ∃ l < 8,
          (Pure.groupLaneByte accEntries (Pure.probeGroupPos hash (2 ^ newK) tgtStep) l).getLsbD 7 = true := by
        rwa [hlen_acc] at htgt_some_len
      have htgt_prev : ∀ s l : Nat, s < tgtStep → l < 8 →
          (Pure.groupLaneByte accEntries (Pure.probeGroupPos hash (2 ^ newK) s) l).getLsbD 7 = false := by
        rwa [hlen_acc] at htgt_prev_len
      obtain ⟨tgtPos, htgtPos_def⟩ : ∃ p, p = Pure.probeGroupPos hash (2 ^ newK) tgtStep := ⟨_, rfl⟩
      have htgtPos_lt : tgtPos < 2 ^ newK := by
        rw [htgtPos_def]; exact Nat.mod_lt _ (Nat.two_pow_pos newK)
      let tgtM8 := rrGroupSpecialMask accEntries tgtPos
      have htgtM8_ne : tgtM8 ≠ 0#8 := by
        obtain ⟨l, hl, hbit⟩ := htgt_some
        intro hz
        have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
        unfold tgtM8 rrGroupSpecialMask at hget
        rw [Pure.packMask8_getLsbD _ hl, htgtPos_def, hbit] at hget
        simp at hget
      have hsrc_bv :
          BitVec.ofNat 64 base' +
            (BitVec.ofNat 64 (countLeadingZeros (reverseBits (Pure.expandHighBitMask m8'))) >>> 3) =
            BitVec.ofNat 64 srcIdx := by
        rw [rr_reverseBits_eq_rbit64, rr_countLeadingZeros_eq_clz64,
            Pure.clz64_rbit64_expandHighBitMask_shr3, hsrc_def]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        dsimp only [lane]; omega
      -- Continuation at Block 38 once `tgtPos` and `tgtM8` are found
      have hblk38 :
          (TableBucketsOwn oldCtrl entries ∗
            ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
            TableBucketsOwn newCtrl accEntries ∗
            ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗
            Frame) ⊢
          VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 38
            [.i64 (Pure.expandByteMask tgtM8), .i64 (BitVec.ofNat 64 tgtPos),
             .i64 (BitVec.ofNat 64 (2 ^ newK - 1)), .i64 newCtrl, .i64 (key * Pure.FX_SEED),
             .i64 (BitVec.ofNat 64 (remItems' + 1)),
             .i64 (oldCtrl - (BitVec.ofNat 64 srcIdx <<< 4)),
             .i64 (Pure.expandHighBitMask m8'), .i64 (BitVec.ofNat 64 base'), .i64 oldCtrl,
             .i64 Pure.FX_SEED, .i64 (oldCtrl + BitVec.ofNat 64 base'),
             .i64 newFcBv, .i64 itemsBv, .i64 mapPtr, .i64 oldMaskBv, .i64 oldBucketsBv] tailPost := by
        obtain ⟨hdst_lane_lt, hdst_lane_bit, _⟩ := Pure.lowestSetBit8_spec htgtM8_ne
        obtain ⟨dstLane, hdstLane_def⟩ : ∃ l, l = Pure.lowestSetBit8 tgtM8 := ⟨_, rfl⟩
        have hdst_lane_lt' : dstLane < 8 := by rw [hdstLane_def]; exact hdst_lane_lt
        obtain ⟨dstIdx, hdst_def⟩ : ∃ d, d = (tgtPos + dstLane) % 2 ^ newK := ⟨_, rfl⟩
        have hdst_lt : dstIdx < 2 ^ newK := by rw [hdst_def]; exact Nat.mod_lt _ (Nat.two_pow_pos newK)
        have hdst_bv :
            (BitVec.ofNat 64 tgtPos +
                (BitVec.ofNat 64 (countLeadingZeros (reverseBits (Pure.expandByteMask tgtM8))) >>> 3)) &&&
              BitVec.ofNat 64 (2 ^ newK - 1) = BitVec.ofNat 64 dstIdx := by
          rw [rr_reverseBits_eq_rbit64, rr_countLeadingZeros_eq_clz64,
              Pure.clz64_rbit64_expandByteMask_shr3, ← hdstLane_def, rr_and_mask_eq _ hnewK_30, hdst_def]
          have hadd : (BitVec.ofNat 64 tgtPos + BitVec.ofNat 64 dstLane).toNat = tgtPos + dstLane := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
          rw [hadd]
        have hdst_spec : (accEntries[dstIdx]'(by omega)).isSpecial = true := by
          have hbit' : (Pure.groupLaneByte accEntries tgtPos dstLane).getLsbD 7 = true := by
            have hb : tgtM8.getLsbD dstLane = true := by rw [hdstLane_def]; exact hdst_lane_bit
            unfold tgtM8 rrGroupSpecialMask at hb
            rwa [Pure.packMask8_getLsbD _ hdst_lane_lt'] at hb
          have hge8 : 8 ≤ accEntries.length := by
            rw [hlen_acc]
            have : 2 ^ 3 ≤ 2 ^ newK := Nat.pow_le_pow_right (by decide : 0 < 2) hnewK_3
            omega
          rw [Pure.groupLaneByte_of_ge_eight hge8] at hbit'
          have hget_eq :
              accEntries[(tgtPos + dstLane) % accEntries.length]'(Nat.mod_lt _ (by omega)) =
                accEntries[dstIdx]'(by omega) := by
            congr 1; simp [hdst_def, hlen_acc]
          rwa [hget_eq, Pure.ctrlByte_getLsbD_7] at hbit'
        have hreach :
            ∃ step l : Nat, step < 2 ^ newK ∧ l < 8 ∧
              (Pure.probeGroupPos hash (2 ^ newK) step + l) % 2 ^ newK = dstIdx ∧
              (∀ s l' : Nat, s < step → l' < 8 →
                Pure.groupLaneByte accEntries (Pure.probeGroupPos hash (2 ^ newK) s) l' ≠ Pure.TAG_EMPTY) := by
          refine ⟨tgtStep, dstLane, htgt_lt, hdst_lane_lt', by rw [← htgtPos_def, hdst_def], fun s l' hs hl' he => ?_⟩
          have hf := htgt_prev s l' hs hl'
          rw [he] at hf
          exact Bool.noConfusion hf
        obtain ⟨hdst_empty, hlen_acc', hdel0_acc', hmir_acc', hstep_post⟩ :=
          ResizeScanInv_copy_step hinv' hm8_ne ⟨hlt_src, hent_src⟩ hdst_lt hdst_spec hreach
        ipm enter as [hOldB, [hOldC, [hNewB, [hNewC, hF]]]]
        wp_steps
        rw [hdst_bv]
        ipm have [hbd, hbackd] consuming hNewC by ptsTo_slice_ro dstIdx 1
        wp_step
        ipm have hNewC from hyp hbackd with [hyp hbd]
        wp_steps
        have hbyte_d :
            (((Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).drop dstIdx).take 1).headD 0#8 =
              (accEntries[dstIdx]'(by omega)).ctrlByte := by
          rw [rr_list_take1_drop_headD _ (by omega)]
          exact rr_mirrorCtrlBytes_getElem_primary hnewK_2 hlen_acc hdst_lt
        rw [hbyte_d]
        have hbit31_t :
            ((((accEntries[dstIdx]'(by omega)).ctrlByte.signExtend 32).zeroExtend 64).getLsbD 31) = true := by
          rw [Pure.signExtend32_zeroExtend64_getLsbD_31, Pure.ctrlByte_getLsbD_7, hdst_spec]
        wp_branch htbz
        · exfalso
          have hb : ((((accEntries[dstIdx]'(by omega)).ctrlByte.signExtend 32).zeroExtend 64).getLsbD 31) = false := by
            simpa [BitVec.getLsbD] using htbz
          rw [hbit31_t] at hb; exact Bool.noConfusion hb
        · -- Block 39: write `h2Tag key` at `dstIdx` + mirror, copy 16B `srcIdx -> dstIdx`
          have htag_b : ((key * Pure.FX_SEED) >>> 57).truncate 8 = Pure.h2Tag key :=
            rr_mul_fxSeed_shr57_trunc8 key
          wp_steps
          ipm have [hb1, hback1] consuming hNewC by ptsTo_slice dstIdx 1
          wp_step
          rw [htag_b]
          ipm have hNewC from hyp hback1 with [val [Pure.h2Tag key], proof rfl, hyp hb1]
          wp_steps
          rw [rr_mirror_write_addr_eq newCtrl hnewK_30]
          have hmir_lt : Pure.mirrorWriteOffset (2 ^ newK) dstIdx < 2 ^ newK + 8 :=
            Pure.mirrorWriteOffset_lt hnewK_30
          have hset1 :
              (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).take dstIdx ++
                [Pure.h2Tag key] ++
                (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).drop (dstIdx + 1) =
                (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).set dstIdx
                  (Pure.h2Tag key) :=
            rr_list_take_cons_drop_eq_set _ _ (by omega)
          rw [hset1]
          have hset1_len :
              ((Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).set dstIdx
                (Pure.h2Tag key)).length = 2 ^ newK + 8 := by rw [List.length_set, hcb_acc_len]
          ipm have [hb2, hback2] consuming hNewC by ptsTo_slice (Pure.mirrorWriteOffset (2 ^ newK) dstIdx) 1
          wp_step
          rw [htag_b]
          ipm have hNewC from hyp hback2 with [val [Pure.h2Tag key], proof rfl, hyp hb2]
          have hset2 :
              (((Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).set dstIdx
                  (Pure.h2Tag key)).take (Pure.mirrorWriteOffset (2 ^ newK) dstIdx) ++
                [Pure.h2Tag key] ++
                ((Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).set dstIdx
                  (Pure.h2Tag key)).drop (Pure.mirrorWriteOffset (2 ^ newK) dstIdx + 1)) =
                Pure.mirrorCtrlBytes (2 ^ newK)
                  ((accEntries.set dstIdx (.full key val)).map Pure.BucketEntry.ctrlByte) := by
            rw [rr_list_take_cons_drop_eq_set _ _ (by omega), ← hmir_acc']
          rw [hset2]
          wp_steps
          rw [rr_slot_addr_sub_eq oldCtrl (by omega)]
          have hfoc_src := tableBucketsOwn_focus oldCtrl entries (idx := srcIdx) hlt_src'
          ipm have [hSrcSlot, hOldHole] consuming hOldB by Entails.of_eq hfoc_src
          rw [hent_src']
          dsimp only [BucketSlotOwn]
          wp_step
          have hunf_src := tableBucketsOwn_unfocus oldCtrl entries (idx := srcIdx) hlt_src' (.full key val)
          have hset_src_same : entries.set srcIdx (.full key val) = entries := by
            rw [← hent_src', List.set_getElem_self]
          rw [hset_src_same] at hunf_src
          dsimp only [BucketSlotOwn] at hunf_src
          ipm have hOldB consuming [hSrcSlot, hOldHole] by Entails.of_eq hunf_src
          wp_steps
          rw [rr_slot_addr_sub_eq newCtrl (by omega)]
          have hfoc_dst := tableBucketsOwn_focus newCtrl accEntries (idx := dstIdx) (by omega)
          ipm have [hDstSlot, hNewHole] consuming hNewB by Entails.of_eq hfoc_dst
          rw [hdst_empty]
          dsimp only [BucketSlotOwn]
          wp_step
          rw [rr_leBytes128_pair]
          have hunf_dst := tableBucketsOwn_unfocus newCtrl accEntries (idx := dstIdx) (by omega) (.full key val)
          dsimp only [BucketSlotOwn] at hunf_dst
          ipm have hNewB consuming [hDstSlot, hNewHole] by Entails.of_eq hunf_dst
          have hrem_ub : remItems' + 1 ≤ 2 ^ 30 := by
            have hfc_le := rr_fullCapacity_le (2 ^ k0); omega
          have hsub1 : BitVec.ofNat 64 (remItems' + 1) - 1#64 = BitVec.ofNat 64 remItems' := by
            apply BitVec.eq_of_toNat_eq
            have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (remItems' + 1) := by
              rw [BitVec.le_def, BitVec.toNat_ofNat]; change 1 ≤ (remItems' + 1) % 2 ^ 64; omega
            rw [BitVec.toNat_sub_of_le hle1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            omega
          rw [hsub1, Pure.clearLowest_expandHighBitMask]
          by_cases hrem0 : remItems' = 0
          · subst hrem0
            obtain ⟨hswissF, hrefF⟩ := hstep_post.1 rfl
            wp_branch hne
            · exfalso; simp at hne
            · wp_steps
              wp_jump
              ipm goal apply by hdone (accEntries.set dstIdx (.full key val)) hlen_acc' hdel0_acc' hswissF hrefF
              ipm frame [hOldB, hOldC, hNewB, hNewC, hF]
          · have hinv_next :
                ResizeScanInv k0 newK entries mapM base' ((m8' - 1#8) &&& m8') remItems'
                  (accEntries.set dstIdx (.full key val)) (Pure.assocInsert key val mAcc) := by
              have h := hstep_post.2 (by omega)
              rwa [Nat.add_sub_cancel] at h
            have hne_bv : BitVec.ofNat 64 remItems' ≠ 0#64 := fun hz => by
              have h := congrArg BitVec.toNat hz
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
              change remItems' = 0 at h; omega
            wp_branch hne
            · ipm goal apply by resize_copy_loop_wp (Frame := Frame) oldCtrl newCtrl mapPtr newFcBv itemsBv
                oldMaskBv oldBucketsBv k0 newK entries mapM hdone
                remItems' base' ((m8' - 1#8) &&& m8')
                (accEntries.set dstIdx (.full key val)) (Pure.assocInsert key val mAcc) hinv_next
              ipm frame [hOldB, hOldC, hNewB, hNewC, hF]
            · exfalso; exact hne_bv (by simpa [bne_iff_ne] using hne)
      -- Now step Block 37 itself: read `key` from `entries[srcIdx]`, hash, probe `newCtrl + h1Pos`
      ipm enter as [hOldB, [hOldC, [hNewB, [hNewC, hF]]]]
      wp_steps
      rw [hsrc_bv, rr_slot_addr_sub_eq oldCtrl (by omega)]
      have hfoc_s := tableBucketsOwn_focus oldCtrl entries (idx := srcIdx) hlt_src'
      ipm have [hSrcS, hOldH] consuming hOldB by Entails.of_eq hfoc_s
      rw [hent_src']
      dsimp only [BucketSlotOwn]
      ipm have [hsk, hsv] consuming hSrcS by
        Entails.of_eq (rr_ptsTo16_split_u64_pair (bucketSlotAddr oldCtrl srcIdx) key val)
      wp_step
      ipm have hSrcS consuming [hsk, hsv] by
        Entails.of_eq (rr_ptsTo16_split_u64_pair (bucketSlotAddr oldCtrl srcIdx) key val).symm
      have hunf_s := tableBucketsOwn_unfocus oldCtrl entries (idx := srcIdx) hlt_src' (.full key val)
      have hset_s_same : entries.set srcIdx (.full key val) = entries := by
        rw [← hent_src', List.set_getElem_self]
      rw [hset_s_same] at hunf_s
      dsimp only [BucketSlotOwn] at hunf_s
      ipm have hOldB consuming [hSrcS, hOldH] by Entails.of_eq hunf_s
      wp_steps
      have hfx_eq : (key * Pure.FX_SEED) ^^^ ((key * Pure.FX_SEED) >>> 32) = Pure.fxHash key := rfl
      try rw [hfx_eq]
      try rw [rr_fxHash_eq]
      have hh1_bv : Pure.fxHash key &&& BitVec.ofNat 64 (2 ^ newK - 1) = BitVec.ofNat 64 h1Pos := by
        rw [rr_and_mask_eq (Pure.fxHash key) hnewK_30, ← hh1_def]
      rw [hh1_bv]
      ipm have [hgrp, hback] consuming hNewC by ptsTo_slice_ro h1Pos 8
      wp_step
      ipm have hNewC from hyp hback with [hyp hgrp]
      wp_steps
      have hword_h1 :
          AsmCore.word64OfBytesLE
            (((Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).drop h1Pos).take 8) 0 =
            Pure.leWord64 (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) h1Pos :=
        rr_asmWord64_take_drop (by omega)
      rw [hword_h1, rr_evalCmltZero8b_eq_pure, rr_cmlt_mirrorCtrlBytes_eq hnewK_2 hlen_acc hh1_lt]
      cases hts : tgtStep with
      | zero =>
        have hpos0 : h1Pos = tgtPos := by
          rw [hh1_def, htgtPos_def]; dsimp only [hash]; rw [hts, Pure.probeGroupPos_zero]
        have hm8_0 : rrGroupSpecialMask accEntries h1Pos = tgtM8 := by
          dsimp only [tgtM8]; rw [hpos0]
        have hexp_ne : Pure.expandByteMask (rrGroupSpecialMask accEntries h1Pos) ≠ 0#64 := by
          rw [hm8_0]; intro hz; exact htgtM8_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
        wp_branch hz
        · exfalso; exact hexp_ne (eq_of_beq hz)
        · rw [hm8_0, hpos0]
          ipm goal apply by hblk38
          ipm frame [hOldB, hOldC, hNewB, hNewC, hF]
      | succ remSteps =>
        have hm8_0 : rrGroupSpecialMask accEntries h1Pos = 0#8 := by
          apply BitVec.eq_of_getLsbD_eq; intro l hl
          unfold rrGroupSpecialMask
          rw [Pure.packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
          have h0 : h1Pos = Pure.probeGroupPos hash (2 ^ newK) 0 := by
            rw [hh1_def, Pure.probeGroupPos_zero]
          rw [h0, htgt_prev 0 l (by omega) hl]
        have hexp0 : Pure.expandByteMask (rrGroupSpecialMask accEntries h1Pos) = 0#64 := by
          rw [hm8_0]; rfl
        wp_branch hz
        · wp_steps
          wp_jump
          rw [show BitVec.zeroExtend 64 8#32 = BitVec.ofNat 64 (8 * (0 + 1)) from rfl]
          have hprobe := resize_dst_probe_loop_wp (onExit := onExit) (cfg := cfg)
            (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
            (Frame := TableBucketsOwn oldCtrl entries ∗
              ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
              TableBucketsOwn newCtrl accEntries ∗ Frame)
            oldCtrl newCtrl mapPtr newFcBv itemsBv oldMaskBv oldBucketsBv
            (oldCtrl - (BitVec.ofNat 64 srcIdx <<< 4)) (Pure.expandHighBitMask m8')
            (BitVec.ofNat 64 base') (oldCtrl + BitVec.ofNat 64 base')
            (BitVec.ofNat 64 (remItems' + 1)) key newK tgtStep accEntries
            hnewK_3 hnewK_30 hlen_acc htgt_lt htgt_some htgt_prev
            (by
              ipm enter as [hNC, [hOB, [hOC, [hNB, hFr]]]]
              rw [← htgtPos_def]
              ipm goal apply by hblk38
              ipm frame [hOB, hOC, hNB, hNC, hFr])
            remSteps 0 (by omega)
          rw [Pure.probeGroupPos_zero, ← hh1_def] at hprobe
          ipm goal apply by hprobe
          ipm frame [hNewC, hOldB, hOldC, hNewB, hF]
        · exfalso; rw [hexp0] at hz; simp at hz
    -- Block 35: if `mask64 ≠ 0` -> Block 37, else -> Block 36 (`resize_advance_loop_wp`)
    ipm enter as [hOldB, [hOldC, [hNewB, [hNewC, hF]]]]
    wp_steps
    by_cases hm8_0 : m8 = 0#8
    · subst hm8_0
      wp_branch hne
      · exfalso; simp [Pure.expandHighBitMask] at hne
      · have hbase_le : base ≤ 2 ^ k0 := by
          have ⟨_, hlt16, _⟩ := ResizeScanInv_advance_group hinv
          omega
        have hbase_div8 : 8 * ((2 ^ k0 - base) / 8) = 2 ^ k0 - base := by
          have hdiv_base : base % 8 = 0 := hinv.2.2.2.2.2.2.2.1
          have ⟨hk3, _, _⟩ := ResizeScanInv_advance_group hinv
          have hdiv_pow : 2 ^ k0 % 8 = 0 := by
            obtain ⟨d, rfl⟩ : ∃ d, k0 = d + 3 := ⟨k0 - 3, by omega⟩
            rw [Nat.pow_add]; omega
          omega
        ipm goal apply by resize_advance_loop_wp
          (Frame := TableBucketsOwn oldCtrl entries ∗ TableBucketsOwn newCtrl accEntries ∗
            ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗ Frame)
          oldCtrl newCtrl mapPtr newFcBv itemsBv oldMaskBv oldBucketsBv k0 newK (remItems' + 1)
          entries mapM accEntries mAcc
          (fun base' m8' hm8_ne hinv' => by
            ipm enter as [hOC, [hOB, [hNB, [hNC, hFr]]]]
            ipm goal apply by hblk37 base' m8' hm8_ne hinv'
            ipm frame [hOB, hOC, hNB, hNC, hFr])
          ((2 ^ k0 - base) / 8) base (by omega) hinv
        ipm frame [hOldC, hOldB, hNewB, hNewC, hF]
    · have hexp_ne : Pure.expandHighBitMask m8 ≠ 0#64 := fun hz =>
        hm8_0 ((Pure.expandHighBitMask_eq_zero_iff m8).mp hz)
      wp_branch hne
      · ipm goal apply by hblk37 base m8 hm8_0 hinv
        ipm frame [hOldB, hOldC, hNewB, hNewC, hF]
      · exfalso; exact hexp_ne (by simpa [bne_iff_ne] using hne)

/-- Full `resize` branch starting at Block 30: allocates new `2^newK`-bucket table, clears control
    bytes via `memset`, migrates items if `mapM.length > 0`, updates `mapPtr` and frees old table. -/
theorem resize_entry_wp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    (mapPtr x3Bv : BitVec 64) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (mapM : CliMap)
    (newK netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hnewK_2 : 2 ≤ newK) (hnewK_30 : newK ≤ 30)
    (hnewK_rel : (entries = [] ∧ newK = 2) ∨
      (∃ k0, 2 ≤ k0 ∧ k0 ≤ 29 ∧ entries.length = 2 ^ k0 ∧ newK = k0 + 1))
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hinv_old : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hbud_old : liveTableCost entries ≤ liveUsed)
    (hbud_fit : liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)) ≤ netBudget)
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
    let oldBuckets := if entries = [] then 1#64 else BitVec.ofNat 64 entries.length
    (ctx ∗ rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn m.Block h entries ∗
      ta.Pool netBudget liveUsed (liveTableCount entries) sc) ⊢
      VDec.V2.wpBlock onExit cfg hbReserveRehashIR allocaBase post 30
        [.i64 (BitVec.ofNat 64 (2 ^ newK)), .i64 x3Bv, .i64 mapPtr,
         .i64 (BitVec.ofNat 64 mapM.length), .i64 h.bucketMask, .i64 oldBuckets] tailPost := by
  intro mcs cfg oldBuckets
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
  have hnoallocV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr rustNoAllocShimSym) rrNoAllocShimCallSpec :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (rust_no_alloc_shim_in_ctx hpl_app hshim_noalloc)
  have hallocV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr rustAllocSym)
      (rrAllocTableCallSpec ta.Pool m.Block netBudget liveUsed (liveTableCount entries) sc m.mallocStackNeed) :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (rust_alloc_table_ok m ta netBudget liveUsed (liveTableCount entries) sc
        hpl_rs hpl_app hshim_alloc hrdl_alloc hm_ctx)
  have hmemsetV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memset") rrMemsetUninitCallSpec :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      hmemset
  have hsym0 : cfg.symAddr 0 = pl.symAddr rustAllocSym := hbReserveRehash_symAddr_0 pl mcs
  have hsym2 : cfg.symAddr 2 = pl.symAddr rustNoAllocShimSym := hbReserveRehash_symAddr_2 pl mcs
  have hsym4 : cfg.symAddr 4 = pl.symAddr "memset" := hbReserveRehash_symAddr_4 pl mcs
  have hhdr_open : rawMapHdrOwn mapPtr .full h ⊢
      ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
      ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
      ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
      ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) := Entails.rfl
  ipm enter as [pers hctx, [hhdr, [hOldBack, hpool]]]
  ipm have [hh0, [hh1, [hh2, hh3]]] consuming hhdr by hhdr_open
  -- Block 30: compute `req`, overflow check -> Block 45 unreachable
  wp_steps
  wp_branch hcs
  · exfalso
    simp only [conditionHolds_CS_addPState, decide_eq_true_eq] at hcs
    rw [hadd8_nat, hlsl4_nat] at hcs; omega
  · -- Block 31: `req > 0x7ffffffffffffff8` -> Block 45 unreachable
    wp_steps
    wp_branch hhi
    · exfalso
      simp only [conditionHolds_HI_subPState, decide_eq_true_eq, BitVec.lt_def] at hhi
      rw [hreq_nat] at hhi
      dsimp only [req, Pure.tableAllocBytes] at hhi
      simp only [BitVec.toNat_ofNat] at hhi; omega
    · -- Block 32: call `__rust_no_alloc_shim_is_unstable_v2` then `__rust_alloc(req, 8)`
      wp_steps
      ipm have pers hnoallocSpec consuming hctx by hsym2 ▸ hnoallocV2
      wp_call rrNoAllocShimCallSpec
      ipm ctx clear [hnoallocSpec]
      ipm ctx unfold [rrNoAllocShimCallSpec, CallSpec.fn0_void]
      ipm goal split left []
      · ipm frame!
      ipm intro _
      wp_steps
      ipm have pers hallocSpec consuming hctx by hsym0 ▸ hallocV2
      wp_call (rrAllocTableCallSpec ta.Pool m.Block netBudget liveUsed (liveTableCount entries) sc m.mallocStackNeed)
      · dsimp only [rrAllocTableCallSpec, CallSpec.fn2, CallSig.c, mcs, Nat.max]
        exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _)
      ipm ctx clear [hallocSpec]
      ipm ctx unfold [rrAllocTableCallSpec, CallSpec.fn2, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
      ipm goal split left [hpool]
      · ipm goal split
        · rw [show BitVec.zeroExtend 64 8#32 = 8#64 from rfl, hreq_nat]
          exact ⟨⟨newK, hnewK_2, hnewK_30, rfl⟩, by decide, hlive_lt2, hbud_fit⟩
        · ipm frame [hpool]
      ipm intro newPtr, hAllocPost
      ipm have [pure hptr_pure, hNewUninit, hNewBlk, hpool'] from hyp hAllocPost
      rcases hptr_pure with ⟨hnew_ne, hnew_al, hnew_uva, hnew_u64⟩
      rw [hreq_nat] at hnew_uva hnew_u64 ⊢
      wp_branch hcbz
      · exfalso; exact hnew_ne (eq_of_beq hcbz)
      · -- Block 33: split `ptsToUninit newPtr req`, call `memset(newCtrl, 0xff, buckets + 8)`, load `oldCtrl`
        wp_steps
        let newCtrl := newPtr + BitVec.ofNat 64 (16 * buckets)
        let newMask := BitVec.ofNat 64 (buckets - 1)
        let newFc := BitVec.ofNat 64 (Pure.fullCapacity buckets)
        have hlsl4_eq : (bBv <<< 4) = BitVec.ofNat 64 (16 * buckets) := by
          apply BitVec.eq_of_toNat_eq
          rw [hlsl4_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hnew_ctrl_nat : newCtrl.toNat = newPtr.toNat + 16 * buckets := by
          dsimp only [newCtrl]
          have hu64 : newPtr.toNat + (17 * buckets + 8) ≤ 2 ^ 64 := hnew_u64
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
        have hnew_ctrl_bnd : newCtrl.toNat + (buckets + 8) ≤ 2 ^ 64 := by
          have hu64 : newPtr.toNat + (17 * buckets + 8) ≤ 2 ^ 64 := hnew_u64; omega
        have hsplit := split_fresh_table_uninit newPtr buckets hnew_u64
        ipm have [hNewBuckets, hNewCtrlU] consuming hNewUninit by Entails.of_eq hsplit
        rw [hlsl4_eq]
        ipm have pers hmemsetSpec consuming hctx by hsym4 ▸ hmemsetV2
        wp_call rrMemsetUninitCallSpec
        ipm ctx clear [hmemsetSpec]
        ipm ctx unfold [rrMemsetUninitCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
        rw [hadd8_nat]
        ipm goal split left [hNewCtrlU]
        · ipm goal split
          · exact hnew_ctrl_bnd
          · ipm frame [hNewCtrlU]
        ipm intro _, hMemPost
        ipm have [hNewCtrl, _] from hyp hMemPost
        wp_steps
        have hsub1_eq : bBv - 1#64 = newMask := by
          apply BitVec.eq_of_toNat_eq
          have h1 : (1#64 : BitVec 64) ≤ bBv := by rw [BitVec.le_def, hb_nat]; change 1 ≤ buckets; omega
          dsimp only [newMask]
          rw [BitVec.toNat_sub_of_le h1, hb_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hfc_eq :
            (if ConditionHolds .CC (subPState bBv 9#64) = true
             then bBv - 1#64
             else ((bBv >>> 3) <<< 3) - (bBv >>> 3)) = newFc := by
          simpa [bBv, buckets, newFc] using hw_fullCapacity_pow2 hnewK_2 hnewK_30
        have hff8 : BitVec.truncate 8 (BitVec.zeroExtend 64 255#32) = Pure.TAG_EMPTY := rfl
        have hmir_rep :
            List.replicate (buckets + 8) (BitVec.truncate 8 (BitVec.zeroExtend 64 255#32)) =
              Pure.mirrorCtrlBytes buckets
                ((List.replicate buckets Pure.BucketEntry.empty).map Pure.BucketEntry.ctrlByte) := by
          rw [hff8]
          have h := replicate_tagEmpty_eq_mirrorCtrlBytes hnewK_2
          rwa [List.length_replicate] at h
        rw [hfc_eq, hsub1_eq, hmir_rep]
        have hcost_any : ∀ e : List Pure.BucketEntry, e.length = 2 ^ newK →
            liveTableCost e = Pure.tableAllocCost req := fun e hle => by
          have hne : e ≠ [] := fun hn => by rw [hn] at hle; simp at hle; omega
          simp [liveTableCost, hne, hle, req, buckets]
        by_cases hm0 : mapM.length = 0
        · have hmap_nil : mapM = [] := List.eq_nil_of_length_eq_zero hm0
          have hrep_len : (List.replicate buckets Pure.BucketEntry.empty).length = 2 ^ newK :=
            List.length_replicate
          have hrep_del0 : (List.replicate buckets Pure.BucketEntry.empty).countP Pure.BucketEntry.isDeleted = 0 := by
            rw [List.countP_replicate]; rfl
          have hinv_rep : Pure.SwissTableInv (List.replicate buckets Pure.BucketEntry.empty)
              (Pure.fullCapacity (2 ^ newK) - mapM.length) mapM.length := by
            rw [hm0, Nat.sub_zero]; exact swissTableInv_replicate_empty hnewK_2 hnewK_30
          have href_rep : Pure.RefinesAssocMap (List.replicate buckets Pure.BucketEntry.empty) mapM := by
            rw [hmap_nil]; exact refinesAssocMap_replicate_empty buckets
          have hfc_pos : 0 < Pure.fullCapacity (2 ^ newK) := by
            unfold Pure.fullCapacity; split <;> (try split) <;> omega
          wp_branch hz
          · rw [← hcost_any (List.replicate buckets Pure.BucketEntry.empty) hrep_len]
            ipm goal apply by resize_finish_wp m ta mapPtr newPtr h entries
              (List.replicate buckets Pure.BucketEntry.empty) mapM newK netBudget liveUsed sc
              hpl_rs hpl_app hshim_dealloc hrdl_dealloc hm_ctx hnewK_2 hnewK_30 hrep_len hrep_del0
              hmap_ne hmap_al hmap_bnd hnew_ne hnew_al hnew_uva hnew_u64 hinv_old href_old
              hinv_rep href_rep (by omega) hbud_old
              (by rw [hcost_any _ hrep_len]; exact hbud_fit) hpost
            ipm frame [hctx, hh0, hh1, hh2, hh3, hOldBack, hNewBlk, hNewBuckets, hNewCtrl, hpool']
          · exfalso; rw [hm0] at hz; simp at hz
        · -- `mapM.length > 0`: must be `entries ≠ []`, run Block 34 -> `resize_copy_loop_wp` -> Block 46
          obtain ⟨k0, hk0_2, hk0_29, hlen0, hnewK_eq⟩ :
              ∃ k0, 2 ≤ k0 ∧ k0 ≤ 29 ∧ entries.length = 2 ^ k0 ∧ newK = k0 + 1 := by
            rcases hnewK_rel with ⟨rfl, _⟩ | h
            · exfalso
              have hitems0 : mapM.length = h.items.toNat :=
                (Pure.SwissTableInv_items_eq_length hinv_old href_old).symm
              rcases hinv_old with ⟨_, _, hi0⟩ | ⟨w, _, _, hln, _⟩
              · omega
              · have := Nat.two_pow_pos w; simp at hln; omega
            · exact h
          have hne_ent : entries ≠ [] := fun hn => by
            rw [hn] at hlen0; simp at hlen0
            have := Nat.two_pow_pos k0; omega
          have ⟨hob4, hob30⟩ := pow2_bounds_of_inv hk0_2 (by omega)
          have hitems_lt : mapM.length < 2 ^ 64 := by
            have := Pure.SwissTableInv_items_eq_length hinv_old href_old
            have := h.items.isLt; omega
          have hmlen_ne : BitVec.ofNat 64 mapM.length ≠ 0#64 := fun hz => by
            have h := congrArg BitVec.toNat hz
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hitems_lt] at h
            change mapM.length = 0 at h; omega
          wp_branch hz
          · exfalso; exact hmlen_ne (eq_of_beq hz)
          · ipm have [pure hbp, [hOldBlk, [hOldBuckets, hOldCtrl]]] consuming hOldBack by
              rr_tableBackingOwn_open_nonempty m.Block h entries hne_ent
            rcases hbp with ⟨hmask_eq, hgl_eq_old, hitems_eq_old, hop_ne, hop_al, hoctrl_nat, hop_uva, hop_u64⟩
            rw [hlen0] at hmask_eq hop_ne hop_al hoctrl_nat hop_uva hop_u64 ⊢
            have hcb_old_len :
                (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)).length = 2 ^ k0 + 8 :=
              mirrorCtrlBytes_length (by simp [hlen0]) (pow2_ge4_cases hk0_2)
            -- Block 34: load `*(oldCtrl)`, compute initial `cmgeZero8b &&& 0x8080...`, jump Block 35
            ipm have [hgrp0, hback0] consuming hOldCtrl by ptsTo_slice_ro0 8
            wp_step
            wp_step
            ipm have hOldCtrl from hyp hback0 with [hyp hgrp0]
            wp_steps
            wp_jump
            have hword0 :
                AsmCore.word64OfBytesLE
                  ((Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)).take 8) 0 =
                  Pure.leWord64 (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) 0 := by
              have h := rr_asmWord64_take_drop
                (bs := Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte))
                (off := 0) (by omega)
              rwa [List.drop_zero] at h
            have hseed_eq :
                ((((((0xa95#64 &&& 0xffffffff0000ffff#64) ||| 0x27220000#64) &&&
                      0xffff0000ffffffff#64) ||| 0xc1b700000000#64) &&&
                    0xffffffffffff#64) ||| 0x517c000000000000#64 : BitVec 64) = Pure.FX_SEED := rfl
            rw [hword0, rr_evalCmgeZero8b_eq_pure, hseed_eq,
                show (0x8080808080808080#64 : BitVec 64) = Pure.BITMASK_MASK from rfl,
                rr_cmge_mirrorCtrlBytes_eq hk0_2 hlen0 (by omega)]
            have hscan0 : ResizeScanInv k0 newK entries mapM 0 (rrGroupFullMask entries 0)
                mapM.length (List.replicate (2 ^ newK) Pure.BucketEntry.empty) [] := by
              subst hnewK_eq
              exact ResizeScanInv_of_init hk0_2 hk0_29 hlen0 hinv_old href_old (by omega)
            have hmlen_lt_new : mapM.length < Pure.fullCapacity (2 ^ newK) := by
              have hfc_gt := fullCapacity_double_gt hk0_2 hk0_29
              have hle_fc : mapM.length ≤ Pure.fullCapacity (2 ^ k0) := hscan0.2.2.2.2.2.2.1
              subst hnewK_eq; omega
            have hcopy := resize_copy_loop_wp (onExit := onExit) (cfg := cfg)
              (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
              (Frame := ctx ∗
                ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
                ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
                ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
                ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
                m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
                m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
                ta.Pool netBudget (liveUsed + Pure.tableAllocCost req) (liveTableCount entries + 1) sc)
              h.ctrl newCtrl mapPtr newFc (BitVec.ofNat 64 mapM.length) h.bucketMask oldBuckets
              k0 newK entries mapM
              (fun accF hlenF hdel0F hinvF hrefF => by
                ipm enter as [hOB, [hOC, [hNB, [hNC, [pers hctx', [hh0', [hh1', [hh2', [hh3', [hOldBlk', [hNewBlk', hpoolF]]]]]]]]]]]
                ipm goal apply by resize_finish_wp m ta mapPtr newPtr h entries accF mapM newK netBudget liveUsed sc
                  hpl_rs hpl_app hshim_dealloc hrdl_dealloc hm_ctx hnewK_2 hnewK_30 hlenF hdel0F
                  hmap_ne hmap_al hmap_bnd hnew_ne hnew_al hnew_uva hnew_u64 hinv_old href_old
                  hinvF hrefF hmlen_lt_new hbud_old
                  (by rw [hcost_any accF hlenF]; exact hbud_fit) hpost
                rw [hcost_any accF hlenF]
                ipm frame [hctx', hh0', hh1', hh2', hh3', hNewBlk', hNB, hNC, hpoolF]
                ipm goal apply by rr_tableBackingOwn_close_nonempty m.Block h entries hne_ent
                rw [hlen0]
                ipm goal split
                · exact ⟨hmask_eq, hgl_eq_old, hitems_eq_old, hop_ne, hop_al, hoctrl_nat, hop_uva, hop_u64⟩
                · ipm frame [hOldBlk', hOB, hOC])
              mapM.length 0 (rrGroupFullMask entries 0)
              (List.replicate (2 ^ newK) Pure.BucketEntry.empty) [] hscan0
            rw [BitVec.add_zero] at hcopy
            ipm goal apply by hcopy
            ipm frame [hOldBuckets, hOldCtrl, hNewBuckets, hNewCtrl, hctx, hh0, hh1, hh2, hh3, hOldBlk, hNewBlk, hpool']

end CaseStudies.Hashbrown.Proofs.V2

end

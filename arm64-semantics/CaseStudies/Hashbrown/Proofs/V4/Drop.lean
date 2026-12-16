/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.AllocShims
public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import CaseStudies.Hashbrown.Generated.V4.HbDropV4

/-!
# `hashbrown_drop` Machine Proof & Table Reclamation (`CaseStudies.Hashbrown.Proofs.V4.Drop`)

Proves `hb_drop_ok` (`HashbrownMapOps.drop_ok`) over `hbDropAtom` via ProofLib V4 `Shallow`
(`HbDropV4.hbDrop_lowerSoundWith` + `reaches_materialize_tableBucketsOwn` +
`reaches_of_regionLiftTerm_noTpidrWith` + `world_free_absorb` + `flatSlab_to_ptsToUninit`),
together with reusable view-shift (`|==>`) reclamation lemmas for downstream proofs.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.HbDropV4

/-! ## 1. Reusable Header & Backing-Table Reclamation Lemmas (`|==> ptsToUninit`) -/

/-- Apply a local view shift `A ⊢ |==> B` inside a `Reaches` precondition while preserving `Pre`
    (`ctx ∗ regsOwn rb ∗ ...`) at the front. -/
theorem reaches_bupd_replace {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Pre A B : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ Pre ∗ A) (hupd : A ⊢ |==> B) (hcont : Reaches onExit pc (Pre ∗ B) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hpull (Entails.trans (sepConj_mono_right Pre hupd) (bupd_frame_l Pre B))) hcont

theorem pow2_ge4_cases {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · subst h2; left; decide
  · right; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k); omega

theorem pow2_bounds_of_inv {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    4 ≤ 2 ^ k ∧ 2 ^ k ≤ 2 ^ 30 :=
  ⟨Nat.pow_le_pow_right (by decide : 0 < 2) hk2, Nat.pow_le_pow_right (by decide : 0 < 2) hk30⟩

theorem mirrorCtrlBytes_length {buckets : Nat} {primary : List (BitVec 8)}
    (hlen : primary.length = buckets) (hb : buckets = 4 ∨ 8 ≤ buckets) :
    (Pure.mirrorCtrlBytes buckets primary).length = buckets + 8 := by
  unfold Pure.mirrorCtrlBytes
  rcases hb with rfl | hb8
  · simp [hlen]
  · simp [show buckets ≠ 4 by omega, hlen, Nat.min_eq_left hb8]

theorem ptsToU64_to_uninit (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  unfold ptsToU64
  rw [show (8 : Nat) = (leBytes64 v).length by simp]
  exact ptsTo_uninit_of_full addr (leBytes64 v)

/-- Reclaim a 32-byte `rawMapHdrOwn mapPtr .full h` back into `ptsToUninit mapPtr 32`. -/
theorem rawMapHdrOwn_to_uninit (mapPtr : BitVec 64) (h : RawMapHdr) :
    rawMapHdrOwn mapPtr .full h ⊢ |==> ptsToUninit mapPtr 32 := by
  rw [rawMapHdrOwn_eq_ptsTo, ← rawMapHdrBytes_length h]
  exact ptsTo_uninit_of_full mapPtr (rawMapHdrBytes h)

/-- Reclaim `TableBucketsPrefixOwn ctrl entries n` (`[ctrl - 16*n, ctrl)`) into `ptsToUninit`. -/
theorem tableBucketsPrefixOwn_to_uninit (ctrl : BitVec 64) (entries : List Pure.BucketEntry) :
    ∀ (n : Nat), 16 * n ≤ ctrl.toNat →
      TableBucketsPrefixOwn ctrl entries n ⊢
        |==> ptsToUninit (ctrl - BitVec.ofNat 64 (16 * n)) (16 * n)
  | 0, _ => by
    simp only [TableBucketsPrefixOwn, Nat.mul_zero, BitVec.sub_zero, ptsToUninit_zero]
    exact bupd_intro emp
  | n + 1, hn => by
    dsimp only [TableBucketsPrefixOwn]
    have hctrl64 : ctrl.toNat < 2 ^ 64 := ctrl.isLt
    have hih := tableBucketsPrefixOwn_to_uninit ctrl entries n (by omega)
    have hslot := bucketSlotOwn_to_uninit (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)
    refine Entails.trans (Entails.trans (sepConj_mono hih hslot) (bupd_sepConj _ _)) (bupd_mono ?_)
    have haddr2 :
        (ctrl - BitVec.ofNat 64 (16 * (n + 1))) + BitVec.ofNat 64 16 =
          ctrl - BitVec.ofNat 64 (16 * n) := by
      have hsub1 : (BitVec.ofNat 64 (16 * (n + 1))).toNat = 16 * (n + 1) := Nat.mod_eq_of_lt (by omega)
      have hsub0 : (BitVec.ofNat 64 (16 * n)).toNat = 16 * n := Nat.mod_eq_of_lt (by omega)
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsub1]; exact hn),
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsub0]; omega), hsub1, hsub0]
      change (ctrl.toNat - 16 * (n + 1) + 16) % 2 ^ 64 = ctrl.toNat - 16 * n
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show bucketSlotAddr ctrl n = ctrl - BitVec.ofNat 64 (16 * (n + 1)) from rfl, sepConj_comm,
      ptsToUninit_remerge_eq (outCap := 16 * (n + 1)) (by omega) haddr2 (by omega)]
    exact Entails.rfl

/-- Reclaim `TableBucketsOwn ctrl entries` together with `[ctrl, ctrl + buckets + 8)` holding any
    `(buckets + 8)`-byte control slice into `ptsToUninit (ctrl - 16 * buckets) (17 * buckets + 8)`. -/
theorem allocatedTableRaw_to_uninit (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    (ctrlBytes : List (BitVec 8))
    (hctrl : 16 * entries.length ≤ ctrl.toNat)
    (hreq64 : Pure.tableAllocBytes entries.length ≤ 2 ^ 64)
    (hcb_len : ctrlBytes.length = entries.length + 8) :
    (TableBucketsOwn ctrl entries ∗ ptsTo ctrl .full ctrlBytes) ⊢
      |==> ptsToUninit (ctrl - BitVec.ofNat 64 (16 * entries.length))
        (Pure.tableAllocBytes entries.length) := by
  dsimp only [TableBucketsOwn]
  have hctrl_uninit : ptsTo ctrl .full ctrlBytes ⊢ |==> ptsToUninit ctrl (entries.length + 8) := by
    rw [← hcb_len]; exact ptsTo_uninit_of_full ctrl ctrlBytes
  refine Entails.trans (Entails.trans (sepConj_mono
    (tableBucketsPrefixOwn_to_uninit ctrl entries entries.length hctrl) hctrl_uninit) (bupd_sepConj _ _)) (bupd_mono ?_)
  unfold Pure.tableAllocBytes at hreq64 ⊢
  rw [ptsToUninit_remerge_eq (outCap := 17 * entries.length + 8) hreq64
    (BitVec.sub_add_cancel ctrl (BitVec.ofNat 64 (16 * entries.length))) (by omega)]
  exact Entails.rfl

/-! ## 2. `hashbrown_drop` V4 Shallow Machine Proof (`hb_drop_ok`) -/

private theorem drop_dealloc_base_eq (ctrl : BitVec 64) (buckets : Nat)
    (hb4 : 4 ≤ buckets) (hctrl : 16 * buckets ≤ ctrl.toNat) :
    (ctrl - (BitVec.ofNat 64 (buckets - 1) <<< 4)) - 16#64 =
      ctrl - BitVec.ofNat 64 (16 * buckets) := by
  have hctrl64 : ctrl.toNat < 2 ^ 64 := ctrl.isLt
  have hlsl : (BitVec.ofNat 64 (buckets - 1) <<< 4).toNat = (buckets - 1) * 16 := by
    rw [BitVec.toNat_shiftLeft, show (BitVec.ofNat 64 (buckets - 1)).toNat = buckets - 1 from
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have h16b : (BitVec.ofNat 64 (16 * buckets)).toNat = 16 * buckets := Nat.mod_eq_of_lt (by omega)
  have hle_a : (BitVec.ofNat 64 (buckets - 1) <<< 4) ≤ ctrl := by rw [BitVec.le_def, hlsl]; omega
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_sub_of_le hle_a, hlsl]; change 16 ≤ _; omega),
    BitVec.toNat_sub_of_le hle_a,
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h16b]; exact hctrl), hlsl, h16b]
  change ctrl.toNat - (buckets - 1) * 16 - 16 = ctrl.toNat - 16 * buckets; omega

private theorem abiCallOk_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} (hOk : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx { spec with pre := fun rb => |==> spec.pre rb } := by
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  refine Reaches.bupd_left ?_ (hOk rb cap hsp hcap)
  exact Entails.trans (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ |==> spec.pre rb)
    (by sep_perm) (Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm)))

private def deallocV4Spec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req netBudget liveUsed liveTables : Nat) (sc : Bool) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ⌜(args.getD 0 (.int .w64 0#64)).as64 = ptr ∧ ptr ≠ 0#64 ∧ IsSwissTableReq req ∧
      1 ≤ liveTables ∧ Pure.tableAllocCost req ≤ liveUsed ∧ liveUsed ≤ netBudget⌝ ∗
    (|==> ptsToUninit ptr req) ∗ block ptr req ∗ pool netBudget liveUsed liveTables sc
  post := fun _ _ => pool netBudget (liveUsed - Pure.tableAllocCost req) (liveTables - 1) sc

private def hbDropEnvCtx (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp) (netBudget liveUsed : Nat) (sc : Bool) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym cc spec =>
    sym = 0 ∧ cc = 1 ∧ ∃ ptr req, spec = deallocV4Spec pool block ptr req netBudget liveUsed 1 sc
  callsInd := fun _ _ _ => False

/-- Atom-level proof of `hashbrown_drop` (`hbDropAtom`). -/
theorem hb_drop_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hdrop_code : ctx ⊢ CodeAtomLoaded hbDropAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr hbDropAtom.id) ctx
      (hbDropSpec ta.Pool m.Block mapPtr entries mapM netBudget liveUsed sc m.freeStackNeed) := by
  have hRelOff : ∀ r ∈ hbDropAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x24 := by decide
  have hVen : ctx ⊢ AtomVeneersLoaded hbDropAtom pl :=
    Entails.trans (affine_elim ctx)
      (atomVeneersLoaded_of_relocs fun r hr hk => by rw [hRelOff r hr hk]; exact hpl_app.ven_hb_drop)
  let envCtx := hbDropEnvCtx ta.Pool m.Block netBudget liveUsed sc
  have hLower :=
    hbDrop_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed (fun _ => m.freeStackNeed)
      hdrop_code hVen (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hcc hsig hcall => by
        simp only [hbDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
        rcases hcall with ⟨_, _, ptr, req, rfl⟩
        have hccEq : calleeCc = (hbDrop_ccTable.lookup 1).getD hbDrop_cc := by dsimp only at hcc; rw [hcc]; rfl
        have hsigEq : sig = CallSig.c 3 0 m.freeStackNeed .sysv := by
          rw [hccEq] at hsig
          rw [show callConvToCallSig? ((hbDrop_ccTable.lookup 1).getD hbDrop_cc)
            m.freeStackNeed .sysv = some (CallSig.c 3 0 m.freeStackNeed .sysv) from rfl] at hsig
          exact Option.some.inj hsig.symm
        subst hsigEq; refine ⟨rfl, ?_⟩
        have hz : BitVec.ofInt 64 0 = 0#64 := rfl
        rw [show pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 0 =
            pl.symAddr rustDeallocSym by
          simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hz, BitVec.add_zero, rustDeallocSym]]
        exact fnSpecAt_of_abiCallOk_v4
          (cc := (hbDrop_ccTable.lookup 1).getD hbDrop_cc) (stackNeed := m.freeStackNeed) rfl (Nat.le_refl _)
          (fun rb => by
            have hArgs : readCallConvArgs ((hbDrop_ccTable.lookup 1).getD hbDrop_cc) rb =
                [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
            rw [hArgs]
            simp only [deallocV4Spec, freeTablePoolSpec, List.getD, Val.as64,
              List.getElem?_cons_zero, Option.getD_some]
            refine Entails.trans
              (Q := (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ IsSwissTableReq req ∧ 1 ≤ 1 ∧
                  Pure.tableAllocCost req ≤ liveUsed ∧ liveUsed ≤ netBudget⌝ ∗
                m.Block ptr req ∗ ta.Pool netBudget liveUsed 1 sc) ∗
                (|==> ptsToUninit ptr req)) (by sep_perm) ?_
            exact Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm)))
          (fun _ _ => Entails.rfl)
          (abiCallOk_bupd_pre (rust_dealloc_table_ok m ta ptr req netBudget liveUsed 1 sc
            hpl_rs hpl_app hshim_dealloc hrdl_dealloc hm_ctx)))
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [hbDropSpec, U64MapOwn]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = mapPtr ∧ liveTableCost entries ≤ liveUsed ∧ liveUsed ≤ netBudget⌝ ∗
      (∃ₛ h : RawMapHdr,
        ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
          Pure.RefinesAssocMap entries mapM⌝ ∗
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn m.Block h entries ∗ ta.Pool netBudget liveUsed (liveTableCount entries) sc))
    (by
      refine Entails.trans
        (Q := ⌜rb.x0 = mapPtr ∧ liveTableCost entries ≤ liveUsed ∧ liveUsed ≤ netBudget⌝ ∗
          ((∃ₛ h : RawMapHdr,
            ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
              Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
              Pure.RefinesAssocMap entries mapM⌝ ∗
            rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn m.Block h entries) ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            ta.Pool netBudget liveUsed (liveTableCount entries) sc))) (by sep_perm) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      exact sepExists_elim fun h => Entails.trans (by sep_perm) (sepExists_intro _ h)) ?_
  refine Reaches.pure_left fun ⟨hx0, hcost_le, hlu_le⟩ =>
    Reaches.exists_left fun h => Reaches.pure_left fun ⟨_hne, _hal, hbnd, hinv, _href⟩ => ?_
  let oHdr : Origin := ⟨.mut, ⟨mapPtr, 32⟩⟩
  have hcap' : hbDrop_hints.frameSize + m.freeStackNeed ≤ cap := by
    dsimp only [hbDrop_hints, hbDropSpec] at hcap ⊢; omega
  cases hempty : entries.isEmpty with
  | true =>
    have hnil : entries = [] := List.isEmpty_iff.mp hempty; subst hnil
    unfold TableBackingOwn
    simp only [List.isEmpty_nil, ↓reduceIte, liveTableCost, liveTableCount, Nat.sub_zero]
    refine Reaches.mono_pre
      (P' := ⌜True ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
          h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 8 = 0 ∧ h.ctrl.toNat + 8 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .discarded (List.replicate 8 TAG_EMPTY) ∗
            ta.Pool netBudget liveUsed 0 sc))) (by sep_perm) ?_
    refine Reaches.pure_left fun ⟨_, hmask0, _⟩ => ?_
    let w0 : WorldState SepProp :=
      ⟨mkMem1 oHdr (rawMapHdrBytes h),
       ptsTo h.ctrl .discarded (List.replicate 8 TAG_EMPTY) ∗ ta.Pool netBudget liveUsed 0 sc⟩
    refine reaches_of_regionLiftTerm_noTpidrWith
      (stSpec := sepPropState) (rv := { entry := hbDrop_l2.entry, bodyBlocks := [], exits := [] })
      (pre := fun _ args w => args = [.int .w64 mapPtr] ∧ w = w0) (exitPost := fun _ _ _ => False)
      (hsp := hsp) (hcap := hcap') (hLower := hLower) (hPre := ?_) (hLift := ?_)
    · intro ab _
      rw [show readCallConvArgs hbDrop_cc rb = [.int .w64 rb.x0] from rfl]
      refine Entails.trans ?_ (sepExists_intro _ w0)
      refine pure_sepConj_intro_left ⟨by rw [hx0], rfl⟩ ?_
      rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem1_eq, ← rawMapHdrOwn_eq_ptsTo]
      dsimp only [allocaRes, allocaResAux, hbDrop_l2, w0]; sep_perm
    · intro _ab _ args w F ⟨hargs, hw⟩ _hExit
      subst hargs; subst hw
      wp_erased_steps
      refine wpOps_load_world (s := ⟨0, 8, 8⟩) (o := oHdr) rfl rfl
        ⟨rfl, oHdr, rfl, hbnd, by dsimp only [oHdr]; omega, rfl⟩
        (wellSized_mkMem1 (rawMapHdrBytes_length h)) ?_
      rw [show Val.decodeLE .w64 (w0.mem.readSlice ⟨0, 8, 8⟩) = .int .w64 h.bucketMask from
        show Val.decodeLE .w64 (((rawMapHdrBytes h).drop 8).take 8) = .int .w64 h.bucketMask by
          rw [rawMapHdrBytes_take_8, val_decodeLE_w64], hmask0]
      wp_erased_steps
      refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
      wp_erased_split hbr
      · wp_erased_steps
        refine Entails.trans (sepConj_elim_left _ _) ?_
        rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem1_eq, ← rawMapHdrOwn_eq_ptsTo]
        dsimp only [w0, allocaRes, allocaResAux, hbDrop_l2]
        refine Entails.trans (Q := (ta.Pool netBudget liveUsed 0 sc ∗ rawMapHdrOwn mapPtr .full h) ∗
          ptsTo h.ctrl .discarded (List.replicate 8 TAG_EMPTY)) (by sep_perm) ?_
        refine Entails.trans (sepConj_elim_left _ _) (Entails.trans (sepConj_mono_right _ (rawMapHdrOwn_to_uninit mapPtr h)) ?_)
        refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
        exact Entails.trans (by sep_perm) (sepConj_mono_right emp (retPost_intro fun _ _ => Entails.rfl))
      · simp at hbr
  | false =>
    rcases hinv with ⟨hnil, _⟩ | ⟨k, hk2, hk30, hlen_pow, _⟩
    · simp [hnil] at hempty
    have ⟨hb4, hb_max⟩ := pow2_bounds_of_inv hk2 hk30
    unfold TableBackingOwn; simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    let allocPtr := h.ctrl - BitVec.ofNat 64 (16 * entries.length)
    let req := Pure.tableAllocBytes entries.length
    let oldCtrlBs := Pure.mirrorCtrlBytes entries.length (entries.map Pure.BucketEntry.ctrlByte)
    refine Reaches.mono_pre
      (P' := ⌜h.bucketMask = BitVec.ofNat 64 (entries.length - 1) ∧
          h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
          h.items = BitVec.ofNat 64 h.items.toNat ∧
          allocPtr ≠ 0#64 ∧ allocPtr.toNat % 16 = 0 ∧
          h.ctrl.toNat = allocPtr.toNat + 16 * entries.length ∧
          allocPtr.toNat + req ≤ USER_VA_LIMIT ∧ allocPtr.toNat + req ≤ 2 ^ 64⌝ ∗
        (TableBucketsOwn h.ctrl entries ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rawMapHdrOwn mapPtr .full h ∗
            m.Block allocPtr req ∗ ptsTo h.ctrl .full oldCtrlBs ∗
            ta.Pool netBudget liveUsed (liveTableCount entries) sc))) (by sep_perm) ?_
    refine Reaches.pure_left fun ⟨hmask_eq, _, _, halloc_ne, _, hctrl_nat, _, halloc_bnd64⟩ => ?_
    refine reaches_materialize_tableBucketsOwn h.ctrl entries (by omega) fun bucketsSlab hMatch => ?_
    let oCtrl : Origin := ⟨.mut, ⟨h.ctrl, entries.length + 8⟩⟩
    have hcbLen : oldCtrlBs.length = entries.length + 8 :=
      mirrorCtrlBytes_length (by simp) (hlen_pow ▸ pow2_ge4_cases hk2)
    have hcnt_eq : liveTableCount entries = 1 := by simp [liveTableCount, hempty]
    have hcost_eq : liveTableCost entries = Pure.tableAllocCost req := by simp [liveTableCost, hempty, req]
    let w0 : WorldState SepProp :=
      ⟨mkMem2 oHdr (rawMapHdrBytes h) oCtrl oldCtrlBs,
       bucketsSlab.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
        m.Block allocPtr req ∗ ta.Pool netBudget liveUsed 1 sc⟩
    have hWs0 : w0.mem.WellSized := wellSized_mkMem2 (rawMapHdrBytes_length h) hcbLen
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .full oldCtrlBs ∗
        bucketsSlab.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
        m.Block allocPtr req ∗ ta.Pool netBudget liveUsed 1 sc)) (by rw [hcnt_eq]; sep_perm) ?_
    refine reaches_of_regionLiftTerm_noTpidrWith
      (stSpec := sepPropState) (rv := { entry := hbDrop_l2.entry, bodyBlocks := [], exits := [] })
      (pre := fun _ args w => args = [.int .w64 mapPtr] ∧ w = w0) (exitPost := fun _ _ _ => False)
      (hsp := hsp) (hcap := hcap') (hLower := hLower) (hPre := ?_) (hLift := ?_)
    · intro ab _
      rw [show readCallConvArgs hbDrop_cc rb = [.int .w64 rb.x0] from rfl]
      refine Entails.trans ?_ (sepExists_intro _ w0)
      refine pure_sepConj_intro_left ⟨by rw [hx0], rfl⟩ ?_
      rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, ← rawMapHdrOwn_eq_ptsTo]
      dsimp only [allocaRes, allocaResAux, hbDrop_l2, w0, oHdr, oCtrl, Kind.dq]; sep_perm
    · intro _ab _ args w F ⟨hargs, hw⟩ _hExit
      subst hargs; subst hw
      -- Block 0: load `h.bucketMask` from Origin 0 offset 8
      wp_erased_steps
      refine wpOps_load_world (s := ⟨0, 8, 8⟩) (o := oHdr) rfl rfl
        ⟨rfl, oHdr, rfl, hbnd, by dsimp only [oHdr]; omega, rfl⟩ hWs0 ?_
      rw [show Val.decodeLE .w64 (w0.mem.readSlice ⟨0, 8, 8⟩) = .int .w64 h.bucketMask from
        show Val.decodeLE .w64 (((rawMapHdrBytes h).drop 8).take 8) = .int .w64 h.bucketMask by
          rw [rawMapHdrBytes_take_8, val_decodeLE_w64]]
      wp_erased_steps
      refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
      wp_erased_split hzero
      · have ht := congrArg BitVec.toNat ((eq_of_beq hzero).symm.trans hmask_eq)
        simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      · -- Block 1: load `h.ctrl`, absorb Origin 1 (`ctrl`) + `bucketsSlab` via `world_free_absorb`,
        -- convert via `flatSlab_to_ptsToUninit`, and tail-call `__rust_dealloc`
        wp_erased_steps
        refine wpOps_load_world (s := ⟨0, 0, 8⟩) (o := oHdr) rfl rfl
          ⟨rfl, oHdr, rfl, hbnd, by dsimp only [oHdr]; omega, (BitVec.add_zero mapPtr).symm⟩ hWs0 ?_
        rw [show Val.decodeLE .w64 (w0.mem.readSlice ⟨0, 0, 8⟩) = .int .w64 h.ctrl from
          show Val.decodeLE .w64 (((rawMapHdrBytes h).drop 0).take 8) = .int .w64 h.ctrl by
            rw [rawMapHdrBytes_take_0, val_decodeLE_w64]]
        wp_erased_steps
        have hNwFull : bucketsSlab.base.toNat + (bucketsSlab.len + oCtrl.ext.len + 0) ≤ 2 ^ 64 := by
          rw [hMatch.1, hMatch.2.1]; dsimp only [oCtrl, allocPtr, req, Pure.tableAllocBytes] at halloc_bnd64 ⊢; omega
        let suf : FlatSlab := FlatSlab.ofBytes
          (bucketsSlab.base + BitVec.ofNat 64 (bucketsSlab.len + oCtrl.ext.len)) []
          (by simp only [List.length_nil, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _))
        have hSufInterp : suf.interp (L := AtomSep.IPM.instIpmLogicAtomSep) = emp := by
          change ptsTo suf.base .full suf.toBytes = emp; rw [FlatSlab.ofBytes_toBytes]; exact ptsTo_nil _ .full
        let wEmpty : WorldState SepProp := ⟨w0.mem, emp⟩
        have hAbsorb := world_free_absorb (stSpec := sepPropState) (w := wEmpty) (oid := 1) (o := oCtrl)
          rfl rfl hWs0 bucketsSlab suf
          (by dsimp only [oCtrl]; rw [hMatch.1, hMatch.2.1]; exact (BitVec.sub_add_cancel _ _).symm)
          rfl hNwFull (F := m.Block allocPtr req ∗ ta.Pool netBudget liveUsed 1 sc ∗ F)
        let merged := bucketsSlab.absorb (wEmpty.mem.bytes 1) suf
          (by rw [hWs0 1 oCtrl rfl]; rfl) (by rw [hWs0 1 oCtrl rfl]; exact hNwFull)
        have hMergedLen : merged.len = req := by
          dsimp only [merged, FlatSlab.absorb, FlatSlab.merge, suf, FlatSlab.ofBytes, req, Pure.tableAllocBytes]
          rw [hMatch.2.1, hWs0 1 oCtrl rfl]; dsimp only [oCtrl, List.length_nil]; omega
        have hMergedBase : merged.base = allocPtr := hMatch.1
        have hMergedUninit : merged.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ⊢ |==> ptsToUninit allocPtr req := by
          rw [← hMergedBase, ← hMergedLen]; exact flatSlab_to_ptsToUninit merged
        have hFreedHdr : interp (L := AtomSep.IPM.instIpmLogicAtomSep) (wEmpty.mem.free 1) =
            rawMapHdrOwn mapPtr .full h := by
          rw [rawMapHdrOwn_eq_ptsTo, show interp (L := AtomSep.IPM.instIpmLogicAtomSep) (wEmpty.mem.free 1) =
            (ptsTo mapPtr .full (rawMapHdrBytes h) ∗ emp) from rfl, sepConj_emp]
        refine wpTerm_tailCall_erased (A := arm64V4Arch)
          (spec := deallocV4Spec ta.Pool m.Block allocPtr req netBudget liveUsed 1 sc)
          (F := rawMapHdrOwn mapPtr .full h) ⟨rfl, rfl, allocPtr, req, rfl⟩ ?_ ?_
        · refine Entails.trans
            (Q := interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) sepPropState wEmpty ∗
              (bucketsSlab.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
                suf.interp (L := AtomSep.IPM.instIpmLogicAtomSep)) ∗
              (m.Block allocPtr req ∗ ta.Pool netBudget liveUsed 1 sc ∗ F))
            (by rw [interpWorld_atom_eq, interpWorld_atom_eq, sepPropState_interp, sepPropState_interp, hSufInterp]
                dsimp only [wEmpty, w0]; sep_perm) ?_
          refine Entails.trans hAbsorb ?_
          rw [interpWorld_atom_eq, sepPropState_interp]; dsimp only [WorldState.withMem, wEmpty]; rw [hFreedHdr]
          simp only [deallocV4Spec, envGetList, List.getD, Val.as64]
          refine Entails.trans (Q := (merged.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
            (m.Block allocPtr req ∗ ta.Pool netBudget liveUsed 1 sc ∗ rawMapHdrOwn mapPtr .full h)) ∗ F)
            (by sep_perm) ?_
          refine Entails.trans (sepConj_elim_left _ _) (Entails.trans (sepConj_mono_left _ hMergedUninit) ?_)
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨by rw [hmask_eq]; exact drop_dealloc_base_eq h.ctrl entries.length (by omega) (by omega),
              halloc_ne, ⟨k, hk2, hk30, by dsimp only [req]; rw [hlen_pow]⟩,
              Nat.le_refl 1, hcost_eq ▸ hcost_le, hlu_le⟩ Entails.rfl))
          sep_perm
        · intro _rets
          dsimp only [deallocV4Spec, allocaRes, allocaResAux, hbDrop_l2]; rw [hcost_eq]
          refine Entails.trans (sepConj_mono_right _ (rawMapHdrOwn_to_uninit mapPtr h)) ?_
          refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
          exact Entails.trans (by sep_perm) (sepConj_mono_right emp (retPost_intro fun _ _ => Entails.rfl))

/-- Public symbol-level proof of `hashbrown_drop` matching `HashbrownMapOps.drop_ok`. -/
@[fn_spec "hashbrown_drop"]
theorem hb_drop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hdrop_code : ctx ⊢ CodeAtomLoaded hbDropAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr "hashbrown_drop") ctx
      (hbDropSpec ta.Pool m.Block mapPtr entries mapM netBudget liveUsed sc m.freeStackNeed) := by
  rw [hpl_app.sym_hb_drop]
  exact hb_drop_atom_ok m ta mapPtr entries mapM netBudget liveUsed sc
    hpl_rs hpl_app hdrop_code hshim_dealloc hrdl_dealloc hm_ctx

end CaseStudies.Hashbrown.Proofs.V4

end

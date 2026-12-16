/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V4.ReserveRehash
public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Generated.V4.HbReserveRehashV4
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import CaseStudies.Hashbrown.Proofs.V4.ReserveRehashV4Base
import CaseStudies.Hashbrown.Proofs.V4.ReserveRehashInPlace
import CaseStudies.Hashbrown.Proofs.V4.ReserveRehashResize
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 `Shallow` Machine-Code Proof of `RawTable::reserve_rehash` (`ReserveRehashTop`)

Verifies `reserveRehashAtom` (`RawTable::reserve_rehash(mapPtr, 1, _, 1)`, 284 insns, 51 blocks)
over `Generated.HbReserveRehashV4.hbReserveRehash_l2` via `ProofLib.V4.Shallow`:
- Entry via `reaches_materialize_tableBucketsOwn` + `reaches_of_regionLiftTerm_noTpidr_bupd`
  over `hbReserveRehash_lowerSoundWith` (zero `tpidrOwn` / `SepNoTpidr` boilerplate),
- 2-origin `WorldState SepProp` (`Origin 0 = RawMapHdr`, `Origin 1 = old ctrl`),
- Tombstone-stripping `rehash_in_place_region` in `ReserveRehashInPlace`,
- Backing-table doubling `resize_entry_region` in `ReserveRehashResize`,
- Preserves public `reserve_rehash_one_atom_ok` and `@[fn_spec "..."] reserve_rehash_one_sym_ok`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.HbReserveRehashV4

private theorem mulhU_w64_eq (a b : BitVec 64) :
    evalBinOp .mulhU .w64 a b =
      (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) := by
  dsimp only [evalBinOp, W.bits]
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hmul : a.toNat * b.toNat < 2 ^ 128 := by
    have h1 : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    simpa using h1
  simp only [BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hmul]

public section

/-! ## 1. Top-Level Entry Dispatch & Public Theorems (`reserve_rehash_one_atom_ok`, `reserve_rehash_one_sym_ok`) -/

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
  let mcs := Nat.max m.mallocStackNeed m.freeStackNeed
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    match d.sym with
    | 0 => 0
    | 1 => m.mallocStackNeed
    | 2 => 0
    | 3 => m.freeStackNeed
    | 4 => 0
    | _ => 0
  have hrel_offs : ∀ r ∈ reserveRehashAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset = 0x29c ∨ r.offset = 0x2a8 ∨ r.offset = 0x2d8 ∨ r.offset = 0x3f4 ∨
      r.offset = 0x420 ∨ r.offset = 0x434 ∨ r.offset = 0x464 := by
    have hall : (reserveRehashAtom.relocs.all fun r =>
        !(decide (r.kind = .call26 ∨ r.kind = .jump26)) ||
          decide (r.offset = 0x29c ∨ r.offset = 0x2a8 ∨ r.offset = 0x2d8 ∨ r.offset = 0x3f4 ∨
            r.offset = 0x420 ∨ r.offset = 0x434 ∨ r.offset = 0x464)) = true := by
      decide +kernel
    intro r hr hk
    have h1 := List.all_eq_true.mp hall r hr
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h1
    exact h1.resolve_left (fun h => h hk)
  have hVen : ctx ⊢ AtomVeneersLoaded reserveRehashAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hk => by
      rcases hrel_offs r hr hk with ho | ho | ho | ho | ho | ho | ho <;> rw [ho]
      · exact hpl_app.ven_rehash_shim
      · exact hpl_app.ven_rehash_alloc
      · exact hpl_app.ven_rehash_memset
      · exact hpl_app.ven_rehash_cap_ovf
      · exact hpl_app.ven_rehash_dealloc
      · exact hpl_app.ven_rehash_alloc_err
      · exact hpl_app.ven_rehash_memmove)
  have hCalleeCases : ∀ d ∈ hbReserveRehash_hints.callees,
      d = { sym := 0, target := .sym rustNoAllocShimSym false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } ∨
      d = { sym := 1, target := .sym rustAllocSym false, addend := 0, ccId := 2, stackNeed := 64, flavor := .sysv } ∨
      d = { sym := 2, target := .sym "memset" false, addend := 0, ccId := 3, stackNeed := 32, flavor := .sysv } ∨
      d = { sym := 3, target := .sym rustDeallocSym false, addend := 0, ccId := 4, stackNeed := 64, flavor := .sysv } ∨
      d = { sym := 4, target := .sym "memmove" false, addend := 0, ccId := 3, stackNeed := 32, flavor := .sysv } := by
    have hall : (hbReserveRehash_hints.callees.all fun d =>
        decide (d = { sym := 0, target := .sym rustNoAllocShimSym false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } ∨
          d = { sym := 1, target := .sym rustAllocSym false, addend := 0, ccId := 2, stackNeed := 64, flavor := .sysv } ∨
          d = { sym := 2, target := .sym "memset" false, addend := 0, ccId := 3, stackNeed := 32, flavor := .sysv } ∨
          d = { sym := 3, target := .sym rustDeallocSym false, addend := 0, ccId := 4, stackNeed := 64, flavor := .sysv } ∨
          d = { sym := 4, target := .sym "memmove" false, addend := 0, ccId := 3, stackNeed := 32, flavor := .sysv })) = true := by
      decide +kernel
    intro d hd
    exact of_decide_eq_true (List.all_eq_true.mp hall d hd)
  have hStackLe : ∀ d ∈ hbReserveRehash_hints.callees, calleeStack d ≤ mcs := by
    intro d hd
    rcases hCalleeCases d hd with rfl | rfl | rfl | rfl | rfl <;> dsimp only [calleeStack, mcs]
    · exact Nat.zero_le _
    · exact Nat.le_max_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_max_right _ _
    · exact Nat.zero_le _
  have hSymRes : ∀ s : String, pl.resolveTarget (.sym s false) 0 = pl.symAddr s := fun _ => by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig)
      (spec : V4CallSpec SepProp),
      desc ∈ hbReserveRehash_hints.callees →
      hbReserveRehash_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (rrEnvCtx ta.Pool m.Block).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend) (V4CallSpec.toCallSpec sig spec)) := by
    intro desc calleeCc sig spec hMem hLookup hSig hCall
    rcases hCalleeCases desc hMem with rfl | rfl | rfl | rfl | rfl
    · -- `sym := 0`: `rust_no_alloc_shim` (`ccId := 1`)
      rcases hCall with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · refine ⟨rfl, ?_⟩; rw [hSymRes]
        have hCc : calleeCc = (hbReserveRehash_ccEntries[1]!).2 :=
          (Option.some.inj ((show hbReserveRehash_ccTable.lookup 1 = some (hbReserveRehash_ccEntries[1]!).2 by
            decide +kernel).symm.trans hLookup)).symm
        subst hCc
        exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl 0)
          (fun _ => affine_elim _) (fun _ _ => pure_intro rfl)
          (rust_no_alloc_shim_in_ctx hpl_app hshim_noalloc)
      · cases h
      · cases h
      · cases h
      · cases h
    · -- `sym := 1`: `rust_alloc` (`ccId := 2`)
      rcases hCall with ⟨h, _⟩ | ⟨_, _, nb, lu, lt, sc', rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · cases h
      · refine ⟨rfl, ?_⟩; rw [hSymRes]
        have hCc : calleeCc = (hbReserveRehash_ccEntries[2]!).2 :=
          (Option.some.inj ((show hbReserveRehash_ccTable.lookup 2 = some (hbReserveRehash_ccEntries[2]!).2 by
            decide +kernel).symm.trans hLookup)).symm
        subst hCc
        exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (rust_alloc_table_ok m ta nb lu lt sc' hpl_rs hpl_app hshim_alloc hrdl_alloc hm_ctx)
      · cases h
      · cases h
      · cases h
    · -- `sym := 2`: `memset` (`ccId := 3`)
      rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · cases h
      · cases h
      · refine ⟨rfl, ?_⟩; rw [hSymRes]
        have hCc : calleeCc = (hbReserveRehash_ccEntries[3]!).2 :=
          (Option.some.inj ((show hbReserveRehash_ccTable.lookup 3 = some (hbReserveRehash_ccEntries[3]!).2 by
            decide +kernel).symm.trans hLookup)).symm
        subst hCc
        exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl 0)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemset
      · cases h
      · cases h
    · -- `sym := 3`: `rust_dealloc` (`ccId := 4`, via `fnSpecAt_of_abiCallOk_v4_bupd`)
      rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ptr, req, nb, lu, lt, sc', rfl⟩ | ⟨h, _⟩
      · cases h
      · cases h
      · cases h
      · refine ⟨rfl, ?_⟩; rw [hSymRes]
        have hCc : calleeCc = (hbReserveRehash_ccEntries[4]!).2 :=
          (Option.some.inj ((show hbReserveRehash_ccTable.lookup 4 = some (hbReserveRehash_ccEntries[4]!).2 by
            decide +kernel).symm.trans hLookup)).symm
        subst hCc
        refine fnSpecAt_of_abiCallOk_v4_bupd hSig (Nat.le_refl _) ?_
          (fun _ _ => pure_sepConj_intro_left rfl Entails.rfl)
          (rust_dealloc_table_ok m ta ptr req nb lu lt sc' hpl_rs hpl_app hshim_dealloc hrdl_dealloc hm_ctx)
        intro rb
        dsimp only [rrDeallocTableBupdV4Spec, freeTablePoolSpec, readCallConvArgs]
        refine pure_sepConj_elim_left fun hP => ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine bupd_mono ?_
        exact pure_sepConj_intro_left hP Entails.rfl
      · cases h
    · -- `sym := 4`: `memmove` (`ccId := 3`, via `fnSpecAt_memmoveSummary_sameOrigin`)
      rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, st, oid, offD, offS, n, o, ho, hMut, hNw, hOrd, hEnd, hWs, rfl⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · refine ⟨rfl, ?_⟩; rw [hSymRes]
        have hCc : calleeCc = (hbReserveRehash_ccEntries[3]!).2 :=
          (Option.some.inj ((show hbReserveRehash_ccTable.lookup 3 = some (hbReserveRehash_ccEntries[3]!).2 by
            decide +kernel).symm.trans hLookup)).symm
        subst hCc
        exact fnSpecAt_memmoveSummary_sameOrigin hSig (fun _ => rfl) (fun _ => rfl)
          3 st oid offD offS n o ho hMut hNw hOrd hEnd hWs hmemmove
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr reserveRehashAtom.id) ctx
      (rrEnvCtx ta.Pool m.Block) hbReserveRehash_cc (hbReserveRehash_hints.frameSize + mcs)
      .sysv hbReserveRehash_l2 :=
    fun tp rb' cap' post tailPost hsp' hcap' =>
      let ⟨ab, _, hR⟩ := hbReserveRehash_lowerSoundWith onExit pl ctx (rrEnvCtx ta.Pool m.Block)
        mcs calleeStack hcode hVen hStackLe hCalls tp rb' cap' post tailPost hsp' hcap'
      ⟨ab, hR⟩
  have hFrameSize : hbReserveRehash_hints.frameSize = 96 := rfl
  have hAllocNil : hbReserveRehash_l2.allocas = [] := rfl
  have hArgsEq : ∀ rb : MachineRegs,
      readCallConvArgs hbReserveRehash_cc rb =
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] := fun _ => rfl
  rw [AbiCallOk.def_iff]
  intro rb capStk hsp hcapStk
  dsimp only [reserveRehashOneSpec] at hcapStk ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = mapPtr ∧ rb.x1 = 1#64 ∧ rb.x3 = 1#64 ∧
            (entries = [] ∨
              entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
                Pure.fullCapacity entries.length) ∧
            InsertBudgetOk entries k mapM netBudget liveUsed⌝ ∗
           (U64MapOwn m.Block mapPtr entries mapM ∗
             (ctx ∗ regsOwn rb ∗ StackBelow rb.sp capStk ∗
               ta.Pool netBudget liveUsed (liveTableCount entries) sc)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx3, hfull_or_nil, hbud⟩ => ?_
  refine Reaches.mono_pre (sepConj_mono_left _ (rr_u64MapOwn_open m.Block mapPtr entries mapM)) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun h => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hmap_ne, hmap_al, hmap_bnd, hinv_old, href_old⟩ => ?_
  have hitems_len : mapM.length = h.items.toNat :=
    (Pure.SwissTableInv_items_eq_length hinv_old href_old).symm
  have hitems_bv : h.items = BitVec.ofNat 64 mapM.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hitems_len, Nat.mod_eq_of_lt h.items.isLt]
  have hitems_lt_u64 : h.items.toNat + 1 < 2 ^ 64 := by
    rcases hinv_old with ⟨_, _, hi0⟩ | ⟨k0, hk0_2, hk0_30, _, _, hcap, _, _⟩
    · omega
    · have ⟨_, hb30⟩ := pow2_bounds_of_inv hk0_2 hk0_30
      have hfc_le := rr_fullCapacity_le (2 ^ k0); omega
  let outPost : SepProp := rrPost ta.Pool m.Block mapPtr entries mapM netBudget liveUsed sc
  have hpost_bupd :
      outPost ⊢ |==> (∀ₛ rb' : MachineRegs,
        ⌜readCallConvRets hbReserveRehash_cc rb' = [.int .w64 0xffffffffffffffff#64]⌝ -∗ outPost) :=
    Entails.trans (sepForall_intro fun _ => sepImp_intro (sepConj_elim_left _ _)) (bupd_intro _)
  by_cases hent_nil : entries = []
  · -- Empty table (`entries = []`): Origin 0 = `hdr`, Origin 1 = `.immut .discarded` 8B ctrl → `resize_entry_region` (`newK = 2`)
    subst hent_nil
    refine Reaches.mono_pre
      (P' := TableBackingOwn m.Block h [] ∗
        (rawMapHdrOwn mapPtr .full h ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp capStk ∗
          ta.Pool netBudget liveUsed (liveTableCount ([] : List Pure.BucketEntry)) sc))
      (by sep_perm) ?_
    refine Reaches.mono_pre (sepConj_mono_left _ (rr_tableBackingOwn_nil_facts m.Block h)) ?_
    rw [sepConj_assoc]
    refine Reaches.pure_left fun ⟨hmask0, hgl0, hitems0⟩ => ?_
    have hm0_len : mapM.length = 0 := by rw [hitems_len, hitems0]; rfl
    let o1 : Origin := ⟨.immut .discarded, ⟨h.ctrl, 8⟩⟩
    let w0 : WorldState SepProp :=
      ⟨mkMem2 ⟨.mut, ⟨mapPtr, 32⟩⟩ (rawMapHdrBytes h) o1 (List.replicate 8 Pure.TAG_EMPTY),
       ta.Pool netBudget liveUsed (liveTableCount ([] : List Pure.BucketEntry)) sc⟩
    have hws0 : w0.mem.WellSized := wellSized_mkMem2 (rawMapHdrBytes_length h) (by simp [o1])
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp capStk ∗
        (rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .discarded (List.replicate 8 Pure.TAG_EMPTY) ∗
          ta.Pool netBudget liveUsed (liveTableCount ([] : List Pure.BucketEntry)) sc))
      (by
        have hro : TableBackingOwn m.Block h [] ⊢ ptsTo h.ctrl .discarded (List.replicate 8 Pure.TAG_EMPTY) := by
          unfold TableBackingOwn; exact sepConj_elim_right _ _
        refine Entails.trans (sepConj_mono_left _ hro) (by sep_perm)) ?_
    refine reaches_of_regionLiftTerm_noTpidr_bupd (stSpec := sepPropState)
      (stackNeed := hbReserveRehash_hints.frameSize + mcs)
      (rv := { entry := 0, bodyBlocks := List.range 51, exits := [] })
      (pre := fun args w =>
        args = [.int .w64 mapPtr, .int .w64 1#64, .int .w64 rb.x2, .int .w64 1#64] ∧ w = w0)
      (exitPost := fun _ _ _ => False)
      hAllocNil rfl rfl hsp (by rw [hFrameSize]; dsimp only [mcs]; omega) hLower
      (by
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨by rw [hArgsEq, hx0, hx1, hx3], rfl⟩ ?_
        rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, rawMapHdrOwn_eq_ptsTo]
        dsimp only [w0, o1, Kind.dq]; sep_perm)
      fun ab args w F ⟨hargs, hw⟩ _ => ?_
    subst hargs; subst hw
    have ho0 : w0.mem.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩) := rfl
    -- Block 0: load `items` from Origin 0 off 24
    rr_enter rr_l2_blk0
    rr_steps
    refine rr_load_hdr64 (w := w0) (off := 24) (v := h.items) ho0 rfl hmap_bnd (by omega) hws0
      (by change Val.decodeLE .w64 (((rawMapHdrBytes h).drop 24).take 8) = _
          rw [rawMapHdrBytes_take_24, val_decodeLE_w64]) ?_
    rr_steps
    rr_condBr
    · intro hovf; exfalso
      have hge : 2 ^ 64 ≤ h.items.toNat + (1#64 : BitVec 64).toNat := of_decide_eq_true hovf
      change 2 ^ 64 ≤ h.items.toNat + 1 at hge; omega
    · -- Block 1: load `bucketMask` from Origin 0 off 8 → `mask = 0` → Block 2 → Block 3 → `resize_entry_region`
      intro _
      rr_enter rr_l2_blk1
      rr_steps
      refine rr_load_hdr64 (w := w0) (off := 8) (v := h.bucketMask) ho0 rfl hmap_bnd (by omega) hws0
        (by change Val.decodeLE .w64 (((rawMapHdrBytes h).drop 8).take 8) = _
            rw [rawMapHdrBytes_take_8, val_decodeLE_w64]) ?_
      rr_steps
      rw [hmask0, hitems0]
      rr_condBr
      · intro hls; exfalso; revert hls; decide
      · intro _
        rr_enter rr_l2_blk2
        rr_steps
        rr_condBr
        · intro hge15; exfalso; revert hge15; decide
        · intro _
          rr_enter rr_l2_blk3
          rr_steps
          rr_br
          have hcost4 : Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ 2)) = 0 := by decide
          have hres := resize_entry_region (ab := ab)
            (post := fun rets => |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets hbReserveRehash_cc rb' = rets⌝ -∗ outPost))
            (tailPost := fun rets => |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets hbReserveRehash_cc rb' = rets⌝ -∗ outPost))
            (onExit := fun out _ => onExit out)
            mapPtr 1#64 h [] mapM 2 netBudget liveUsed sc o1 none
            (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)
            hmap_ne hmap_al hmap_bnd hinv_old href_old hbud.1
            (by rw [hcost4, Nat.add_zero]; exact hbud.2.1)
            (Or.inl ⟨rfl, hmask0, hgl0, hitems0, rfl, rfl⟩)
            hpost_bupd w0 F rfl rfl (fun k' hln => by have := Nat.two_pow_pos k'; simp at hln; omega) hws0 rfl
          simp only [↓reduceIte, rzBlk30Args] at hres
          rw [hmask0, hm0_len] at hres
          exact hres
  · -- Non-empty table (`entries.length = 2 ^ k0`): materialize `TableBucketsOwn` → `oldSlab : FlatSlab`!
    obtain ⟨k0, hk0_2, hk0_30, hlen0, _, hcap_old, _, _⟩ :
        ∃ k0 : Nat, 2 ≤ k0 ∧ k0 ≤ 30 ∧ entries.length = 2 ^ k0 ∧
          h.items.toNat = entries.countP Pure.BucketEntry.isFull ∧
          h.items.toNat + entries.countP Pure.BucketEntry.isDeleted + h.growthLeft.toNat =
            Pure.fullCapacity (2 ^ k0) ∧
          (entries.filterMap Pure.BucketEntry.key?).Nodup ∧ True := by
      rcases hinv_old with ⟨hnil, _, _⟩ | ⟨k0, hk2, hk30, hln, hfi, hcs, hnd, _⟩
      · exact False.elim (hent_nil hnil)
      · exact ⟨k0, hk2, hk30, hln, hfi, hcs, hnd, trivial⟩
    have ⟨hob4, hob30⟩ := pow2_bounds_of_inv hk0_2 hk0_30
    have hfc_lt := rr_fullCapacity_pow2_lt_u64 hk0_2 hk0_30
    have hfc_le_pow := rr_fullCapacity_le (2 ^ k0)
    refine Reaches.mono_pre
      (P' := TableBackingOwn m.Block h entries ∗
        (rawMapHdrOwn mapPtr .full h ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp capStk ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc))
      (by sep_perm) ?_
    refine Reaches.mono_pre (sepConj_mono_left _ (rr_tableBackingOwn_open_nonempty m.Block h entries hent_nil)) ?_
    rw [sepConj_assoc]
    refine Reaches.pure_left fun ⟨hmask_eq, hgl_eq, hitems_eq, hop_ne, hop_al, hoctrl_nat, hop_uva, hop_u64⟩ => ?_
    rw [hlen0] at hmask_eq hop_ne hop_al hoctrl_nat hop_uva hop_u64 ⊢
    have hctrl_ge : 16 * entries.length ≤ h.ctrl.toNat := by rw [hlen0]; omega
    have hcb_len : (ctrlBytesOf k0 entries).length = 2 ^ k0 + 8 :=
      mirrorCtrlBytes_length (by simp [hlen0]) (pow2_ge4_cases hk0_2)
    -- Materialize `TableBucketsOwn h.ctrl entries` into `oldSlab : FlatSlab`!
    refine Reaches.mono_pre
      (P' := TableBucketsOwn h.ctrl entries ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp capStk ∗
          rawMapHdrOwn mapPtr .full h ∗
          ptsTo h.ctrl .full (ctrlBytesOf k0 entries) ∗
          m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc))
      (by sep_perm) ?_
    refine reaches_materialize_tableBucketsOwn h.ctrl entries hctrl_ge fun oldSlab hOldSlab => ?_
    let o1 : Origin := ⟨.mut, ⟨h.ctrl, 2 ^ k0 + 8⟩⟩
    let Urest : SepProp :=
      m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
      ta.Pool netBudget liveUsed (liveTableCount entries) sc
    let w0 : WorldState SepProp :=
      ⟨mkMem2 ⟨.mut, ⟨mapPtr, 32⟩⟩ (rawMapHdrBytes h) o1 (ctrlBytesOf k0 entries),
       Urest ∗ oldSlab.interp (L := rrAtomIpm)⟩
    have hws0 : w0.mem.WellSized := wellSized_mkMem2 (rawMapHdrBytes_length h) hcb_len
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp capStk ∗
        (rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .full (ctrlBytesOf k0 entries) ∗
          Urest ∗ oldSlab.interp (L := rrAtomIpm)))
      (by dsimp only [Urest]; sep_perm) ?_
    refine reaches_of_regionLiftTerm_noTpidr_bupd (stSpec := sepPropState)
      (stackNeed := hbReserveRehash_hints.frameSize + mcs)
      (rv := { entry := 0, bodyBlocks := List.range 51, exits := [] })
      (pre := fun args w =>
        args = [.int .w64 mapPtr, .int .w64 1#64, .int .w64 rb.x2, .int .w64 1#64] ∧ w = w0)
      (exitPost := fun _ _ _ => False)
      hAllocNil rfl rfl hsp (by rw [hFrameSize]; dsimp only [mcs]; omega) hLower
      (by
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨by rw [hArgsEq, hx0, hx1, hx3], rfl⟩ ?_
        rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, rawMapHdrOwn_eq_ptsTo]
        dsimp only [w0, o1, Kind.dq]; sep_perm)
      fun ab args w F ⟨hargs, hw⟩ _ => ?_
    subst hargs; subst hw
    have ho0 : w0.mem.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩) := rfl
    -- Block 0: load `items` from Origin 0 off 24
    rr_enter rr_l2_blk0
    rr_steps
    refine rr_load_hdr64 (w := w0) (off := 24) (v := h.items) ho0 rfl hmap_bnd (by omega) hws0
      (by change Val.decodeLE .w64 (((rawMapHdrBytes h).drop 24).take 8) = _
          rw [rawMapHdrBytes_take_24, val_decodeLE_w64]) ?_
    rr_steps
    rr_condBr
    · intro hovf; exfalso
      have hge : 2 ^ 64 ≤ h.items.toNat + (1#64 : BitVec 64).toNat := of_decide_eq_true hovf
      change 2 ^ 64 ≤ h.items.toNat + 1 at hge; omega
    · -- Block 1: load `bucketMask` from Origin 0 off 8, compare `items + 1 ≤ fc / 2`
      intro _
      rr_enter rr_l2_blk1
      rr_steps
      refine rr_load_hdr64 (w := w0) (off := 8) (v := h.bucketMask) ho0 rfl hmap_bnd (by omega) hws0
        (by change Val.decodeLE .w64 (((rawMapHdrBytes h).drop 8).take 8) = _
            rw [rawMapHdrBytes_take_8, val_decodeLE_w64]) ?_
      rr_steps
      have hitems_le_fc : mapM.length ≤ Pure.fullCapacity (2 ^ k0) := by omega
      have hadd1_items : BitVec.ofNat 64 mapM.length + 1#64 = BitVec.ofNat 64 (mapM.length + 1) := by
        rw [← BitVec.ofNat_add]
      have hmask_add1 : BitVec.ofNat 64 (2 ^ k0 - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k0) := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      have hfc_hw := rr_fullCapacity_mask_hw hk0_2 hk0_30
      have hhalf_eq :
          BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) >>> 1 =
            BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
      have hfc_cond :
          (if (BitVec.ofNat 64 (2 ^ k0 - 1)).ult 8#64 = true then BitVec.ofNat 64 (2 ^ k0 - 1)
           else (BitVec.ofNat 64 (2 ^ k0) >>> 3 <<< 3) - (BitVec.ofNat 64 (2 ^ k0) >>> 3)) =
            BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) := by
        have h2 := hfc_hw.2; rw [hmask_add1] at h2
        by_cases hlt : BitVec.ofNat 64 (2 ^ k0 - 1) < 8#64
        · simp only [BitVec.ult_iff_lt, hlt, ↓reduceIte] at h2 ⊢; exact h2
        · simp only [BitVec.ult_iff_lt, hlt, ↓reduceIte] at h2 ⊢; exact h2
      rw [hmask_eq, hitems_bv, hadd1_items, hmask_add1, hfc_cond, hhalf_eq]
      by_cases hrehash_fit : mapM.length + 1 ≤ Pure.fullCapacity (2 ^ k0) / 2
      · -- `rehash_in_place` branch → Block 4 (`rehash_in_place_region`)
        have hls_t :
            (BitVec.ofNat 64 (mapM.length + 1)).ule (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) / 2)) = true := by
          rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact hrehash_fit
        rr_condBr
        · intro _
          exact rehash_in_place_region mapPtr h entries mapM oldSlab k0 netBudget liveUsed sc
            hk0_2 hk0_30 hlen0 hmap_ne hmap_al hmap_bnd hmask_eq hitems_eq hop_ne hop_al
            hoctrl_nat hop_uva hop_u64 hOldSlab hinv_old href_old hbud.2.1 hbud.1 hrehash_fit
            hpost_bupd (Entails.of_eq (bupd_trans _)) _ w0 F
            ⟨rfl, rfl, rfl, rfl, hws0, rfl⟩ (fun _ _ _ h => by simp at h)
        · intro hls; exfalso; rw [hls_t] at hls; exact Bool.noConfusion hls
      · -- `resize` branch → Block 2 → (27/28/29 or 3) → Block 30 (`resize_entry_region`)
        have hls_f :
            (BitVec.ofNat 64 (mapM.length + 1)).ule (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) / 2)) = false := by
          rw [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact hrehash_fit
        rr_condBr
        · intro hls; exfalso; rw [hls_f] at hls; exact Bool.noConfusion hls
        · intro _
          have hfull_del :
              entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
                Pure.fullCapacity entries.length := by
            rcases hfull_or_nil with rfl | hfd
            · exact False.elim (hent_nil rfl)
            · exact hfd
          have hcnt_full : entries.countP Pure.BucketEntry.isFull = mapM.length := by
            rw [hitems_len]; exact (Pure.SwissTableInv_items_eq_countP_full hinv_old).symm
          obtain ⟨hlen_29, hbud_dbl⟩ :=
            hbud.2.2 (by rw [hlen0, hcnt_full]; omega) hent_nil hfull_del
          have hk0_29 : k0 ≤ 29 := by
            by_cases hk29 : k0 ≤ 29
            · exact hk29
            · exfalso
              have : 2 ^ 30 ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              rw [hlen0] at hlen_29; omega
          have hdbl_pow : 2 * entries.length = 2 ^ (k0 + 1) := by
            rw [hlen0, Nat.pow_succ, Nat.mul_comm]
          rw [hdbl_pow] at hbud_dbl
          rr_enter rr_l2_blk2
          rr_steps
          have hfc_add1 :
              BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) + 1#64 =
                BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) := by
            rw [← BitVec.ofNat_add]
          have hcsinc_eq :
              (if (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) + 1#64).ule (BitVec.ofNat 64 (mapM.length + 1)) = true
               then BitVec.ofNat 64 (mapM.length + 1)
               else BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) + 1#64) =
                BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) := by
            split
            · rename_i hle
              rw [hfc_add1, BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hle
              exact congrArg (BitVec.ofNat 64) (by omega)
            · exact hfc_add1
          rw [hcsinc_eq]
          have hob_eq : BitVec.ofNat 64 (2 ^ k0) = (if entries = [] then 1#64 else BitVec.ofNat 64 entries.length) := by
            simp only [hent_nil, ↓reduceIte, hlen0]
          have hCallResize :
              (interpWorld (L := rrAtomIpm) sepPropState w0 ∗ F) ⊢
                rrWpBlock (rrEnvCtx ta.Pool m.Block) ab
                  (fun rets => |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets hbReserveRehash_cc rb' = rets⌝ -∗ outPost))
                  (fun rets => |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets hbReserveRehash_cc rb' = rets⌝ -∗ outPost))
                  (fun out _ => onExit out) 30
                  (rzBlk30Args mapPtr 1#64 (BitVec.ofNat 64 mapM.length) (BitVec.ofNat 64 (2 ^ k0 - 1))
                    (BitVec.ofNat 64 (2 ^ k0)) (BitVec.ofNat 64 (2 ^ (k0 + 1)))) := by
            have hres := resize_entry_region (ab := ab)
              (post := fun rets => |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets hbReserveRehash_cc rb' = rets⌝ -∗ outPost))
              (tailPost := fun rets => |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets hbReserveRehash_cc rb' = rets⌝ -∗ outPost))
              (onExit := fun out _ => onExit out)
              mapPtr 1#64 h entries mapM (k0 + 1) netBudget liveUsed sc o1 (some oldSlab)
              (by omega) (by omega) (Or.inr ⟨k0, hk0_2, hk0_29, hlen0, rfl⟩)
              hmap_ne hmap_al hmap_bnd hinv_old href_old hbud.1 hbud_dbl
              (Or.inr ⟨k0, oldSlab, hk0_2, hk0_29, hlen0, hmask_eq, hop_ne, hoctrl_nat, hop_u64, rfl, rfl, hOldSlab⟩)
              hpost_bupd w0 F rfl rfl
              (fun k' hlen' => by
                have hk' : k' = k0 := by
                  rw [hlen0] at hlen'
                  by_cases hlt : k' < k0
                  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt; omega
                  · by_cases hgt : k0 < k'
                    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt; omega
                    · omega
                subst hk'; rfl)
              hws0 (by dsimp only [w0, Urest]; rw [hlen0])
            rw [hmask_eq, ← hob_eq] at hres
            exact hres
          by_cases hk4 : 4 ≤ k0
          · -- Large table (`4 ≤ k0 ≤ 29`): Blocks `27 → 28 → 29 → 30`
            have hfc15 : 15 ≤ Pure.fullCapacity (2 ^ k0) + 1 := by
              have hpow16 : 16 ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
              unfold Pure.fullCapacity; split <;> (try split) <;> omega
            have hge15_t :
                (15#64 : BitVec 64).ule (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1)) = true := by
              rw [BitVec.ule, decide_eq_true_eq, show (15#64 : BitVec 64).toNat = 15 from rfl,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact hfc15
            rr_condBr
            · intro _
              rr_enter rr_l2_blk27
              rr_steps
              have hlsr61 : BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) >>> 61 = 0#64 := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    Nat.shiftRight_eq_div_pow]
                change (Pure.fullCapacity (2 ^ k0) + 1) / 2 ^ 61 = 0; omega
              rr_condBr
              · intro hnz61; exfalso; rw [hlsr61] at hnz61; simp at hnz61
              · intro _
                rr_enter rr_l2_blk28
                rr_steps
                have hdbl_mask := rr_hw_double_large_mask hk4 hk0_29
                have hmask_raw :
                    0xffffffffffffffff#64 >>>
                      ((evalUnOp .clz .w64
                        (((((((BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) <<< 3).zeroExtend 128 *
                                (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64) +
                            (((BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) <<< 3) -
                              ((((BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) <<< 3).zeroExtend 128 *
                                  (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64)) >>> 1)) >>> 2) -
                          1#64)).toNat % 64) =
                      BitVec.ofNat 64 (2 ^ (k0 + 1) - 1) := by
                  dsimp only [evalUnOp, W.bits]
                  rw [bvClz_eq_clz64, ← rr_countLeadingZeros_eq_clz64]
                  exact hdbl_mask
                rw [rr_magic_insertBits_eq, mulhU_w64_eq, hmask_raw]
                have hhi_f :
                    (0xffffffffffffffe#64 : BitVec 64).ult (BitVec.ofNat 64 (2 ^ (k0 + 1) - 1)) = false := by
                  rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
                  have hle30 : 2 ^ (k0 + 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                  rw [Nat.mod_eq_of_lt (by omega)]
                  simp only [BitVec.toNat_ofNat]; omega
                rr_condBr
                · intro hhi; exfalso; rw [hhi_f] at hhi; exact Bool.noConfusion hhi
                · intro _
                  rr_enter rr_l2_blk29
                  rr_steps
                  rr_br
                  have hnewb : BitVec.ofNat 64 (2 ^ (k0 + 1) - 1) + 1#64 = BitVec.ofNat 64 (2 ^ (k0 + 1)) := by
                    rw [← BitVec.ofNat_add]; congr 1
                    have := Nat.two_pow_pos (k0 + 1); omega
                  rw [hnewb]; exact hCallResize
            · intro hge15; exfalso; rw [hge15_t] at hge15; exact Bool.noConfusion hge15
          · -- Small table (`k0 ∈ {2, 3}`): Block `3 → 30`
            have hk_cases : k0 = 2 ∨ k0 = 3 := by omega
            rcases hk_cases with rfl | rfl
            · rr_condBr
              · intro hge15; exfalso; revert hge15; decide
              · intro _
                rr_enter rr_l2_blk3
                rr_steps
                rr_br
                exact hCallResize
            · rr_condBr
              · intro hge15; exfalso; revert hge15; decide
              · intro _
                rr_enter rr_l2_blk3
                rr_steps
                rr_br
                exact hCallResize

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

end -- public section

end CaseStudies.Hashbrown.Proofs.V4

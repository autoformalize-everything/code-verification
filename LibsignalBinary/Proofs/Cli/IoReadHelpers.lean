/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Runtime.AllocShims
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import ProofLib.ABI.FrameAuto

/-! # Shared `read_file`/`read_stdin` Helpers (`LibsignalBinary.Proofs.Cli.IoReadHelpers`) -/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.IoReadHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs StackBelow
  CalleeSavedPreserved regsOwn ptsTo ptsToU64 ptsToUninit Reaches)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustDeallocSym)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open LibsignalBinary.Proofs.Runtime.Defs (finishGrowU8FreshSpec finishGrowU8ReallocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.IoBase (ioFinishGrowAtom IoPlacement IoLoadedCtx
  io_finish_grow_u8_fresh_atom_ok io_finish_grow_u8_realloc_atom_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  remGrowPhys remGrowPhys_step remGrowSteps remGrowSteps_step file_cap_le_max_malloc_req
  mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step RustVecU8Buf rustVecU8Buf_fresh_intro
  rustVecU8Buf_realloc_intro rustVecU8Buf_append_intro reaches_open_vec_buf reaches_dealloc_vec_buf
  reaches_pure_4th bv_min_if64 bv_add_nat64 bv_shl1_nat64)

theorem drop_length_append {α : Type} (a b : List α) : (a ++ b).drop a.length = b := by
  induction a with | nil => rfl | cons _ _ ih => simp [ih]

theorem sp_sub_align16 {sp : BitVec 64} {k : Nat} (hal : sp.toNat % 16 = 0)
    (hk16 : k % 16 = 0) (hbnd : k ≤ sp.toNat) (hk64 : k < 2 ^ 64 := by omega) :
    (sp - BitVec.ofNat 64 k).toNat % 16 = 0 := by
  have htn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htn]; exact hbnd), htn]; omega

theorem sub96_sub32 (sp : BitVec 64) : (sp - 96#64) - 32#64 = sp - 128#64 := by bv_omega
theorem sub96_add_m32 (sp : BitVec 64) : (sp - 96#64) + (-32#64) = sp - 128#64 := by bv_omega
theorem sub96_add_m24 (sp : BitVec 64) : (sp - 96#64) + (-24#64) = (sp - 128#64) + 8#64 := by bv_omega

theorem ptsToUninit_out32 (sp : BitVec 64) :
    ptsToUninit (sp - 128#64) 32 = (ptsToUninit (sp - 128#64) 24 ∗ ptsToUninit (sp - 104#64) 8) := by
  simpa [show (sp - 128#64) + BitVec.ofNat 64 24 = sp - 104#64 by bv_omega] using
    AtomSep.ptsToUninit_add (addr := sp - 128#64) (m := 24) (n := 8) (by decide)

theorem ptsToUninit_4096_split (p : BitVec 64) {want : Nat} (hw : want ≤ 4096) :
    ptsToUninit p 4096 =
      (ptsToUninit p (BitVec.ofNat 64 want).toNat ∗
        ptsToUninit (p + BitVec.ofNat 64 want) (4096 - want)) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  conv => lhs; rw [show (4096 : Nat) = want + (4096 - want) by omega]
  exact AtomSep.ptsToUninit_add (by omega)

theorem cap_eq_zero_of_bv {cap : Nat} (hcap : cap < 2 ^ 64)
    (heq : BitVec.ofNat 64 cap = 0#64) : cap = 0 := by
  have hz := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap] at hz

theorem bv_shl1_ubfm {cur : Nat} (hcur2 : 2 * cur < 2 ^ 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true
     then BitVec.ofNat 64 cur <<< 1 else BitVec.ofNat 64 cur >>> 1) =
      BitVec.ofNat 64 (2 * cur) := by
  have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  rw [hcond]; simp only [↓reduceIte, bv_shl1_nat64 hcur2]

theorem bv_init_cur {cap : Nat} (hcap : cap < 2 ^ 64) :
    (if (BitVec.ofNat 64 cap == 0#64) = true then (4096#64 : BitVec 64)
     else BitVec.ofNat 64 cap) = BitVec.ofNat 64 (if cap = 0 then 4096 else cap) := by
  by_cases hc0 : cap = 0
  · subst hc0; rfl
  · have hne : (BitVec.ofNat 64 cap == 0#64) = false :=
      beq_eq_false_iff_ne.mpr fun h => hc0 (cap_eq_zero_of_bv hcap h)
    simp [hc0, hne]

theorem bv_min_cap {finalCur maxCap : Nat} (hf : finalCur < 2 ^ 64) (hm : maxCap < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 finalCur < BitVec.ofNat 64 maxCap) = true
     then BitVec.ofNat 64 finalCur else BitVec.ofNat 64 maxCap) =
      BitVec.ofNat 64 (min finalCur maxCap) := by
  simp only [decide_eq_true_eq]; exact bv_min_if64 hf hm

theorem bv_min_next {capMax needed : Nat} (h1 : capMax + 1 - needed < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 (capMax + 1 - needed) < 4096#64) = true
     then BitVec.ofNat 64 (capMax + 1 - needed) else 4096#64) =
      BitVec.ofNat 64 (min (capMax + 1 - needed) 4096) := by
  rw [show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl]
  simp only [decide_eq_true_eq]; exact bv_min_if64 h1 (by decide)

theorem rem_nil_of_chunk_zero {rem : List (BitVec 8)} {want : Nat} (hw : 1 ≤ want)
    (hlen0 : (rem.take want).length = 0) : rem = [] := by
  cases rem with | nil => rfl | cons _ _ => rw [List.length_take, List.length_cons] at hlen0; omega

theorem newCap_dbl_or_max {cap finalCur maxCap : Nat} (hdbl : 2 * cap ≤ finalCur) :
    2 * cap ≤ min finalCur maxCap ∨ min finalCur maxCap = maxCap := by
  by_cases hlt : finalCur < maxCap
  · exact .inl (by rw [Nat.min_eq_left (Nat.le_of_lt hlt)]; exact hdbl)
  · exact .inr (Nat.min_eq_right (Nat.le_of_not_lt hlt))

theorem reaches_bupd_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P Q F rest : SepProp} {post : BitVec 64 → SepProp}
    (hstep : P ⊢ |==> Q) (hsplit : rest ⊢ P ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q ∗ F) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  IoDefs.reaches_bupd_focus hstep
    (Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl hsplit))
      (by sep_perm))
    (by sep_perm) hk

private theorem abiPost_mono {rb : MachineRegs} {cap : Nat} {P Q : MachineRegs → SepProp}
    (h : ∀ rb', P rb' ⊢ Q rb') (pc' : BitVec 64) :
    (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ P rb') ⊢
    (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ Q rb') :=
  AtomSep.sepConj_mono Entails.rfl (AtomSep.sepExists_mono fun rb' =>
    AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
      (AtomSep.sepConj_mono Entails.rfl (h rb'))))

@[expose] def finishGrowVecSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (acc : List (BitVec 8))
    (maxCap cap newCap physAvail slotsAvail physCur slotsCur : Nat) : AbiSpec where
  stackNeed := 32 + max m.mallocStackNeed (max 64 m.reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = BitVec.ofNat 64 cap ∧ rb.x2 = oldPtr ∧ rb.x3 = BitVec.ofNat 64 newCap ∧
      acc.length ≤ cap ∧ cap < newCap ∧ newCap ≤ maxCap ∧ maxCap ≤ FILE_CAP ∧ 4096 ≤ newCap ∧
      (2 * cap ≤ newCap ∨ newCap = maxCap) ∧
      physAvail - IO_CALL_PHYS + remGrowPhys maxCap cap ≤ physCur ∧
      slotsAvail - IO_CALL_SLOTS + remGrowSteps maxCap cap * IO_STEP_SLOTS ≤ slotsCur⌝ ∗
    ptsToUninit outPtr 24 ∗ RustVecU8Buf m.Block cap oldPtr acc ∗ m.Heap physCur slotsCur
  post := fun _ _ =>
    ∃ₛ (newPtr : BitVec 64) (physNext slotsNext : Nat),
      ⌜physAvail - IO_CALL_PHYS + remGrowPhys maxCap newCap ≤ physNext ∧
        slotsAvail - IO_CALL_SLOTS + remGrowSteps maxCap newCap * IO_STEP_SLOTS ≤ slotsNext⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
      RustVecU8Buf m.Block newCap newPtr acc ∗ m.Heap physNext slotsNext

#derive_abi_frames finishGrowVecSpec

theorem io_finish_grow_vec_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (acc : List (BitVec 8))
    (maxCap cap newCap physAvail slotsAvail physCur slotsCur : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr ioFinishGrowAtom.id) ctx
      (finishGrowVecSpec m outPtr oldPtr acc maxCap cap newCap physAvail slotsAvail physCur slotsCur) := by
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hfc : FILE_CAP = 2097152 := rfl
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [finishGrowVecSpec]
  refine reaches_pure_4th fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, hx2, hx3,
      hacc_cap, hlt, hnc_max, hmax_fc, h4096, hdbl, hphys, hslots⟩ => ?_
  have hnc_tn : rb.x3.toNat = newCap := by rw [hx3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnc_nz : newCap ≠ 0 := by omega
  have hnc63 : newCap < 2 ^ 63 := by omega
  have hmmax : newCap ≤ MAX_MALLOC_REQ :=
    Nat.le_trans (Nat.le_trans hnc_max hmax_fc) file_cap_le_max_malloc_req
  have hstep_p := remGrowPhys_step hmax_fc hlt hnc_max h4096 hdbl
  have hstep_sl : remGrowSteps maxCap newCap * IO_STEP_SLOTS + IO_STEP_SLOTS ≤
      remGrowSteps maxCap cap * IO_STEP_SLOTS := by
    simpa [Nat.add_mul] using
      Nat.mul_le_mul_right IO_STEP_SLOTS (remGrowSteps_step hmax_fc hlt hnc_max h4096 hdbl)
  have hms := mallocSlotsCost_le_io_step newCap; have hrs := reallocSlotsCost_le_io_step newCap
  have hrp_eq : reallocPhysCost newCap = mallocPhysCost newCap := rfl
  by_cases hcap0 : cap = 0
  · subst hcap0; have hacc_nil : acc = [] := List.eq_nil_of_length_eq_zero (by omega); subst hacc_nil
    have hfg := AbiCallOk.def_iff.mp
      (io_finish_grow_u8_fresh_atom_ok m outPtr physCur slotsCur m.mallocStackNeed hpl hctx
        (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
        (rust_alloc_in_runtime_ctx m physCur slotsCur hpl.runtime hrt hm))
      rb (32 + max m.mallocStackNeed (max 64 m.reallocStackNeed)) hsp
        (by dsimp only [finishGrowU8FreshSpec]; omega)
    refine Reaches.mono_pre ?_ (Reaches.mono_post (abiPost_mono fun _ => ?_) hfg)
    · dsimp only [RustVecU8Buf, finishGrowU8FreshSpec]; rw [hnc_tn]
      have hφ : rb.x0 = outPtr ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧
          outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧ 1 ≤ newCap ∧
          newCap ≤ MAX_MALLOC_REQ ∧ mallocPhysCost newCap ≤ physCur ∧
          mallocSlotsCost newCap ≤ slotsCur :=
        ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, by omega, hmmax, by omega, by omega⟩
      exact Entails.trans (AtomSep.pure_sepConj_intro_left hφ Entails.rfl) (by sep_cancel)
    · apply AtomSep.sepExists_elim; intro newPtr
      apply AtomSep.pure_sepConj_elim_left; rintro ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩
      rw [hnc_tn] at *
      have hpack := rustVecU8Buf_fresh_intro m.Block hnc_nz hnc63 hnp_nz hnp_al hnp_va hnp_bnd
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ newPtr)
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ (physCur - mallocPhysCost newCap))
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ (slotsCur - mallocSlotsCost newCap))
      exact AtomSep.pure_sepConj_intro_left ⟨by omega, by omega⟩
        (by sep_cancel; exact Entails.trans (by sep_perm) hpack)
  · have hcap_tn : rb.x1.toNat = cap := by rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcap_bv_ne : rb.x1 ≠ 0#64 := fun hz => hcap0 (by rw [← hcap_tn, hz]; rfl)
    refine reaches_open_vec_buf hcap0 (by sep_cancel; try exact Entails.rfl) fun _ _ hptr_nz _ _ _ => ?_
    have hfg := AbiCallOk.def_iff.mp
      (io_finish_grow_u8_realloc_atom_ok m outPtr oldPtr acc physCur slotsCur
        (max 64 m.reallocStackNeed) hpl hctx
        (fun oldReq => rust_realloc_in_runtime_ctx m oldPtr acc oldReq physCur slotsCur
          hpl.runtime hrt hm))
      rb (32 + max m.mallocStackNeed (max 64 m.reallocStackNeed)) hsp
        (by dsimp only [finishGrowU8ReallocSpec]; omega)
    refine Reaches.mono_pre ?_ (Reaches.mono_post (abiPost_mono fun _ => ?_) hfg)
    · dsimp only [finishGrowU8ReallocSpec]; rw [hcap_tn, hnc_tn]
      have hφ : rb.x0 = outPtr ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧
          outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧ rb.x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧
          acc.length ≤ cap ∧ cap ≤ newCap ∧ 1 ≤ newCap ∧ newCap ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost newCap ≤ physCur ∧ reallocSlotsCost newCap ≤ slotsCur :=
        ⟨hx0, hout_nz, hout_al, hout_bnd, hcap_bv_ne, hx2, hptr_nz, hacc_cap,
          Nat.le_of_lt hlt, by omega, hmmax, by omega, by omega⟩
      exact Entails.trans (AtomSep.pure_sepConj_intro_left hφ Entails.rfl) (by sep_cancel)
    · apply AtomSep.sepExists_elim; intro newPtr
      apply AtomSep.pure_sepConj_elim_left; rintro ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩
      rw [hcap_tn, hnc_tn] at *
      have hpack := rustVecU8Buf_realloc_intro m.Block (acc := acc) hnc_nz (by omega) hnc63
        hnp_nz hnp_al hnp_va hnp_bnd
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ newPtr)
      refine Entails.trans ?_ (AtomSep.sepExists_intro _
        (physCur - reallocPhysCost newCap + freePhysRefund cap))
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ (slotsCur - reallocSlotsCost newCap))
      exact AtomSep.pure_sepConj_intro_left ⟨by omega, by omega⟩
        (by sep_cancel; exact Entails.trans (by sep_perm) hpack)

@[expose] def memcpyAppendVecSpec (block : BitVec 64 → Nat → SepProp)
    (newCap : Nat) (newPtr chunkPtr : BitVec 64) (acc chunk : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = newPtr + BitVec.ofNat 64 acc.length ∧ rb.x1 = chunkPtr ∧
      rb.x2 = BitVec.ofNat 64 chunk.length ∧ newCap ≠ 0 ∧ acc.length + chunk.length ≤ newCap ∧
      newCap < 2 ^ 63 ∧ chunkPtr.toNat + chunk.length ≤ 2 ^ 64⌝ ∗
    ptsTo chunkPtr .full chunk ∗ RustVecU8Buf block newCap newPtr acc
  post := fun _ _ => ptsTo chunkPtr .full chunk ∗ RustVecU8Buf block newCap newPtr (acc ++ chunk)

#derive_abi_frames memcpyAppendVecSpec

theorem memcpy_append_vec_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (newCap : Nat) (newPtr chunkPtr : BitVec 64)
    (acc chunk : List (BitVec 8)) (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyAppendVecSpec block newCap newPtr chunkPtr acc chunk) := by
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [memcpyAppendVecSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hnc_nz, hneed_nc, hnc63, hcbnd⟩ => ?_
  have hch_tn : rb.x2.toNat = chunk.length := by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine reaches_open_vec_buf hnc_nz (by sep_cancel; try exact Entails.rfl) fun _ _ hnp_nz hnp_al hnp_va hnp_bnd => ?_
  have hdst_split : ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) chunk.length ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (acc.length + chunk.length))
          (newCap - (acc.length + chunk.length))) := by
    conv => lhs; rw [show newCap - acc.length = chunk.length + (newCap - (acc.length + chunk.length)) by omega]
    rw [AtomSep.ptsToUninit_add (by omega), BitVec.add_assoc, bv_add_nat64 (by omega)]
  let F := ptsTo newPtr .full acc ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 (acc.length + chunk.length))
      (newCap - (acc.length + chunk.length)) ∗ block newPtr newCap
  have hmc := AbiCallOk.def_iff.mp
    (AbiCallOk.frame F (AbiCallOk.mono_ctx hmc_ctx
      (memcpy_uninit_sym_ok (onExit := onExit) .full chunk hpl.runtime.sym_memcpy))) rb 0 hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post (abiPost_mono fun _ => ?_) hmc)
  · dsimp only [AbiSpec.frame, memcpyUninitSpec, F]
    rw [hdst_split, hx0, hx1, hch_tn]
    have hφ : chunk.length = chunk.length ∧
        (newPtr + BitVec.ofNat 64 acc.length).toNat + chunk.length ≤ 2 ^ 64 ∧
        chunkPtr.toNat + chunk.length ≤ 2 ^ 64 := by
      refine ⟨rfl, ?_, hcbnd⟩
      have hnp_va' : newPtr.toNat + newCap < 2 ^ 64 :=
        Nat.lt_of_le_of_lt hnp_va (by decide : USER_VA_LIMIT < 2 ^ 64)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    exact Entails.trans (AtomSep.pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)
  · dsimp only [AbiSpec.frame, memcpyUninitSpec, F]; rw [hx0, hx1]
    have happ := rustVecU8Buf_append_intro block (acc := acc) (chunk := chunk)
      hnc_nz hneed_nc hnc63 hnp_nz hnp_al hnp_va hnp_bnd
    exact Entails.trans (by sep_cancel) (AtomSep.sepConj_mono Entails.rfl happ)

@[expose] def deallocVecBufSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (acc : List (BitVec 8))
    (cap physCur slotsCur : Nat) : AbiSpec where
  stackNeed := m.freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ cap ≠ 0⌝ ∗ RustVecU8Buf m.Block cap ptr acc ∗ m.Heap physCur slotsCur
  post := fun _ _ => m.Heap (physCur + freePhysRefund cap) slotsCur

#derive_abi_frames deallocVecBufSpec

theorem io_dealloc_vec_buf_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (acc : List (BitVec 8))
    (cap physCur slotsCur : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (deallocVecBufSpec m ptr acc cap physCur slotsCur) := by
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [deallocVecBufSpec]
  refine reaches_pure_4th fun ⟨hx0, hcap_nz⟩ => ?_
  refine reaches_dealloc_vec_buf hcap_nz (by sep_cancel; try exact Entails.rfl) fun hptr_nz => ?_
  have hdl := AbiCallOk.def_iff.mp
    (rust_dealloc_block_in_runtime_ctx (onExit := onExit) m ptr cap physCur slotsCur
      hpl.runtime hrt hm) rb m.freeStackNeed hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ hdl
  dsimp only [freeBlockBudgetSpec]
  have hφ : rb.x0 = ptr ∧ ptr ≠ 0#64 := ⟨hx0, hptr_nz⟩
  exact Entails.trans (AtomSep.pure_sepConj_intro_left hφ Entails.rfl) (by sep_perm)

/-- Registers preserved across the geometric capacity-doubling loop in `read_file`/`read_stdin`. -/
@[expose] def DblKeepRegs (r1 r2 : MachineRegs) : Prop :=
  r2.x19 = r1.x19 ∧ r2.x20 = r1.x20 ∧ r2.x21 = r1.x21 ∧ r2.x23 = r1.x23 ∧
  r2.x24 = r1.x24 ∧ r2.x25 = r1.x25 ∧ r2.x26 = r1.x26 ∧ r2.x27 = r1.x27 ∧
  r2.x28 = r1.x28 ∧ r2.x29 = r1.x29 ∧ r2.x0 = r1.x0 ∧ r2.simd = r1.simd

theorem dblKeepRegs_trans {r1 r2 r3 : MachineRegs}
    (h12 : DblKeepRegs r1 r2) (h23 : DblKeepRegs r2 r3) : DblKeepRegs r1 r3 := by
  rcases h12 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  rcases h23 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12⟩

end LibsignalBinary.Proofs.Cli.IoReadHelpers

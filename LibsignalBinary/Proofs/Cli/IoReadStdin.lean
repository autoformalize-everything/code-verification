/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.IoReadHelpers
import VerifiedLibraries.MuslRust.Proofs.Leaves.Read

/-!
# `libsignal_cli_io::read_stdin` Proofs (`LibsignalBinary.Proofs.Cli.IoReadStdin`)

Verifies `ioReadStdinAtom` (`libsignal_cli_io::read_stdin`) against `readStdinSpec`
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.IoReadStdin

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails AbiCallOk CodeAtomLoaded MachineRegs StackBelow
  CalleeSavedPreserved regsOwn ptsTo ptsToU64 ptsToUninit stdinStream Reaches)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (readAtom syscall_cpAtom syscall_cp_cAtom
  syscall_retAtom syscallErrThreshold read_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoBase (ioReadStdinAtom IoPlacement IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (STDIN_CAP FILE_CAP IO_STEP_SLOTS
  IO_CALL_PHYS IO_CALL_SLOTS remGrowPhys remGrowSteps RustVecU8Buf rustVecU8Buf_zero_pure
  chunk_read_to_uninit4096 reaches_extract_pure readStdinSpec reaches_inspect_regs
  bv_sub_of_le64 bv_add_nat64 readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
  ze32_zero_orr ptsTo_leBytes64_pair out24_to_uninit SimdUntouchedCs simdUntouchedCs_trans
  readSavedFrame sp_minus_128_sret_props)
open LibsignalBinary.Proofs.Cli.IoReadHelpers (sp_sub_align16 sub96_sub32 sub96_add_m32
  sub96_add_m24 ptsToUninit_out32 ptsToUninit_4096_split cap_eq_zero_of_bv bv_shl1_ubfm
  bv_init_cur bv_min_cap bv_min_next rem_nil_of_chunk_zero newCap_dbl_or_max reaches_bupd_ctx
  finishGrowVecSpec_frameX16 finishGrowVecSpec_frameX30 io_finish_grow_vec_atom_ok
  memcpyAppendVecSpec_frameX16 memcpyAppendVecSpec_frameX30 memcpy_append_vec_sym_ok
  deallocVecBufSpec_frameX16 deallocVecBufSpec_frameX30 io_dealloc_vec_buf_ok
  DblKeepRegs dblKeepRegs_trans)

attribute [local simp]
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append ze32_zero_orr
  finishGrowVecSpec_frameX16 finishGrowVecSpec_frameX30
  memcpyAppendVecSpec_frameX16 memcpyAppendVecSpec_frameX30
  deallocVecBufSpec_frameX16 deallocVecBufSpec_frameX30

/-- Geometric capacity-doubling loop at `ioReadStdinAtom + 0x9c` (`+ 156#64`). -/
private theorem read_stdin_dbl_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ioReadStdinAtom pl) (cap needed : Nat) (spF : BitVec 64)
    (hspF_al : spF.toNat % 16 = 0) (hcap_lt : cap < needed) (hneed_le : needed ≤ STDIN_CAP)
    (cur : Nat) (rbD : MachineRegs)
    (h4096 : 4096 ≤ cur) (hcur_hi : cur ≤ 2 * STDIN_CAP) (hcap_or : cur = cap ∨ 2 * cap ≤ cur)
    (hspD : rbD.sp = spF) (hx8 : rbD.x8 = BitVec.ofNat 64 cur)
    (hx28 : rbD.x28 = BitVec.ofNat 64 needed)
    (hk : ∀ (finalCur : Nat) (rbOut : MachineRegs),
      needed ≤ finalCur → 4096 ≤ finalCur → finalCur ≤ 2 * STDIN_CAP → 2 * cap ≤ finalCur →
      rbOut.sp = spF → rbOut.x9 = BitVec.ofNat 64 finalCur → DblKeepRegs rbD rbOut →
      Reaches onExit (pl.atomAddr ioReadStdinAtom.id + 172#64)
        (ctx ∗ regsOwn rbOut ∗ rest) post) :
    Reaches onExit (pl.atomAddr ioReadStdinAtom.id + 156#64)
      (ctx ∗ regsOwn rbD ∗ rest) post := by
  have hsc_val : STDIN_CAP = 1048576 := rfl
  have hneed64 : needed < 2 ^ 64 := by omega
  generalize hfuel : needed - cur = fuel
  induction fuel using Nat.strongRecOn generalizing cur rbD with
  | ind fuel ih =>
    have hcur64 : cur < 2 ^ 64 := by omega
    rw [show regsOwn rbD = regsOwn { rbD with
        sp := spF, x8 := BitVec.ofNat 64 cur, x28 := BitVec.ofNat 64 needed } from
      congrArg regsOwn (by cases rbD; dsimp only at hspD hx8 hx28; subst hspD hx8 hx28; rfl)]
    sym_steps 3; sym_branch hbr_lo
    · simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hneed64] at hbr_lo
      refine reaches_inspect_regs fun rbNext hrbNext => ?_
      have hx8_shl : rbNext.x8 = BitVec.ofNat 64 (2 * cur) := by
        rw [hrbNext]; exact bv_shl1_ubfm (by omega)
      have hkeep : DblKeepRegs rbD rbNext := by
        rw [hrbNext]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx28.symm, rfl, rfl, rfl⟩
      exact ih (needed - 2 * cur) (by omega) (2 * cur) rbNext
        (by omega) (by omega) (.inr (by rcases hcap_or with rfl | h <;> omega))
        (by rw [hrbNext]) hx8_shl (by rw [hrbNext])
        (fun finalCur rbOut h1 h2 h3 h4 hspO hx9O hko =>
          hk finalCur rbOut h1 h2 h3 h4 hspO hx9O (dblKeepRegs_trans hkeep hko)) rfl
    · simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hneed64] at hbr_lo
      refine reaches_inspect_regs fun rbOut hrbOut =>
        hk cur rbOut (by omega) h4096 hcur_hi (by rcases hcap_or with rfl | h <;> omega)
          (by rw [hrbOut]) (by rw [hrbOut])
          (by rw [hrbOut]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx28.symm, rfl, rfl, rfl⟩)

/-- Over-capacity (`STDIN_CAP < origStdin.length`) exit block at `ioReadStdinAtom + 0x164` (`+ 356#64`). -/
private theorem read_stdin_overcap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (origStdin acc remAfter : List (BitVec 8)) (cap physAvail slotsAvail physCur slotsCur : Nat)
    (ptr : BitVec 64) (rb rbE : MachineRegs)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 4224 ≤ rb.sp.toNat)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hcap_max : cap ≤ STDIN_CAP) (horig_gt : ¬ (origStdin.length ≤ STDIN_CAP))
    (hphys : physAvail - IO_CALL_PHYS ≤ physCur) (hslots : slotsAvail - IO_CALL_SLOTS ≤ slotsCur)
    (hspE : rbE.sp = rb.sp - 4224#64) (hx19 : rbE.x19 = sretPtr)
    (hx20 : rbE.x20 = ptr) (hx21 : rbE.x21 = BitVec.ofNat 64 cap) (hcsE : SimdUntouchedCs rb rbE) :
    let spF := rb.sp - 4224#64
    let stackRem := 96 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
    Reaches onExit (pl.atomAddr ioReadStdinAtom.id + 356#64)
      (ctx ∗ regsOwn rbE ∗ StackBelow spF stackRem ∗ ptsToUninit spF 4096 ∗
        ptsToUninit (rb.sp - 128#64) 32 ∗ readSavedFrame rb ∗
        ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
        RustVecU8Buf m.Block cap ptr acc ∗ stdinStream remAfter ∗ m.Heap physCur slotsCur)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (4320 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
          (readStdinSpec m sretPtr origStdin physAvail slotsAvail).post rb rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadStdinAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hven_dealloc := hpl.ven_read_stdin_dealloc; have hndef_dealloc := hpl.ndef_rust_dealloc
  have hsc_val : STDIN_CAP = 1048576 := rfl
  intro spF stackRem
  have hspF_al : spF.toNat % 16 = 0 := sp_sub_align16 hsp_align (by decide) hsp_bound
  rw [show regsOwn rbE = regsOwn { rbE with
      sp := spF, x19 := sretPtr, x20 := ptr, x21 := BitVec.ofNat 64 cap } from
    congrArg regsOwn (by
      cases rbE; dsimp only [spF] at hspE hx19 hx20 hx21 ⊢; subst hspE hx19 hx20 hx21; rfl)]
  dsimp only [spF, stackRem, readSavedFrame, readStdinSpec]; simp only [horig_gt, ↓reduceIte]
  sym_steps 3; sym_branch hbr_cap0
  · simp only [beq_iff_eq] at hbr_cap0
    have hcap_z : cap = 0 := cap_eq_zero_of_bv (by omega) hbr_cap0; subst hcap_z
    refine reaches_extract_pure (by sep_cancel; try exact Entails.rfl)
      (rustVecU8Buf_zero_pure m.Block ptr acc) fun _ => ?_
    sym_steps 8; sym_stack_free
    have ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩ := hcsE
    sym_ret; sym_pack_post [remAfter, physCur, slotsCur]
  · have hcap_nz : cap ≠ 0 := by rintro rfl; simp at hbr_cap0
    sym_steps 11; sym_stack_free
    have ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩ := hcsE
    sym_call (io_dealloc_vec_buf_ok m ptr acc cap physCur slotsCur hpl hctx hm)
    sym_pack_post [remAfter,
      physCur + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap, slotsCur]

/-- Main bounded-read loop at `ioReadStdinAtom + 0x48` (`+ 72#64`). -/
theorem read_stdin_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail : Nat) (rb : MachineRegs)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 4224 ≤ rb.sp.toNat)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    let spF := rb.sp - 4224#64
    let stackRem := 96 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
    let postGoal : BitVec 64 → SepProp := fun pc' => ⌜pc' = rb.x30⌝ ∗ AtomSep.sepExists fun rb' =>
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (4320 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
        (readStdinSpec m sretPtr origStdin physAvail slotsAvail).post rb rb'
    ∀ (remFuel : Nat) (acc rem : List (BitVec 8)) (cap physCur slotsCur : Nat)
      (ptr : BitVec 64) (rbL : MachineRegs),
      STDIN_CAP + 1 - acc.length ≤ remFuel → origStdin = acc ++ rem →
      acc.length ≤ cap → cap ≤ STDIN_CAP → (cap = 0 ∨ 4096 ≤ cap) →
      physAvail - IO_CALL_PHYS + remGrowPhys STDIN_CAP cap ≤ physCur →
      slotsAvail - IO_CALL_SLOTS + remGrowSteps STDIN_CAP cap * IO_STEP_SLOTS ≤ slotsCur →
      rbL.sp = spF → rbL.x19 = sretPtr → rbL.x20 = ptr → rbL.x21 = BitVec.ofNat 64 cap →
      rbL.x23 = BitVec.ofNat 64 (min (STDIN_CAP + 1 - acc.length) 4096) →
      rbL.x24 = 4096#64 → rbL.x25 = BitVec.ofNat 64 acc.length →
      rbL.x26 = BitVec.ofNat 64 STDIN_CAP → rbL.x27 = BitVec.ofNat 64 (STDIN_CAP + 1) →
      rbL.x29 = rb.sp - 96#64 → SimdUntouchedCs rb rbL →
      Reaches onExit (pl.atomAddr ioReadStdinAtom.id + 72#64)
        (ctx ∗ regsOwn rbL ∗ StackBelow spF stackRem ∗ ptsToUninit spF 4096 ∗
          ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗
          ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block cap ptr acc ∗
          stdinStream rem ∗ m.Heap physCur slotsCur) postGoal := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadStdinAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hread_ctx : ctx ⊢ (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) :=
    Entails.trans hctx (by unfold IoLoadedCtx RuntimeLoadedCtx; sep_cancel)
  have hven_read := hpl.ven_read_stdin_read; have hven_memcpy := hpl.ven_read_stdin_memcpy
  have hven_fg := hpl.ven_read_stdin_fg
  have ⟨hout_nz, hout_al, hout_bnd, hchunk_bnd⟩ := sp_minus_128_sret_props hsp_align hsp_bound
  have hsc_val : STDIN_CAP = 1048576 := rfl
  have hsc_le_fc : STDIN_CAP ≤ FILE_CAP := by dsimp [STDIN_CAP, FILE_CAP]; omega
  intro spF stackRem postGoal
  have hspF_al : spF.toNat % 16 = 0 := sp_sub_align16 hsp_align (by decide) hsp_bound
  have hout32_merge := ptsToUninit_out32 rb.sp
  intro remFuel; induction remFuel with
  | zero => intro acc _ cap _ _ _ _ hfuel _ hacc_cap hcap_max; exfalso; omega
  | succ fuel ih =>
    intro acc rem cap physCur slotsCur ptr rbL hfuel horig hacc_cap hcap_max hcap_ge
      hphys hslots hspL hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx29 hcsL
    let want := min (STDIN_CAP + 1 - acc.length) 4096
    have hwant_pos : 1 ≤ want := by dsimp only [want]; omega
    have hwant_le4096 : want ≤ 4096 := Nat.min_le_right _ _
    have hwant64 : want < 2 ^ 64 := by omega
    have hwant_toNat : (BitVec.ofNat 64 want).toNat = want := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64]
    rw [show regsOwn rbL = regsOwn { rbL with
        sp := spF, x19 := sretPtr, x20 := ptr, x21 := BitVec.ofNat 64 cap,
        x23 := BitVec.ofNat 64 want, x24 := 4096#64, x25 := BitVec.ofNat 64 acc.length,
        x26 := BitVec.ofNat 64 STDIN_CAP, x27 := BitVec.ofNat 64 (STDIN_CAP + 1),
        x29 := rb.sp - 96#64 } from congrArg regsOwn (by
      cases rbL; dsimp only [want] at hspL hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx29 ⊢
      subst hspL hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx29; rfl)]
    rw [ptsToUninit_4096_split spF hwant_le4096]
    sym_steps 3
    have _hp_read1 : (0#64 : BitVec 64).truncate 32 = 0#32 := rfl
    have _hp_read2 : BitVec.ofNat 64 want < syscallErrThreshold := by
      rw [BitVec.lt_def, hwant_toNat]; exact Nat.lt_of_le_of_lt hwant_le4096 (by decide)
    have _hp_read3 : BitVec.ofNat 64 want = 0#64 → spF.toNat ≤ USER_VA_LIMIT := fun hz => by
      have := cap_eq_zero_of_bv hwant64 hz; omega
    have hstack_read : 32 ≤ stackRem := by dsimp only [stackRem]; omega
    sym_call (AbiCallOk.mono_ctx hread_ctx
      (read_sym_ok rem hpl.sym_read hpl.runtime.sym_syscall_cp hpl.runtime.sym_syscall_cp_c
        hpl.runtime.ndef_syscall_cp_c hpl.runtime.sym_syscall_ret
        hpl.runtime.ven_syscall_cp hpl.ven_read_cp hpl.ven_read_ret))
    rw [hwant_toNat]
    simp only [show min want MAX_RW_COUNT = want from
      Nat.min_eq_left (Nat.le_trans hwant_le4096 (by decide))]
    let chunk := rem.take want; rw [show rem.take want = chunk from rfl]
    have hchunk_le_want : chunk.length ≤ want := by
      dsimp only [chunk]; rw [List.length_take]; exact Nat.min_le_left _ _
    have hchunk64 : chunk.length < 2 ^ 64 := by omega
    have hcs_r : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hcsL
    refine reaches_extract_pure (P := ⌜rb_ret.x0 = BitVec.ofNat 64 chunk.length⌝)
      (by sep_cancel; exact Entails.rfl) Entails.rfl fun hx0_r => ?_
    have hfold_chunk := chunk_read_to_uninit4096 spF chunk hchunk_le_want hwant_le4096
    sym_branch hbr_eof
    · rw [hx0_r, beq_iff_eq] at hbr_eof
      have hrem_nil : rem = [] := rem_nil_of_chunk_zero hwant_pos (cap_eq_zero_of_bv hchunk64 hbr_eof)
      have horig_eq : origStdin = acc := by rw [horig, hrem_nil, List.append_nil]
      have horig_le : origStdin.length ≤ STDIN_CAP := by rw [horig_eq]; omega
      have hsret_split : ptsToUninit sretPtr 24 =
          (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
        AtomSep.ptsToUninit_add (m := 16) (n := 8) (by decide)
      refine reaches_inspect_regs fun rbEof hrbEof => ?_
      refine reaches_bupd_ctx hfold_chunk (by sep_cancel; try exact Entails.rfl) ?_
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbEof ∗ StackBelow spF stackRem ∗
          ptsToUninit spF 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗ readSavedFrame rb ∗
          ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
          RustVecU8Buf m.Block cap ptr origStdin ∗ stdinStream [] ∗ m.Heap physCur slotsCur)
        (by rw [hout32_merge, hsret_split, horig_eq, hrem_nil]; simp only [List.drop_nil]; sep_cancel) ?_
      rw [show regsOwn rbEof = regsOwn { rbEof with
          sp := spF, x19 := sretPtr, x20 := ptr, x21 := BitVec.ofNat 64 cap,
          x25 := BitVec.ofNat 64 origStdin.length } from congrArg regsOwn (by rw [horig_eq, hrbEof])]
      dsimp only [spF, stackRem, postGoal, readSavedFrame, readStdinSpec]
      simp only [horig_le, ↓reduceIte]
      sym_steps 10; sym_stack_free; rw [ptsTo_leBytes64_pair]
      have ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩ : SimdUntouchedCs rb rbEof := by
        rw [hrbEof]; exact hcs_r
      sym_ret; sym_pack_post [cap, ptr, physCur, slotsCur]
    · have hchunk_pos : 1 ≤ chunk.length :=
        Nat.pos_of_ne_zero fun h0 => by rw [hx0_r, h0] at hbr_eof; simp at hbr_eof
      sym_branch hbr_tbz
      · have h1 := hcs.sp_eq; have h2 := hcs.x19_eq; have h3 := hcs.x20_eq; have h4 := hcs.x21_eq
        have h5 := hcs.x23_eq; have h6 := hcs.x24_eq; have h7 := hcs.x25_eq; have h8 := hcs.x26_eq
        have h9 := hcs.x27_eq; have h10 := hcs.x29_eq
        refine reaches_inspect_regs fun rbChk hrbChk => ?_
        rw [show regsOwn rbChk = regsOwn { rbChk with
            sp := spF, x0 := BitVec.ofNat 64 chunk.length, x19 := sretPtr, x20 := ptr,
            x21 := BitVec.ofNat 64 cap, x23 := BitVec.ofNat 64 want, x24 := 4096#64,
            x25 := BitVec.ofNat 64 acc.length, x26 := BitVec.ofNat 64 STDIN_CAP,
            x27 := BitVec.ofNat 64 (STDIN_CAP + 1), x29 := rb.sp - 96#64 } from congrArg regsOwn (by
          rw [hrbChk]; dsimp only; cases rb_ret
          dsimp only at hx0_r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          subst hx0_r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl)]
        sym_steps 1; sym_branch hbr_hi_want
        · exfalso; simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hwant64, Nat.mod_eq_of_lt hchunk64] at hbr_hi_want; omega
        · sym_steps 2
          simp only [bv_sub_of_le64 (by omega : STDIN_CAP < 2 ^ 64) (Nat.le_trans hacc_cap hcap_max)]
          sym_branch hbr_over_cap
          · simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : STDIN_CAP - acc.length < 2 ^ 64),
              Nat.mod_eq_of_lt hchunk64] at hbr_over_cap
            have hchunk_le_rem : chunk.length ≤ rem.length := by
              dsimp only [chunk]; rw [List.length_take]; exact Nat.min_le_right _ _
            have horig_gt : ¬ (origStdin.length ≤ STDIN_CAP) := by
              rw [horig, List.length_append]; omega
            have hsret_split8 : ptsToUninit sretPtr 24 =
                (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) :=
              AtomSep.ptsToUninit_add (m := 8) (n := 16) (by decide)
            refine reaches_inspect_regs fun rbErr hrbErr => ?_
            refine reaches_bupd_ctx hfold_chunk (by sep_cancel; try exact Entails.rfl) ?_
            refine Reaches.mono_pre (by rw [hout32_merge, hsret_split8]; sep_cancel)
              (read_stdin_overcap m sretPtr origStdin acc (rem.drop want) cap physAvail
                slotsAvail physCur slotsCur ptr rb rbErr hpl hctx hm hsp_align hsp_bound hsret_bnd
                hcap_max horig_gt (by omega) (by omega)
                (by rw [hrbErr]) (by rw [hrbErr]) (by rw [hrbErr]) (by rw [hrbErr])
                (by rw [hrbErr, hrbChk]; exact hcs_r))
          · simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : STDIN_CAP - acc.length < 2 ^ 64),
              Nat.mod_eq_of_lt hchunk64] at hbr_over_cap
            let needed := acc.length + chunk.length
            have hneed_le : needed ≤ STDIN_CAP := by dsimp only [needed]; omega
            have hneed64 : needed < 2 ^ 64 := by omega
            let JoinRegs (newCap : Nat) (newPtr : BitVec 64) (rbM : MachineRegs) : Prop :=
              rbM.sp = spF ∧ rbM.x19 = sretPtr ∧ rbM.x20 = newPtr ∧
              rbM.x22 = BitVec.ofNat 64 newCap ∧ rbM.x23 = BitVec.ofNat 64 chunk.length ∧
              rbM.x24 = 4096#64 ∧ rbM.x25 = BitVec.ofNat 64 acc.length ∧
              rbM.x26 = BitVec.ofNat 64 STDIN_CAP ∧ rbM.x27 = BitVec.ofNat 64 (STDIN_CAP + 1) ∧
              rbM.x28 = BitVec.ofNat 64 needed ∧ rbM.x29 = rb.sp - 96#64 ∧ SimdUntouchedCs rb rbM
            have hjoin : ∀ (newCap physNext slotsNext : Nat) (newPtr : BitVec 64)
                (rbM : MachineRegs), needed ≤ newCap → newCap ≤ STDIN_CAP → 4096 ≤ newCap →
                physAvail - IO_CALL_PHYS + remGrowPhys STDIN_CAP newCap ≤ physNext →
                slotsAvail - IO_CALL_SLOTS +
                  remGrowSteps STDIN_CAP newCap * IO_STEP_SLOTS ≤ slotsNext →
                JoinRegs newCap newPtr rbM →
                Reaches onExit (pl.atomAddr ioReadStdinAtom.id + 204#64)
                  (ctx ∗ regsOwn rbM ∗ StackBelow spF stackRem ∗ ptsTo spF .full chunk ∗
                    ptsToUninit (spF + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                    ptsToUninit (spF + BitVec.ofNat 64 want) (4096 - want) ∗
                    ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8 ∗
                    readSavedFrame rb ∗ ptsToUninit sretPtr 24 ∗
                    RustVecU8Buf m.Block newCap newPtr acc ∗
                    stdinStream (rem.drop want) ∗ m.Heap physNext slotsNext) postGoal := by
              rintro newCap physNext slotsNext newPtr rbM hneed_nc hnc_max hnc_4096 hphysN hslotsN
                ⟨hspM, hx19M, hx20M, hx22M, hx23M, hx24M, hx25M, hx26M, hx27M, hx28M, hx29M, hcsM⟩
              rw [show regsOwn rbM = regsOwn { rbM with
                  sp := spF, x19 := sretPtr, x20 := newPtr, x22 := BitVec.ofNat 64 newCap,
                  x23 := BitVec.ofNat 64 chunk.length, x24 := 4096#64,
                  x25 := BitVec.ofNat 64 acc.length, x26 := BitVec.ofNat 64 STDIN_CAP,
                  x27 := BitVec.ofNat 64 (STDIN_CAP + 1), x28 := BitVec.ofNat 64 needed,
                  x29 := rb.sp - 96#64 } from congrArg regsOwn (by
                cases rbM; dsimp only at hspM hx19M hx20M hx22M hx23M hx24M hx25M hx26M hx27M hx28M hx29M
                subst hspM hx19M hx20M hx22M hx23M hx24M hx25M hx26M hx27M hx28M hx29M; rfl)]
              sym_steps 3
              have _hmc : newCap ≠ 0 ∧ acc.length + chunk.length ≤ newCap ∧ newCap < 2 ^ 63 ∧
                  spF.toNat + chunk.length ≤ 2 ^ 64 :=
                ⟨by omega, hneed_nc, by omega, by dsimp only [spF]; omega⟩
              sym_call (memcpy_append_vec_sym_ok m.Block newCap newPtr spF acc chunk hpl hctx)
              have hcs_mc : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hcsM
              have hlen_app : (acc ++ chunk).length = needed := List.length_append
              refine reaches_inspect_regs fun rbPostMc hrbPostMc => ?_
              refine reaches_bupd_ctx hfold_chunk (by sep_cancel; try exact Entails.rfl) ?_
              rw [show regsOwn rbPostMc = regsOwn { rbPostMc with
                  sp := spF, x19 := sretPtr, x20 := newPtr, x22 := BitVec.ofNat 64 newCap,
                  x24 := 4096#64, x26 := BitVec.ofNat 64 STDIN_CAP,
                  x27 := BitVec.ofNat 64 (STDIN_CAP + 1), x28 := BitVec.ofNat 64 needed,
                  x29 := rb.sp - 96#64 } from congrArg regsOwn (by rw [hrbPostMc])]
              sym_steps 6
              simp only [bv_sub_of_le64 (a := STDIN_CAP + 1) (b := needed) (by omega) (by omega)]
              sym_branch hbr_back
              · have horig' : origStdin = (acc ++ chunk) ++ rem.drop want := by
                  rw [List.append_assoc, show chunk = rem.take want from rfl,
                    List.take_append_drop, horig]
                refine reaches_inspect_regs fun rbNext hrbNext =>
                  Reaches.mono_pre (by sep_cancel)
                    (ih (acc ++ chunk) (rem.drop want) newCap physNext slotsNext newPtr rbNext
                      (by rw [hlen_app]; dsimp only [needed]; omega) horig'
                      (by rw [hlen_app]; exact hneed_nc) hnc_max (.inr hnc_4096) hphysN hslotsN
                      (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext])
                      (by rw [hrbNext]; dsimp only; rw [hlen_app]; exact bv_min_next (by omega))
                      (by rw [hrbNext]) (by rw [hrbNext]; dsimp only; rw [hlen_app])
                      (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext])
                      (by rw [hrbNext, hrbPostMc]; exact hcs_mc))
              · exfalso; simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hneed64] at hbr_back
                change ¬ needed ≤ 1048576 at hbr_back; omega
            sym_steps 2
            simp only [show BitVec.ofNat 64 chunk.length + BitVec.ofNat 64 acc.length =
                BitVec.ofNat 64 needed from by rw [bv_add_nat64 (by omega), Nat.add_comm]]
            sym_branch hbr_fits
            · simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hneed64, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at hbr_fits
              have hcap_4096 : 4096 ≤ cap := by rcases hcap_ge with rfl | h <;> omega
              sym_steps 2; refine reaches_inspect_regs fun rbFits hrbFits => ?_
              refine Reaches.mono_pre (by sep_cancel)
                (hjoin cap physCur slotsCur ptr rbFits hbr_fits hcap_max hcap_4096 hphys hslots
                  (by rw [hrbFits]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    by rw [hrbChk]; exact hcs_r⟩))
            · simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hneed64, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at hbr_fits
              have hcap_lt : cap < needed := by omega
              sym_steps 2; let initCur := if cap = 0 then 4096 else cap
              refine reaches_inspect_regs fun rbD0 hrbD0 => ?_
              refine read_stdin_dbl_loop hcode cap needed spF hspF_al hcap_lt hneed_le initCur rbD0
                (by dsimp only [initCur]; split <;> omega) (by dsimp only [initCur]; split <;> omega)
                (by dsimp only [initCur]; by_cases hc0 : cap = 0 <;> simp [hc0])
                (by rw [hrbD0]) (by rw [hrbD0]; exact bv_init_cur (by omega)) (by rw [hrbD0]) ?_
              intro finalCur rbDOut hfc_ge hfc_4096 hfc_hi hfc_dbl hspO hx9O hkeepO
              simp only [DblKeepRegs, hrbD0] at hkeepO
              rcases hkeepO with ⟨h19O, h20O, h21O, h23O, h24O, h25O, h26O, h27O, h28O, h29O, h0O, hsimdO⟩
              have hcsO : SimdUntouchedCs rb rbDOut := by
                unfold SimdUntouchedCs; rw [hsimdO, hrbChk]; exact hcs_r
              let newCap := min finalCur STDIN_CAP
              have hnc_need : needed ≤ newCap := Nat.le_min.mpr ⟨hfc_ge, hneed_le⟩
              have hnc_lt : cap < newCap := Nat.lt_of_lt_of_le hcap_lt hnc_need
              have hnc_max : newCap ≤ STDIN_CAP := Nat.min_le_right _ _
              have hnc_4096 : 4096 ≤ newCap := Nat.le_min.mpr ⟨hfc_4096, by omega⟩
              have hnc_dbl : 2 * cap ≤ newCap ∨ newCap = STDIN_CAP := newCap_dbl_or_max hfc_dbl
              have hnc_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [show regsOwn rbDOut = regsOwn { rbDOut with
                  sp := spF, x0 := BitVec.ofNat 64 chunk.length, x9 := BitVec.ofNat 64 finalCur,
                  x19 := sretPtr, x20 := ptr, x21 := BitVec.ofNat 64 cap,
                  x23 := BitVec.ofNat 64 want, x24 := 4096#64, x25 := BitVec.ofNat 64 acc.length,
                  x26 := BitVec.ofNat 64 STDIN_CAP, x27 := BitVec.ofNat 64 (STDIN_CAP + 1),
                  x28 := BitVec.ofNat 64 needed, x29 := rb.sp - 96#64 } from congrArg regsOwn (by
                cases rbDOut; dsimp only at hspO h0O hx9O h19O h20O h21O h23O h24O h25O h26O h27O h28O h29O
                subst hspO h0O hx9O h19O h20O h21O h23O h24O h25O h26O h27O h28O h29O; rfl)]
              sym_steps 5
              simp only [show (1048576#64 : BitVec 64) = BitVec.ofNat 64 STDIN_CAP from rfl,
                bv_min_cap (by omega : finalCur < 2 ^ 64) (by omega : STDIN_CAP < 2 ^ 64),
                show min finalCur STDIN_CAP = newCap from rfl,
                bv_sub_of_le64 (a := cap) (b := acc.length) (by omega) hacc_cap,
                bv_sub_of_le64 (a := newCap) (b := acc.length) (by omega) (by omega)]
              sym_branch hbr_grow_hi
              · sym_steps 1; sym_branch hbr_lo_len
                · exfalso; simp only [decide_eq_true_eq, BitVec.lt_def, hnc_toNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64)] at hbr_lo_len; omega
                · sym_steps 5; simp only [sub96_sub32]
                  have hstack_fg : 32 + max m.mallocStackNeed (max 64 m.reallocStackNeed) ≤ stackRem := by
                    dsimp only [stackRem]; omega
                  sym_call (io_finish_grow_vec_atom_ok m (rb.sp - 128#64) ptr acc STDIN_CAP cap newCap
                    physAvail slotsAvail physCur slotsCur hpl hctx hm)
                  sym_open_inv as ⟨newPtr, physNext, slotsNext, hphysN, hslotsN⟩
                  have hcs_fg : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hcsO
                  have hx29_m32 := sub96_add_m32 rb.sp; have hx29_m24 := sub96_add_m24 rb.sp
                  dsimp only [ptsToU64]; sym_steps 2; sym_branch _hbr_fg_err; sym_steps 2
                  refine reaches_inspect_regs fun rbAfterFg hrbAfterFg => ?_
                  refine reaches_bupd_ctx
                    (out24_to_uninit (rb.sp - 128#64) 0#64 newPtr (BitVec.ofNat 64 newCap))
                    (by dsimp only [ptsToU64]; sep_cancel; try exact Entails.rfl) ?_
                  refine Reaches.mono_pre (by sep_cancel)
                    (hjoin newCap physNext slotsNext newPtr rbAfterFg hnc_need hnc_max hnc_4096
                      hphysN hslotsN (by rw [hrbAfterFg]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                        rfl, rfl, rfl, rfl, hcs_fg⟩))
              · exfalso; simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : cap - acc.length < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : newCap - acc.length < 2 ^ 64)] at hbr_grow_hi; omega
      · exfalso
        rw [hx0_r, BitVec.getLsbD_ofNat,
          Nat.testBit_lt_two_pow (by omega : chunk.length < 2 ^ 63)] at hbr_tbz
        exact Bool.noConfusion hbr_tbz

end LibsignalBinary.Proofs.Cli.IoReadStdin

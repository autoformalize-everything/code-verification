/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.IoReadHelpers
import LibsignalBinary.Proofs.Runtime.FileIo

/-!
# `libsignal_cli_io::read_file` Bounded Read Loop (`LibsignalBinary.Proofs.Cli.IoReadFile`)

Verifies the geometric capacity-doubling and bounded `read` loop (`ioReadFileAtom + 0xd8`) for
existing files in `libsignal_cli_io::read_file` ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.IoReadFile

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails AbiCallOk CodeAtomLoaded Dfrac MachineRegs StackBelow
  CalleeSavedPreserved regsOwn ptsTo ptsToU64 ptsToUninit fdOwn fdCredit fsEntries cStringOfBytes
  Reaches)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Defs (stdioOpenTok openatCap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.FileIo (musl_close_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.IoBase (ioReadFileAtom IoPlacement IoLoadedCtx
  musl_read_file_sym_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  remGrowPhys remGrowSteps RustVecU8Buf rustVecU8Buf_zero_pure chunk_read_to_uninit4096
  reaches_extract_pure readFileExistingSpec reaches_inspect_regs
  bv_sub_of_le64 bv_add_nat64 readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
  ze32_zero_orr fd_slt_zero_false ptsTo_leBytes64_pair out24_to_uninit SimdUntouchedCs
  simdUntouchedCs_trans readSavedFrame sp_minus_128_sret_props)
open LibsignalBinary.Proofs.Cli.IoReadHelpers (drop_length_append sp_sub_align16 sub96_sub32
  sub96_add_m32 sub96_add_m24 ptsToUninit_out32 ptsToUninit_4096_split cap_eq_zero_of_bv
  bv_shl1_ubfm bv_init_cur bv_min_cap bv_min_next rem_nil_of_chunk_zero newCap_dbl_or_max
  reaches_bupd_ctx finishGrowVecSpec_frameX16 finishGrowVecSpec_frameX30 io_finish_grow_vec_atom_ok
  memcpyAppendVecSpec_frameX16 memcpyAppendVecSpec_frameX30 memcpy_append_vec_sym_ok
  deallocVecBufSpec_frameX16 deallocVecBufSpec_frameX30 io_dealloc_vec_buf_ok
  DblKeepRegs dblKeepRegs_trans)

attribute [local simp]
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append ze32_zero_orr
  finishGrowVecSpec_frameX16 finishGrowVecSpec_frameX30
  memcpyAppendVecSpec_frameX16 memcpyAppendVecSpec_frameX30
  deallocVecBufSpec_frameX16 deallocVecBufSpec_frameX30

abbrev rdDesc (pathBytes : List (BitVec 8)) (cloexec : Bool) (off : Nat) : FdEntry :=
  { path := cStringOfBytes pathBytes, accMode := .rdonly, append := false,
    cloexec := cloexec, offset := off }

/-- Geometric capacity-doubling loop at `ioReadFileAtom + 0x12c` (`+ 300#64`). -/
private theorem read_file_dbl_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl) (cap needed : Nat) (spF : BitVec 64)
    (hspF_al : spF.toNat % 16 = 0) (hcap_lt : cap < needed) (hneed_le : needed ≤ FILE_CAP)
    (cur : Nat) (rbD : MachineRegs)
    (h4096 : 4096 ≤ cur) (hcur_hi : cur ≤ 2 * FILE_CAP) (hcap_or : cur = cap ∨ 2 * cap ≤ cur)
    (hspD : rbD.sp = spF) (hx8 : rbD.x8 = BitVec.ofNat 64 cur)
    (hx27 : rbD.x27 = BitVec.ofNat 64 needed)
    (hk : ∀ (finalCur : Nat) (rbOut : MachineRegs),
      needed ≤ finalCur → 4096 ≤ finalCur → finalCur ≤ 2 * FILE_CAP → 2 * cap ≤ finalCur →
      rbOut.sp = spF → rbOut.x9 = BitVec.ofNat 64 finalCur → DblKeepRegs rbD rbOut →
      Reaches onExit (pl.atomAddr ioReadFileAtom.id + 316#64)
        (ctx ∗ regsOwn rbOut ∗ rest) post) :
    Reaches onExit (pl.atomAddr ioReadFileAtom.id + 300#64)
      (ctx ∗ regsOwn rbD ∗ rest) post := by
  have hfc_val : FILE_CAP = 2097152 := rfl
  have hneed64 : needed < 2 ^ 64 := by omega
  generalize hfuel : needed - cur = fuel
  induction fuel using Nat.strongRecOn generalizing cur rbD with
  | ind fuel ih =>
    have hcur64 : cur < 2 ^ 64 := by omega
    rw [show regsOwn rbD = regsOwn { rbD with
        sp := spF, x8 := BitVec.ofNat 64 cur, x27 := BitVec.ofNat 64 needed } from
      congrArg regsOwn (by cases rbD; dsimp only at hspD hx8 hx27; subst hspD hx8 hx27; rfl)]
    sym_steps 3; sym_branch hbr_lo
    · simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hneed64] at hbr_lo
      refine reaches_inspect_regs fun rbNext hrbNext => ?_
      have hx8_shl : rbNext.x8 = BitVec.ofNat 64 (2 * cur) := by
        rw [hrbNext]; exact bv_shl1_ubfm (by omega)
      have hkeep : DblKeepRegs rbD rbNext := by
        rw [hrbNext]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx27.symm, rfl, rfl, rfl, rfl⟩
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
          (by rw [hrbOut]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx27.symm, rfl, rfl, rfl, rfl⟩)

private theorem read_file_close_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (entries : FsPath → Option FsEntry)
    (pathBytes content : List (BitVec 8)) (fd physAvail slotsAvail off : Nat) (cloexec : Bool)
    (sretRest : SepProp) (rb rbC : MachineRegs) (hpl : IoPlacement pl)
    (hctx : ctx ⊢ IoLoadedCtx pl) (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_bound : 8320 ≤ rb.sp.toNat) (hfd_ge : 3 ≤ fd) (hfd_lt : fd < FsState.maxOpenFds)
    (hspC : rbC.sp = rb.sp - 8320#64) (h19C : rbC.x19 = BitVec.ofNat 64 fd)
    (hcsC : SimdUntouchedCs rb rbC)
    (hpost : (openatCap ∗ fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ sretRest) ⊢
      (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries pathBytes content
        physAvail slotsAvail).post rb rb) :
    Reaches onExit (pl.atomAddr ioReadFileAtom.id + 500#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow (rb.sp - 8320#64)
          (112 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
        ptsToUninit (rb.sp - 8320#64) 4096 ∗ ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗
        ptsToUninit (rb.sp - 128#64) 32 ∗ readSavedFrame rb ∗
        fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec off) ∗
        stdioOpenTok ∗
        fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ sretRest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
          (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries pathBytes content
            physAvail slotsAvail).post rb rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hven_close := hpl.ven_read_file_close
  have ⟨hfd_slt, hfd_ze, _⟩ := fd_slt_zero_false hfd_lt
  have hfd_nat : (BitVec.ofNat 64 fd).toNat = fd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FsState.maxOpenFds] at hfd_lt; omega)]
  have hspF_al : (rb.sp - 8320#64).toNat % 16 = 0 := sp_sub_align16 hsp_align (by decide) hsp_bound
  rw [show regsOwn rbC = regsOwn { rbC with sp := rb.sp - 8320#64, x19 := BitVec.ofNat 64 fd } from
    congrArg regsOwn (by cases rbC; dsimp only at hspC h19C; subst hspC h19C; rfl)]
  sym_steps 1; simp only [ze32_zero_orr, hfd_ze]
  have hstack_cl : 48 ≤ 112 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) := by
    omega
  have _hcl1 : 3 ≤ (BitVec.ofNat 64 fd).toNat := by rw [hfd_nat]; exact hfd_ge
  have _hcl2 : (BitVec.ofNat 64 fd).toNat < FsState.maxOpenFds := by rw [hfd_nat]; exact hfd_lt
  sym_call (musl_close_in_runtime_ctx (onExit := onExit) (BitVec.ofNat 64 fd)
    (rdDesc pathBytes cloexec off) hpl.runtime hrt)
  have hcs_cl : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hcsC
  refine reaches_inspect_regs fun rbEnd hrbEnd => ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbEnd ∗ StackBelow (rb.sp - 8320#64)
      (112 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
    ptsToUninit (rb.sp - 8320#64) 4096 ∗ ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗
    ptsToUninit (rb.sp - 128#64) 32 ∗ readSavedFrame rb ∗
    (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries
      pathBytes content physAvail slotsAvail).post rb rb)
    (by sep_cancel; exact Entails.trans (by unfold openatCap; sep_perm) hpost) ?_
  rw [show regsOwn rbEnd = regsOwn { rbEnd with sp := rb.sp - 8320#64 } from
    congrArg regsOwn (by have hs : rbEnd.sp = rb.sp - 8320#64 := by rw [hrbEnd]
                         cases rbEnd; dsimp only at hs; subst hs; rfl)]
  dsimp only [readSavedFrame, readFileExistingSpec]; sym_steps 9; sym_stack_free
  have ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩ : SimdUntouchedCs rb rbEnd := by
    rw [hrbEnd]; exact hcs_cl
  sym_ret

/-- Main bounded file-read loop at `ioReadFileAtom + 0xd8` (`+ 216#64`). -/
theorem read_file_existing_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes content : List (BitVec 8))
    (fd physAvail slotsAvail : Nat) (cloexec : Bool) (rb : MachineRegs)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 8320 ≤ rb.sp.toNat)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hnorm_ne : (normalizePath (cStringOfBytes pathBytes)).isEmpty = false)
    (hentries : entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content))
    (hfd_ge : 3 ≤ fd) (hfd_lt : fd < FsState.maxOpenFds) :
    let spF := rb.sp - 8320#64
    let chunkPtr := spF + 4096#64
    let stackRem := 112 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
    let postGoal : BitVec 64 → SepProp := fun pc' => ⌜pc' = rb.x30⌝ ∗ AtomSep.sepExists fun rb' =>
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
        (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries pathBytes content
          physAvail slotsAvail).post rb rb'
    ∀ (remFuel : Nat) (acc rem : List (BitVec 8)) (cap physCur slotsCur : Nat) (ptr : BitVec 64)
      (rbL : MachineRegs),
      FILE_CAP + 1 - acc.length ≤ remFuel → content = acc ++ rem → acc.length ≤ cap →
      cap ≤ FILE_CAP → (cap = 0 ∨ 4096 ≤ cap) →
      physAvail - IO_CALL_PHYS + remGrowPhys FILE_CAP cap ≤ physCur →
      slotsAvail - IO_CALL_SLOTS + remGrowSteps FILE_CAP cap * IO_STEP_SLOTS ≤ slotsCur →
      rbL.sp = spF → rbL.x19 = BitVec.ofNat 64 fd → rbL.x20 = ptr →
      rbL.x21 = BitVec.ofNat 64 cap →
      rbL.x23 = BitVec.ofNat 64 (min (FILE_CAP + 1 - acc.length) 4096) →
      rbL.x24 = sretPtr → rbL.x25 = 4096#64 → rbL.x26 = BitVec.ofNat 64 FILE_CAP →
      rbL.x28 = BitVec.ofNat 64 acc.length → rbL.x29 = rb.sp - 96#64 → SimdUntouchedCs rb rbL →
      Reaches onExit (pl.atomAddr ioReadFileAtom.id + 216#64)
        (ctx ∗ regsOwn rbL ∗ StackBelow spF stackRem ∗ ptsToUninit spF 4096 ∗
          ptsToUninit chunkPtr 4096 ∗ ptsToUninit (rb.sp - 128#64) 24 ∗
          ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗ ptsToUninit sretPtr 24 ∗
          RustVecU8Buf m.Block cap ptr acc ∗
          fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec acc.length) ∗
          stdioOpenTok ∗
          fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physCur slotsCur)
        postGoal := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hven_read := hpl.ven_read_file_read; have hven_memcpy := hpl.ven_read_file_memcpy
  have hven_fg := hpl.ven_read_file_fg; have hven_dealloc := hpl.ven_read_file_dealloc
  have ⟨hfd_slt, hfd_ze, _⟩ := fd_slt_zero_false hfd_lt
  have hfd_nat : (BitVec.ofNat 64 fd).toNat = fd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FsState.maxOpenFds] at hfd_lt; omega)]
  have ⟨hout_nz, hout_al, hout_bnd, hchunk_bnd0⟩ := sp_minus_128_sret_props hsp_align (by omega)
  have hfc_val : FILE_CAP = 2097152 := rfl
  intro spF chunkPtr stackRem postGoal
  have hspF_al : spF.toNat % 16 = 0 := sp_sub_align16 hsp_align (by decide) hsp_bound
  have hchunk_bnd : chunkPtr.toNat + 4096 ≤ 2 ^ 64 := by
    rw [show chunkPtr = rb.sp - 4224#64 by dsimp only [chunkPtr, spF]; bv_omega]; exact hchunk_bnd0
  have hout32_merge := ptsToUninit_out32 rb.sp
  intro remFuel; induction remFuel with
  | zero => intro acc _ cap _ _ _ _ hfuel _ hacc_cap hcap_max; exfalso; omega
  | succ fuel ih =>
    intro acc rem cap physCur slotsCur ptr rbL hfuel hcontent hacc_cap hcap_max hcap_ge
      hphys hslots hspL hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx28 hx29 hcsL
    let want := min (FILE_CAP + 1 - acc.length) 4096
    have hwant_pos : 1 ≤ want := by dsimp only [want]; omega
    have hwant_le4096 : want ≤ 4096 := Nat.min_le_right _ _
    have hwant64 : want < 2 ^ 64 := by omega
    have hwant_toNat : (BitVec.ofNat 64 want).toNat = want := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64]
    rw [show regsOwn rbL = regsOwn { rbL with
        sp := spF, x19 := BitVec.ofNat 64 fd, x20 := ptr, x21 := BitVec.ofNat 64 cap,
        x23 := BitVec.ofNat 64 want, x24 := sretPtr, x25 := 4096#64,
        x26 := BitVec.ofNat 64 FILE_CAP, x28 := BitVec.ofNat 64 acc.length,
        x29 := rb.sp - 96#64 } from congrArg regsOwn (by
      cases rbL; dsimp only [want] at hspL hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx28 hx29 ⊢
      subst hspL hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx28 hx29; rfl)]
    rw [ptsToUninit_4096_split chunkPtr hwant_le4096]
    sym_steps 3; simp only [ze32_zero_orr, hfd_ze]
    have hstack_read : 32 ≤ stackRem := by dsimp only [stackRem]; omega
    have _hr1 : 3 ≤ (BitVec.ofNat 64 fd).toNat := by rw [hfd_nat]; exact hfd_ge
    have _hr2 : (BitVec.ofNat 64 fd).toNat < FsState.maxOpenFds := by rw [hfd_nat]; exact hfd_lt
    have _hr3 : acc.length + (BitVec.ofNat 64 want).toNat ≤ MAX_LFS_FILESIZE := by
      rw [hwant_toNat]; dsimp [MAX_LFS_FILESIZE]; omega
    have _hr4 : (BitVec.ofNat 64 want).toNat ≤ MAX_RW_COUNT := by
      rw [hwant_toNat]; exact Nat.le_trans hwant_le4096 (by decide)
    have _hr5 : BitVec.ofNat 64 want = 0#64 → (spF + 4096#64).toNat ≤ USER_VA_LIMIT := fun hz => by
      have := cap_eq_zero_of_bv hwant64 hz; omega
    sym_call (musl_read_file_sym_ok (onExit := onExit) (BitVec.ofNat 64 fd) dqFs
      (rdDesc pathBytes cloexec acc.length) entries content hpl hctx)
    rw [hwant_toNat, show spF + 4096#64 = chunkPtr from rfl]
    have hdrop : content.drop acc.length = rem := by rw [hcontent]; exact drop_length_append acc rem
    simp only [hdrop]; let chunk := rem.take want; rw [show rem.take want = chunk from rfl]
    have hchunk_le_want : chunk.length ≤ want := by
      dsimp only [chunk]; rw [List.length_take]; exact Nat.min_le_left _ _
    have hchunk64 : chunk.length < 2 ^ 64 := by omega
    rw [show spF + BitVec.ofNat 64 (4096 + chunk.length) = chunkPtr + BitVec.ofNat 64 chunk.length from by
      dsimp only [chunkPtr]; rw [BitVec.add_assoc, show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl,
        bv_add_nat64 (by omega)]]
    have hrd_fold : rdDesc pathBytes cloexec (acc.length + chunk.length) =
        { path := cStringOfBytes pathBytes, accMode := .rdonly, append := false,
          cloexec := cloexec, offset := acc.length + chunk.length } := rfl
    rw [← hrd_fold]
    have hcs_r : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hcsL
    refine reaches_extract_pure (P := ⌜rb_ret.x0 = BitVec.ofNat 64 chunk.length⌝)
      (by sep_cancel; exact Entails.rfl) Entails.rfl fun hx0_r => ?_
    have hfold_chunk := chunk_read_to_uninit4096 chunkPtr chunk hchunk_le_want hwant_le4096
    sym_branch hbr_eof
    · rw [hx0_r, beq_iff_eq] at hbr_eof
      have hrem_nil : rem = [] := rem_nil_of_chunk_zero hwant_pos (cap_eq_zero_of_bv hchunk64 hbr_eof)
      have hcont_eq : content = acc := by rw [hcontent, hrem_nil, List.append_nil]
      have hcont_le : content.length ≤ FILE_CAP := by rw [hcont_eq]; omega
      have hsret_split : ptsToUninit sretPtr 24 =
          (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
        AtomSep.ptsToUninit_add (m := 16) (n := 8) (by decide)
      refine reaches_inspect_regs fun rbEof hrbEof => ?_
      refine reaches_bupd_ctx hfold_chunk (by sep_cancel; try exact Entails.rfl) ?_
      rw [hsret_split, ← hcont_eq]
      rw [show regsOwn rbEof = regsOwn { rbEof with
          sp := spF, x19 := BitVec.ofNat 64 fd, x20 := ptr, x21 := BitVec.ofNat 64 cap,
          x24 := sretPtr, x28 := BitVec.ofNat 64 content.length } from
        congrArg regsOwn (by rw [hcont_eq, hrbEof])]
      sym_steps 3; rw [ptsTo_leBytes64_pair]
      refine reaches_inspect_regs fun rbToCl hrbToCl => ?_
      refine Reaches.mono_pre (by rw [hout32_merge]; dsimp only [ptsToU64]; sep_cancel)
        (read_file_close_ret m sretPtr pathPtr dqFs dqPath entries pathBytes content fd
          physAvail slotsAvail _ cloexec
          (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (sretPtr + 8#64) .full ptr ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 content.length) ∗
            RustVecU8Buf m.Block cap ptr content ∗ m.Heap physCur slotsCur)
          rb rbToCl hpl hctx hsp_align hsp_bound hfd_ge hfd_lt
          (by rw [hrbToCl]) (by rw [hrbToCl]) (by rw [hrbToCl, hrbEof]; exact hcs_r) (by
            dsimp only [readFileExistingSpec]; simp only [hcont_le, ↓reduceIte]; sep_cancel
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ cap)
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ ptr)
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ physCur)
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ slotsCur)
            exact AtomSep.pure_sepConj_intro_left ⟨hcap_max, by omega, by omega⟩ (by sep_perm)))
    · have hchunk_pos : 1 ≤ chunk.length :=
        Nat.pos_of_ne_zero fun h0 => by rw [hx0_r, h0] at hbr_eof; simp at hbr_eof
      sym_branch hbr_tbz
      · have h1 := hcs.sp_eq; have h2 := hcs.x19_eq; have h3 := hcs.x20_eq; have h4 := hcs.x21_eq
        have h5 := hcs.x23_eq; have h6 := hcs.x24_eq; have h7 := hcs.x25_eq; have h8 := hcs.x26_eq
        have h9 := hcs.x28_eq; have h10 := hcs.x29_eq
        refine reaches_inspect_regs fun rbChk hrbChk => ?_
        rw [show regsOwn rbChk = regsOwn { rbChk with
            sp := spF, x0 := BitVec.ofNat 64 chunk.length, x19 := BitVec.ofNat 64 fd, x20 := ptr,
            x21 := BitVec.ofNat 64 cap, x23 := BitVec.ofNat 64 want, x24 := sretPtr,
            x25 := 4096#64, x26 := BitVec.ofNat 64 FILE_CAP, x28 := BitVec.ofNat 64 acc.length,
            x29 := rb.sp - 96#64 } from congrArg regsOwn (by
          rw [hrbChk]; dsimp only; cases rb_ret
          dsimp only at hx0_r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          subst hx0_r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl)]
        sym_steps 1; sym_branch hbr_hi_want
        · exfalso; simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hwant64, Nat.mod_eq_of_lt hchunk64] at hbr_hi_want; omega
        · sym_steps 2
          simp only [bv_sub_of_le64 (by omega : FILE_CAP < 2 ^ 64) (Nat.le_trans hacc_cap hcap_max)]
          sym_branch hbr_over_cap
          · simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : FILE_CAP - acc.length < 2 ^ 64),
              Nat.mod_eq_of_lt hchunk64] at hbr_over_cap
            have hchunk_le_rem : chunk.length ≤ rem.length := by
              dsimp only [chunk]; rw [List.length_take]; exact Nat.min_le_right _ _
            have hcont_gt : ¬ (content.length ≤ FILE_CAP) := by
              rw [hcontent, List.length_append]; omega
            have hsret_split8 : ptsToUninit sretPtr 24 =
                (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) :=
              AtomSep.ptsToUninit_add (m := 8) (n := 16) (by decide)
            have hclose_err : ∀ (physF : Nat) (rbToCl : MachineRegs),
                physAvail - IO_CALL_PHYS ≤ physF →
                rbToCl.sp = spF → rbToCl.x19 = BitVec.ofNat 64 fd → SimdUntouchedCs rb rbToCl →
                Reaches onExit (pl.atomAddr ioReadFileAtom.id + 500#64)
                  (ctx ∗ regsOwn rbToCl ∗ StackBelow spF stackRem ∗ ptsToUninit spF 4096 ∗
                    ptsToUninit chunkPtr 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
                    readSavedFrame rb ∗
                    fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (acc.length + chunk.length)) ∗
                    stdioOpenTok ∗
                    fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗
                    ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                    m.Heap physF slotsCur) postGoal := fun physF rbToCl hpf hspC h19C hcsC =>
              read_file_close_ret m sretPtr pathPtr dqFs dqPath entries pathBytes content fd
                physAvail slotsAvail _ cloexec
                (ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                  m.Heap physF slotsCur)
                rb rbToCl hpl hctx hsp_align hsp_bound hfd_ge hfd_lt hspC h19C hcsC (by
                  dsimp only [readFileExistingSpec]; simp only [hcont_gt, ↓reduceIte]; sep_cancel
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _ physF)
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _ slotsCur)
                  exact AtomSep.pure_sepConj_intro_left ⟨hpf, by omega⟩ (by sep_perm))
            refine reaches_inspect_regs fun rbErr hrbErr => ?_
            refine reaches_bupd_ctx hfold_chunk (by sep_cancel; try exact Entails.rfl) ?_
            rw [hsret_split8, hrbErr]; sym_steps 3; sym_branch hbr_cap0
            · simp only [beq_iff_eq] at hbr_cap0
              have hcap_z : cap = 0 := cap_eq_zero_of_bv (by omega) hbr_cap0; subst hcap_z
              refine reaches_extract_pure (by sep_cancel; try exact Entails.rfl)
                (rustVecU8Buf_zero_pure m.Block ptr acc) fun _ => ?_
              refine reaches_inspect_regs fun rbToCl hrbToCl =>
                Reaches.mono_pre (by rw [hout32_merge]; sep_cancel)
                  (hclose_err physCur rbToCl (by omega) (by rw [hrbToCl]) (by rw [hrbToCl])
                    (by rw [hrbToCl, hrbChk]; exact hcs_r))
            · have hcap_nz : cap ≠ 0 := by rintro rfl; simp at hbr_cap0
              sym_steps 3
              have hstack_free : m.freeStackNeed ≤ stackRem := by dsimp only [stackRem]; omega
              sym_call (io_dealloc_vec_buf_ok m ptr acc cap physCur slotsCur hpl hctx hm)
              have hcs_dl : SimdUntouchedCs rb rb_ret :=
                simdUntouchedCs_trans hcs (by rw [hrbChk]; exact hcs_r)
              refine reaches_inspect_regs fun rbToCl hrbToCl =>
                Reaches.mono_pre (by rw [hout32_merge]; sep_cancel)
                  (hclose_err (physCur + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) rbToCl
                    (by omega) (by rw [hrbToCl]) (by rw [hrbToCl])
                    (by unfold SimdUntouchedCs; rw [hrbToCl]; exact hcs_dl))
          · simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : FILE_CAP - acc.length < 2 ^ 64),
              Nat.mod_eq_of_lt hchunk64] at hbr_over_cap
            let needed := acc.length + chunk.length
            have hneed_le : needed ≤ FILE_CAP := by dsimp only [needed]; omega
            have hneed64 : needed < 2 ^ 64 := by omega
            let JoinRegs (newCap : Nat) (newPtr : BitVec 64) (rbM : MachineRegs) : Prop :=
              rbM.sp = spF ∧ rbM.x19 = BitVec.ofNat 64 fd ∧ rbM.x20 = newPtr ∧
              rbM.x22 = BitVec.ofNat 64 newCap ∧ rbM.x23 = BitVec.ofNat 64 chunk.length ∧
              rbM.x24 = sretPtr ∧ rbM.x25 = 4096#64 ∧ rbM.x26 = BitVec.ofNat 64 FILE_CAP ∧
              rbM.x27 = BitVec.ofNat 64 needed ∧ rbM.x28 = BitVec.ofNat 64 acc.length ∧
              rbM.x29 = rb.sp - 96#64 ∧ SimdUntouchedCs rb rbM
            have hjoin : ∀ (newCap physNext slotsNext : Nat) (newPtr : BitVec 64)
                (rbM : MachineRegs), needed ≤ newCap → newCap ≤ FILE_CAP → 4096 ≤ newCap →
                physAvail - IO_CALL_PHYS + remGrowPhys FILE_CAP newCap ≤ physNext →
                slotsAvail - IO_CALL_SLOTS + remGrowSteps FILE_CAP newCap * IO_STEP_SLOTS ≤ slotsNext →
                JoinRegs newCap newPtr rbM →
                Reaches onExit (pl.atomAddr ioReadFileAtom.id + 348#64)
                  (ctx ∗ regsOwn rbM ∗ StackBelow spF stackRem ∗ ptsToUninit spF 4096 ∗
                    ptsTo chunkPtr .full chunk ∗
                    ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                    ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                    ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8 ∗
                    readSavedFrame rb ∗ ptsToUninit sretPtr 24 ∗
                    RustVecU8Buf m.Block newCap newPtr acc ∗
                    fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec needed) ∗
                    stdioOpenTok ∗
                    fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗
                    m.Heap physNext slotsNext) postGoal := by
              rintro newCap physNext slotsNext newPtr rbM hneed_nc hnc_max hnc_4096 hphysN hslotsN
                ⟨hspM, hx19M, hx20M, hx22M, hx23M, hx24M, hx25M, hx26M, hx27M, hx28M, hx29M, hcsM⟩
              rw [show regsOwn rbM = regsOwn { rbM with
                  sp := spF, x19 := BitVec.ofNat 64 fd, x20 := newPtr,
                  x22 := BitVec.ofNat 64 newCap, x23 := BitVec.ofNat 64 chunk.length,
                  x24 := sretPtr, x25 := 4096#64, x26 := BitVec.ofNat 64 FILE_CAP,
                  x27 := BitVec.ofNat 64 needed, x28 := BitVec.ofNat 64 acc.length,
                  x29 := rb.sp - 96#64 } from congrArg regsOwn (by
                cases rbM; dsimp only at hspM hx19M hx20M hx22M hx23M hx24M hx25M hx26M hx27M hx28M hx29M
                subst hspM hx19M hx20M hx22M hx23M hx24M hx25M hx26M hx27M hx28M hx29M; rfl)]
              sym_steps 3
              have _hmc : newCap ≠ 0 ∧ acc.length + chunk.length ≤ newCap ∧ newCap < 2 ^ 63 ∧
                  chunkPtr.toNat + chunk.length ≤ 2 ^ 64 := ⟨by omega, hneed_nc, by omega, by omega⟩
              sym_call (memcpy_append_vec_sym_ok m.Block newCap newPtr chunkPtr acc chunk hpl hctx)
              have hcs_mc : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hcsM
              have hlen_app : (acc ++ chunk).length = needed := List.length_append
              refine reaches_inspect_regs fun rbPostMc hrbPostMc => ?_
              refine reaches_bupd_ctx hfold_chunk (by sep_cancel; try exact Entails.rfl) ?_
              rw [show regsOwn rbPostMc = regsOwn { rbPostMc with
                  sp := spF, x19 := BitVec.ofNat 64 fd, x20 := newPtr,
                  x22 := BitVec.ofNat 64 newCap, x24 := sretPtr, x25 := 4096#64,
                  x26 := BitVec.ofNat 64 FILE_CAP, x27 := BitVec.ofNat 64 needed,
                  x29 := rb.sp - 96#64 } from congrArg regsOwn (by rw [hrbPostMc])]
              sym_steps 8
              have hmovk_fc1 : BitVec.zeroExtend 64 (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&&
                    18446744069414649855#64 ||| 2097152#64)) =
                  BitVec.ofNat 64 (FILE_CAP + 1) := by decide
              simp only [hmovk_fc1, bv_sub_of_le64 (a := FILE_CAP + 1) (b := needed) (by omega) (by omega)]
              sym_branch hbr_back
              · have hcont' : content = (acc ++ chunk) ++ rem.drop want := by
                  rw [List.append_assoc, show chunk = rem.take want from rfl,
                    List.take_append_drop, hcontent]
                refine reaches_inspect_regs fun rbNext hrbNext =>
                  Reaches.mono_pre (by rw [hlen_app]; sep_cancel)
                    (ih (acc ++ chunk) (rem.drop want) newCap physNext slotsNext newPtr rbNext
                      (by rw [hlen_app]; dsimp only [needed]; omega) hcont'
                      (by rw [hlen_app]; exact hneed_nc) hnc_max (.inr hnc_4096) hphysN hslotsN
                      (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext])
                      (by rw [hrbNext]; dsimp only; rw [hlen_app]; exact bv_min_next (by omega))
                      (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext])
                      (by rw [hrbNext]; dsimp only; rw [hlen_app]) (by rw [hrbNext])
                      (by rw [hrbNext, hrbPostMc]; exact hcs_mc))
              · exfalso; simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hneed64] at hbr_back
                change ¬ needed ≤ 2097152 at hbr_back; omega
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
              refine read_file_dbl_loop hcode cap needed spF hspF_al hcap_lt hneed_le initCur rbD0
                (by dsimp only [initCur]; split <;> omega) (by dsimp only [initCur]; split <;> omega)
                (by dsimp only [initCur]; by_cases hc0 : cap = 0 <;> simp [hc0])
                (by rw [hrbD0]) (by rw [hrbD0]; exact bv_init_cur (by omega)) (by rw [hrbD0]) ?_
              intro finalCur rbDOut hfc_ge hfc_4096 hfc_hi hfc_dbl hspO hx9O hkeepO
              simp only [DblKeepRegs, hrbD0] at hkeepO
              rcases hkeepO with ⟨h19O, h20O, h21O, h23O, h24O, h25O, h26O, h27O, h28O, h29O, h0O, hsimdO⟩
              have hcsO : SimdUntouchedCs rb rbDOut := by
                unfold SimdUntouchedCs; rw [hsimdO, hrbChk]; exact hcs_r
              let newCap := min finalCur FILE_CAP
              have hnc_need : needed ≤ newCap := Nat.le_min.mpr ⟨hfc_ge, hneed_le⟩
              have hnc_lt : cap < newCap := Nat.lt_of_lt_of_le hcap_lt hnc_need
              have hnc_max : newCap ≤ FILE_CAP := Nat.min_le_right _ _
              have hnc_4096 : 4096 ≤ newCap := Nat.le_min.mpr ⟨hfc_4096, by omega⟩
              have hnc_dbl : 2 * cap ≤ newCap ∨ newCap = FILE_CAP := newCap_dbl_or_max hfc_dbl
              have hnc_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [show regsOwn rbDOut = regsOwn { rbDOut with
                  sp := spF, x0 := BitVec.ofNat 64 chunk.length, x9 := BitVec.ofNat 64 finalCur,
                  x19 := BitVec.ofNat 64 fd, x20 := ptr, x21 := BitVec.ofNat 64 cap,
                  x23 := BitVec.ofNat 64 want, x24 := sretPtr, x25 := 4096#64,
                  x26 := BitVec.ofNat 64 FILE_CAP, x27 := BitVec.ofNat 64 needed,
                  x28 := BitVec.ofNat 64 acc.length, x29 := rb.sp - 96#64 } from congrArg regsOwn (by
                cases rbDOut; dsimp only at hspO h0O hx9O h19O h20O h21O h23O h24O h25O h26O h27O h28O h29O
                subst hspO h0O hx9O h19O h20O h21O h23O h24O h25O h26O h27O h28O h29O; rfl)]
              sym_steps 5
              simp only [show (2097152#64 : BitVec 64) = BitVec.ofNat 64 FILE_CAP from rfl,
                bv_min_cap (by omega : finalCur < 2 ^ 64) (by omega : FILE_CAP < 2 ^ 64),
                show min finalCur FILE_CAP = newCap from rfl,
                bv_sub_of_le64 (a := cap) (b := acc.length) (by omega) hacc_cap,
                bv_sub_of_le64 (a := newCap) (b := acc.length) (by omega) (by omega)]
              sym_branch hbr_grow_hi
              · sym_steps 1; sym_branch hbr_lo_len
                · exfalso; simp only [decide_eq_true_eq, BitVec.lt_def, hnc_toNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64)] at hbr_lo_len; omega
                · sym_steps 5; simp only [sub96_sub32]
                  have hstack_fg : 32 + max m.mallocStackNeed (max 64 m.reallocStackNeed) ≤ stackRem := by
                    dsimp only [stackRem]; omega
                  sym_call (io_finish_grow_vec_atom_ok m (rb.sp - 128#64) ptr acc FILE_CAP cap newCap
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

end LibsignalBinary.Proofs.Cli.IoReadFile

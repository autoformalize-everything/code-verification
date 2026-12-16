/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoBase
public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.IoWrite
import LibsignalBinary.Proofs.Cli.IoReadStdin
import LibsignalBinary.Proofs.Cli.IoReadFile
import LibsignalBinary.Proofs.Runtime.FileIo
import ProofLib.ABI.FrameAuto

/-!
# `libsignal_cli_io` Bounded File & Standard-Input Contracts (`LibsignalBinary.Proofs.Cli.Io`)

Public umbrella module and `read_file` entrypoints (`read_file_missing_*`, `read_file_existing_*`)
for `libsignal_cli_io::{write_file, read_stdin, read_file}` ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Io

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs
  StackBelow regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit tpidrOwn fdOwn fdCredit fsEntries
  stdinStream OPEN_AUX_MASK cStringOfBytes spliceFileWrite Reaches)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (ErrnoOwn errno_locationAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Defs (stdioOpenTok openatCap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.FileIo (musl_open_rdonly_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.IoBase (ioReadFileAtom ioReadStdinAtom ioWriteFileAtom readFileSym
  readStdinSym writeFileSym IoPlacement IoLoadedCtx ErrnoValOwn errnoValOwn_entails_errnoOwn
  errnoLocationPtrSpec errno_location_two_sym_ok musl_open_enoent_val_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (reaches_pure_4th reaches_inspect_regs
  reaches_prepend_zero_vec bv_sub_of_le64 readSlice_zero_leBytes64_pair
  readSlice_zero_leBytes64_pair_append ze32_zero_orr fd_slt_zero_false SimdUntouchedCs
  simdUntouchedCs_refl simdUntouchedCs_trans readSavedFrame remGrowPhys_init
  remGrowSteps_init_slots)

attribute [local simp] readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append ze32_zero_orr

/-! ## 1. Public Capacity, Budget, and Specification Re-Exports -/

abbrev STDIN_CAP : Nat := IoDefs.STDIN_CAP
abbrev FILE_CAP : Nat := IoDefs.FILE_CAP
abbrev IO_STEP_PHYS : Nat := IoDefs.IO_STEP_PHYS
abbrev IO_STEP_SLOTS : Nat := IoDefs.IO_STEP_SLOTS
abbrev IO_CALL_PHYS : Nat := IoDefs.IO_CALL_PHYS
abbrev IO_CALL_SLOTS : Nat := IoDefs.IO_CALL_SLOTS
abbrev remGrowPhys (maxCap cap : Nat) : Nat := IoDefs.remGrowPhys maxCap cap
abbrev remGrowSteps (maxCap cap : Nat) : Nat := IoDefs.remGrowSteps maxCap cap
theorem remGrowPhys_le_call (maxCap cap : Nat) : remGrowPhys maxCap cap ≤ IO_CALL_PHYS := IoDefs.remGrowPhys_le_call maxCap cap
theorem remGrowSteps_le_ten (maxCap cap : Nat) : remGrowSteps maxCap cap ≤ 10 := IoDefs.remGrowSteps_le_ten maxCap cap
theorem remGrowPhys_step {maxCap cap newCap : Nat} (hmax_le : maxCap ≤ FILE_CAP) (hlt : cap < newCap)
    (hnew_le : newCap ≤ maxCap) (hnew_ge : 4096 ≤ newCap) (hdbl : 2 * cap ≤ newCap ∨ newCap = maxCap) :
    remGrowPhys maxCap newCap + VerifiedLibraries.Mallocng.Pure.mallocPhysCost newCap ≤ remGrowPhys maxCap cap :=
  IoDefs.remGrowPhys_step hmax_le hlt hnew_le hnew_ge hdbl
theorem remGrowSteps_step {maxCap cap newCap : Nat} (hmax_le : maxCap ≤ FILE_CAP) (hlt : cap < newCap)
    (hnew_le : newCap ≤ maxCap) (hnew_ge : 4096 ≤ newCap) (hdbl : 2 * cap ≤ newCap ∨ newCap = maxCap) :
    remGrowSteps maxCap newCap + 1 ≤ remGrowSteps maxCap cap :=
  IoDefs.remGrowSteps_step hmax_le hlt hnew_le hnew_ge hdbl
theorem mallocPhysCost_le_io_step {req : Nat} (hle : req ≤ FILE_CAP) :
    VerifiedLibraries.Mallocng.Pure.mallocPhysCost req ≤ IO_STEP_PHYS := IoDefs.mallocPhysCost_le_io_step hle
theorem reallocPhysCost_le_io_step {req : Nat} (hle : req ≤ FILE_CAP) :
    VerifiedLibraries.Mallocng.Pure.reallocPhysCost req ≤ IO_STEP_PHYS := IoDefs.reallocPhysCost_le_io_step hle
theorem mallocSlotsCost_le_io_step (req : Nat) :
    VerifiedLibraries.Mallocng.Pure.mallocSlotsCost req ≤ IO_STEP_SLOTS := IoDefs.mallocSlotsCost_le_io_step req
theorem reallocSlotsCost_le_io_step (req : Nat) :
    VerifiedLibraries.Mallocng.Pure.reallocSlotsCost req ≤ IO_STEP_SLOTS := IoDefs.reallocSlotsCost_le_io_step req
abbrev RustVecU8Buf (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  IoDefs.RustVecU8Buf block cap ptr bs
theorem spliceFileWrite_nil_zero (bs : List (BitVec 8)) : spliceFileWrite [] 0 bs = bs := IoDefs.spliceFileWrite_nil_zero bs

/-! ## 2. `libsignal_cli_io::write_file` Specifications & Theorems -/

abbrev writeFileOkSpec (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes bytes : List (BitVec 8)) : AbiSpec :=
  IoDefs.writeFileOkSpec pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes
#derive_abi_frames writeFileOkSpec
abbrev writeFileTooLongSpec : AbiSpec := IoDefs.writeFileTooLongSpec
#derive_abi_frames writeFileTooLongSpec
abbrev writeFileNulSpec (pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8)) : AbiSpec :=
  IoDefs.writeFileNulSpec pathPtr dqPath pathBytes
#derive_abi_frames writeFileNulSpec
theorem write_file_ok_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac) (entries : FsPath → Option FsEntry) (pathBytes bytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes) :=
  IoWrite.write_file_ok_atom_ok pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes hpl hctx
theorem write_file_ok_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac) (entries : FsPath → Option FsEntry) (pathBytes bytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes) :=
  IoWrite.write_file_ok_sym_ok pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes hpl hctx
theorem write_file_too_long_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) : AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx writeFileTooLongSpec :=
  IoWrite.write_file_too_long_atom_ok hpl hctx
theorem write_file_too_long_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) : AbiCallOk onExit (pl.symAddr writeFileSym) ctx writeFileTooLongSpec :=
  IoWrite.write_file_too_long_sym_ok hpl hctx
theorem write_file_nul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8)) (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx (writeFileNulSpec pathPtr dqPath pathBytes) :=
  IoWrite.write_file_nul_atom_ok pathPtr dqPath pathBytes hpl hctx
theorem write_file_nul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8)) (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx (writeFileNulSpec pathPtr dqPath pathBytes) :=
  IoWrite.write_file_nul_sym_ok pathPtr dqPath pathBytes hpl hctx

/-! ## 3. `libsignal_cli_io::read_stdin` Specifications & Theorems -/

abbrev readStdinSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (origStdin : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec :=
  IoDefs.readStdinSpec m sretPtr origStdin physAvail slotsAvail
#derive_abi_frames readStdinSpec

/-- `libsignal_cli_io::read_stdin` satisfies `readStdinSpec` (`0-sorry`). -/
theorem read_stdin_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (origStdin : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr ioReadStdinAtom.id) ctx
      (readStdinSpec m sretPtr origStdin physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadStdinAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [readStdinSpec, IoDefs.readStdinSpec]
  refine reaches_pure_4th fun ⟨hx8, hsret_nz, hsret_al, hsret_bnd, hphys_in, hslots_in⟩ => ?_
  let stackRem := 96 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  have hstack_eq : 4320 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) =
      4224 + stackRem := by dsimp only [stackRem]; omega
  rw [hstack_eq]
  apply Reaches.assert_pure (φ := 4224 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_bound
  have hrb_eq : rb = { rb with x8 := sretPtr } := by
    cases rb; dsimp only at hx8; subst hx8; rfl
  rw [show regsOwn rb = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_stack_alloc 4224; sym_steps 18; refine reaches_inspect_regs fun rb0 hrb0 => ?_
  have hs4088 : ptsToUninit ((rb.sp - 4224#64) + 40#64) 4088 =
      (ptsToUninit ((rb.sp - 4224#64) + 40#64) 4056 ∗
       ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8) := by
    rw [AtomSep.ptsToUninit_add (m := 4056) (n := 32) (by decide),
        show ((rb.sp - 4224#64) + 40#64) + BitVec.ofNat 64 4056 = rb.sp - 128#64 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (m := 24) (n := 8) (by decide),
        show (rb.sp - 128#64) + BitVec.ofNat 64 24 = rb.sp - 104#64 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, ← AtomSep.sepConj_assoc]
  have ht4096 : ptsToUninit (rb.sp - 4224#64) 4096 =
      (ptsToUninit (rb.sp - 4224#64) 32 ∗ ptsToUninit (rb.sp - 96#64 - 4096#64) 8 ∗
       ptsToUninit ((rb.sp - 4224#64) + 40#64) 4056) := by
    rw [AtomSep.ptsToUninit_add (m := 32) (n := 4064) (by decide),
        show (rb.sp - 4224#64) + BitVec.ofNat 64 32 = rb.sp - 96#64 - 4096#64 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (m := 8) (n := 4056) (by decide),
        show (rb.sp - 96#64 - 4096#64) + BitVec.ofNat 64 8 = (rb.sp - 4224#64) + 40#64 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, ← AtomSep.sepConj_assoc]
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb0 ∗ StackBelow (rb.sp - 4224#64) stackRem ∗
      ptsToUninit (rb.sp - 4224#64) 4096 ∗ ptsToUninit (rb.sp - 128#64) 24 ∗
      ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗
      ptsToUninit sretPtr 24 ∗ stdinStream origStdin ∗ m.Heap physAvail slotsAvail)
    (by
      dsimp only [readSavedFrame]
      simp only [show (rb.sp - 4224#64) + 4144#64 = (rb.sp - 96#64) + 16#64 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
        show (rb.sp - 96#64) + 16#64 + 16#64 = (rb.sp - 96#64) + 32#64 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
        show (rb.sp - 96#64) + 32#64 + 16#64 = (rb.sp - 96#64) + 48#64 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
        show (rb.sp - 96#64) + 48#64 + 16#64 = (rb.sp - 96#64) + 64#64 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
        show (rb.sp - 96#64) + 64#64 + 16#64 = (rb.sp - 96#64) + 80#64 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      rw [hs4088, ht4096]; sep_frame) ?_
  refine reaches_prepend_zero_vec (block := m.Block)
    (target := ctx ∗ regsOwn rb0 ∗ StackBelow (rb.sp - 4224#64) stackRem ∗
      ptsToUninit (rb.sp - 4224#64) 4096 ∗ ptsToUninit (rb.sp - 128#64) 24 ∗
      ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗ ptsToUninit sretPtr 24 ∗
      RustVecU8Buf m.Block 0 1#64 [] ∗ stdinStream origStdin ∗ m.Heap physAvail slotsAvail)
    (by sep_cancel) ?_
  rw [← hstack_eq]
  exact IoReadStdin.read_stdin_loop m sretPtr origStdin physAvail slotsAvail rb hpl hctx hm
    hsp hsp_bound hsret_nz hsret_al hsret_bnd
    (STDIN_CAP + 1) [] origStdin 0 physAvail slotsAvail 1#64 rb0
    (by simp) (by simp) (by simp) (by decide) (.inl rfl)
    (remGrowPhys_init STDIN_CAP hphys_in) (remGrowSteps_init_slots STDIN_CAP hslots_in)
    (by rw [hrb0]; dsimp only; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)
    (by rw [hrb0]) (by rw [hrb0]; dsimp only; decide) (by rw [hrb0])
    (by rw [hrb0]; dsimp only [STDIN_CAP, IoDefs.STDIN_CAP, List.length]; decide)
    (by rw [hrb0]; dsimp only; decide) (by rw [hrb0]; rfl)
    (by rw [hrb0]; dsimp only [STDIN_CAP, IoDefs.STDIN_CAP]; decide)
    (by rw [hrb0]; dsimp only [STDIN_CAP, IoDefs.STDIN_CAP]; decide)
    (by rw [hrb0]) (by rw [hrb0]; exact simdUntouchedCs_refl rb)

theorem read_stdin_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (origStdin : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr readStdinSym) ctx
      (readStdinSpec m sretPtr origStdin physAvail slotsAvail) := by
  rw [hpl.sym_read_stdin]
  exact read_stdin_atom_ok m sretPtr origStdin physAvail slotsAvail hpl hctx hm

/-! ## 4. `libsignal_cli_io::read_file` Specifications & Entrypoints -/

abbrev readFileMissingSpec (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8)) : AbiSpec :=
  IoDefs.readFileMissingSpec sretPtr pathPtr dqFs dqPath entries pathBytes

#derive_abi_frames readFileMissingSpec

abbrev readFileExistingSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes content : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec :=
  IoDefs.readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries pathBytes content
    physAvail slotsAvail

#derive_abi_frames readFileExistingSpec

private theorem read_file_copy_ok_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl)
    (sretPtr pathPtr : BitVec 64) (dqPath : Dfrac) (totalLen stackRem : Nat) (rb : MachineRegs)
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 8320 ≤ rb.sp.toNat) :
    ∀ (rem pre : List (BitVec 8)) (rbL : MachineRegs),
      rem ≠ [] → 0#8 ∉ rem → pre.length + rem.length = totalLen → totalLen < 4096 →
      pathPtr.toNat + totalLen ≤ 2 ^ 64 → rbL.sp = rb.sp - 8320#64 →
      rbL.x0 = pathPtr + BitVec.ofNat 64 pre.length → rbL.x1 = BitVec.ofNat 64 totalLen →
      rbL.x8 = sretPtr → rbL.x9 = (rb.sp - 8320#64) + 4096#64 →
      rbL.x10 = (rb.sp - 8320#64) + BitVec.ofNat 64 pre.length →
      rbL.x12 = BitVec.ofNat 64 rem.length → rbL.x29 = rb.sp - 96#64 →
      SimdUntouchedCs rb rbL →
      (∀ rEnd : MachineRegs,
        rEnd.sp = rb.sp - 8320#64 → rEnd.x1 = BitVec.ofNat 64 totalLen →
        rEnd.x8 = sretPtr → rEnd.x29 = rb.sp - 96#64 → SimdUntouchedCs rb rEnd →
        Reaches onExit (pl.atomAddr ioReadFileAtom.id + 112#64)
          (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 8320#64) stackRem ∗
            ptsTo (rb.sp - 8320#64) .full (pre ++ rem) ∗
            ptsToUninit ((rb.sp - 8320#64) + BitVec.ofNat 64 totalLen) (4096 - totalLen) ∗
            ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
            readSavedFrame rb ∗ ptsTo pathPtr dqPath (pre ++ rem) ∗ rest) post) →
      Reaches onExit (pl.atomAddr ioReadFileAtom.id + 84#64)
        (ctx ∗ regsOwn rbL ∗ StackBelow (rb.sp - 8320#64) stackRem ∗
          ptsTo (rb.sp - 8320#64) .full pre ∗
          ptsToUninit ((rb.sp - 8320#64) + BitVec.ofNat 64 pre.length) (4096 - pre.length) ∗
          ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
          readSavedFrame rb ∗ ptsTo pathPtr dqPath pre ∗
          ptsTo (pathPtr + BitVec.ofNat 64 pre.length) dqPath rem ∗ rest) post := by
  have hsp_sub_al : (rb.sp - 8320#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 8320) % 16 = 0; omega
  intro rem; induction rem with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons b tail ih =>
    intro pre rbL _ hnnul htot hlen hbnd hspL hx0 hx1 hx8 hx9 hx10 hx12 hx29 hcsL hk
    simp only [List.length_cons] at htot hx12
    have hb_ne : b ≠ 0#8 := fun h => hnnul (List.mem_cons.mpr (.inl h.symm))
    have hnnul_tail : 0#8 ∉ tail := fun h => hnnul (List.mem_cons_of_mem b h)
    have hsplit_src := AtomSep.ptsTo_append (addr := pathPtr + BitVec.ofNat 64 pre.length)
      (dq := dqPath) (bs1 := [b]) (bs2 := tail) (by simp; omega)
    simp only [List.length_singleton] at hsplit_src
    rw [show b :: tail = [b] ++ tail from rfl, hsplit_src]
    have hrbL_eq : rbL = { rbL with
        sp := rb.sp - 8320#64, x0 := pathPtr + BitVec.ofNat 64 pre.length,
        x1 := BitVec.ofNat 64 totalLen, x8 := sretPtr, x9 := (rb.sp - 8320#64) + 4096#64,
        x10 := (rb.sp - 8320#64) + BitVec.ofNat 64 pre.length,
        x12 := BitVec.ofNat 64 (tail.length + 1), x29 := rb.sp - 96#64 } := by
      cases rbL; dsimp only at hspL hx0 hx1 hx8 hx9 hx10 hx12 hx29
      subst hspL hx0 hx1 hx8 hx9 hx10 hx12 hx29; rfl
    rw [show regsOwn rbL = regsOwn _ from congrArg regsOwn hrbL_eq]; clear hrbL_eq
    dsimp only [readSavedFrame]; sym_steps 3; sym_branch hbr_nul
    · exfalso
      have hb_trunc : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hb_trunc, beq_iff_eq] at hbr_nul
      have hz := congrArg BitVec.toNat hbr_nul
      have hlt64 : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
      exact hb_ne (BitVec.eq_of_toNat_eq (by simpa [Nat.mod_eq_of_lt hlt64] using hz))
    · rw [show 4096 - pre.length = 1 + (4095 - pre.length) from by omega,
          AtomSep.ptsToUninit_add (by omega)]
      sym_steps 2
      have hb_trunc : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
        apply BitVec.eq_of_toNat_eq; simp
      have hmerge_src := AtomSep.ptsTo_append (addr := pathPtr) (dq := dqPath)
        (bs1 := pre) (bs2 := [b]) (by simp; omega)
      have hmerge_dst := AtomSep.ptsTo_append (addr := rb.sp - 8320#64) (dq := .full)
        (bs1 := pre) (bs2 := [b]) (by simp; omega)
      have hchunk_split : ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 =
          (ptsToUninit ((rb.sp - 8320#64) + 4096#64) 1 ∗
           ptsToUninit (((rb.sp - 8320#64) + 4096#64) + 1#64) 4095) :=
        AtomSep.ptsToUninit_add (m := 1) (n := 4095) (by decide)
      have hadd_src : pathPtr + BitVec.ofNat 64 pre.length + 1#64 =
          pathPtr + BitVec.ofNat 64 (pre.length + 1) := by bv_omega
      have hadd_dst : (rb.sp - 8320#64) + BitVec.ofNat 64 pre.length + 1#64 =
          (rb.sp - 8320#64) + BitVec.ofNat 64 (pre.length + 1) := by bv_omega
      sym_branch hbr_more
      · have hne_tail : tail ≠ [] := by rintro rfl; simp at hbr_more
        have hsub1 : BitVec.ofNat 64 (tail.length + 1) - 1#64 = BitVec.ofNat 64 tail.length := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
              bv_sub_of_le64 (by omega) (by omega), Nat.add_sub_cancel]
        refine reaches_inspect_regs fun rbNext hrbNext => ?_
        refine Reaches.bupd_left
          (Q := ctx ∗ regsOwn rbNext ∗ StackBelow (rb.sp - 8320#64) stackRem ∗
            ptsTo (rb.sp - 8320#64) .full (pre ++ [b]) ∗
            ptsToUninit ((rb.sp - 8320#64) + BitVec.ofNat 64 (pre.length + 1))
              (4096 - (pre.length + 1)) ∗
            ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
            readSavedFrame rb ∗ ptsTo pathPtr dqPath (pre ++ [b]) ∗
            ptsTo (pathPtr + BitVec.ofNat 64 (pre.length + 1)) dqPath tail ∗ rest)
          (by
            simp only [hb_trunc, show 4096 - (pre.length + 1) = 4095 - pre.length from by omega]
            rw [hmerge_src, hmerge_dst, hchunk_split, ← hadd_src, ← hadd_dst]
            dsimp only [readSavedFrame]; sep_frame) ?_
        have hplen : (pre ++ [b]).length = pre.length + 1 := by simp
        rw [← hplen]
        exact ih (pre ++ [b]) rbNext hne_tail hnnul_tail (by rw [hplen]; omega) hlen hbnd
          (by rw [hrbNext]) (by rw [hrbNext]; dsimp only; rw [hplen])
          (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext])
          (by rw [hrbNext]; dsimp only; rw [hplen]) (by rw [hrbNext]; dsimp only; exact hsub1)
          (by rw [hrbNext]) (by rw [hrbNext]; exact hcsL)
          (by intro rEnd h1 h2 h3 h4 h5; simpa using hk rEnd h1 h2 h3 h4 h5)
      · cases tail with
        | cons _ restTail =>
          exfalso; simp only [List.length_cons, bne_eq_false_iff_eq] at htot hbr_more
          have hz := congrArg BitVec.toNat hbr_more
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : restTail.length + 1 + 1 < 2 ^ 64)] at hz
          change restTail.length + 1 + 1 = 1 at hz; omega
        | nil =>
          simp only [List.length_nil, Nat.zero_add] at htot; subst htot
          refine reaches_inspect_regs fun rbEnd hrbEnd => ?_
          refine Reaches.bupd_left
            (Q := ctx ∗ regsOwn rbEnd ∗ StackBelow (rb.sp - 8320#64) stackRem ∗
              ptsTo (rb.sp - 8320#64) .full (pre ++ [b]) ∗
              ptsToUninit ((rb.sp - 8320#64) + BitVec.ofNat 64 (pre.length + 1))
                (4096 - (pre.length + 1)) ∗
              ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
              readSavedFrame rb ∗ ptsTo pathPtr dqPath (pre ++ [b]) ∗ rest)
            (by
              simp only [hb_trunc, AtomSep.ptsTo_nil,
                show 4096 - (pre.length + 1) = 4095 - pre.length from by omega]
              rw [hmerge_src, hmerge_dst, hchunk_split, ← hadd_dst]
              dsimp only [readSavedFrame]; sep_frame) ?_
          exact hk rbEnd (by rw [hrbEnd]) (by rw [hrbEnd]) (by rw [hrbEnd]) (by rw [hrbEnd])
            (by rw [hrbEnd]; exact hcsL)

private theorem read_file_prologue_to_open {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl)
    (sretPtr pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8))
    (stackRem : Nat) (rb : MachineRegs) (hsp_align : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = pathPtr)
    (hx1 : rb.x1 = BitVec.ofNat 64 pathBytes.length)
    (hlen : pathBytes.length < 4096) (hnnul : 0#8 ∉ pathBytes)
    (hpbnd : pathPtr.toNat + pathBytes.length ≤ 2 ^ 64) (hne_path : pathBytes ≠ [])
    (hk : ∀ rOpen : MachineRegs,
      rOpen.sp = rb.sp - 8320#64 → rOpen.x0 = rb.sp - 8320#64 →
      rOpen.x1.truncate 32 = O_CLOEXEC_W32 → rOpen.x24 = sretPtr →
      rOpen.x29 = rb.sp - 96#64 → SimdUntouchedCs rb rOpen → 8320 ≤ rb.sp.toNat →
      Reaches onExit (pl.atomAddr ioReadFileAtom.id + 132#64)
        (ctx ∗ regsOwn rOpen ∗ StackBelow (rb.sp - 8320#64) stackRem ∗
          ptsTo (rb.sp - 8320#64) .full (pathBytes ++ [0#8]) ∗
          ptsToUninit ((rb.sp - 8320#64) + BitVec.ofNat 64 pathBytes.length + 1#64)
            (4095 - pathBytes.length) ∗
          ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
          readSavedFrame rb ∗ ptsTo pathPtr dqPath pathBytes ∗ rest) post) :
    Reaches onExit (pl.atomAddr ioReadFileAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (8320 + stackRem) ∗
        ptsTo pathPtr dqPath pathBytes ∗ rest) post := by
  have hpos_path : 1 ≤ pathBytes.length := by
    cases pathBytes with | nil => exact absurd rfl hne_path | cons _ _ => simp
  apply Reaches.assert_pure (φ := 8320 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_bound
  have hrb_eq : rb = { rb with
      x0 := pathPtr, x1 := BitVec.ofNat 64 pathBytes.length, x8 := sretPtr } := by
    cases rb; dsimp only at hx0 hx1 hx8; subst hx0 hx1 hx8; rfl
  rw [show regsOwn rb = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_stack_alloc 8320; sym_steps 12; sym_branch hbr_le
  · sym_branch hbr_cbz
    · exfalso; simp only [beq_iff_eq] at hbr_cbz
      have hz := congrArg BitVec.toNat hbr_cbz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pathBytes.length < 2 ^ 64)] at hz
      change pathBytes.length = 0 at hz; omega
    · sym_steps 4; refine reaches_inspect_regs fun rb0 hrb0 => ?_
      have hsA : ptsToUninit ((rb.sp - 8320#64) + 40#64) 4088 =
          (ptsToUninit ((rb.sp - 8320#64) + 40#64) 4056 ∗
           ptsToUninit ((rb.sp - 8320#64) + 4096#64) 32) := by
        simpa [show ((rb.sp - 8320#64) + 40#64) + BitVec.ofNat 64 4056 =
            (rb.sp - 8320#64) + 4096#64 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] using
          AtomSep.ptsToUninit_add (addr := (rb.sp - 8320#64) + 40#64) (m := 4056) (n := 32) (by decide)
      have hsB : ptsToUninit ((rb.sp - 8320#64) + 4136#64) 4088 =
          (ptsToUninit ((rb.sp - 8320#64) + 4136#64) 4056 ∗ ptsToUninit (rb.sp - 128#64) 32) := by
        simpa [show ((rb.sp - 8320#64) + 4136#64) + BitVec.ofNat 64 4056 = rb.sp - 128#64 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] using
          AtomSep.ptsToUninit_add (addr := (rb.sp - 8320#64) + 4136#64) (m := 4056) (n := 32) (by decide)
      have htA : ptsToUninit (rb.sp - 8320#64) 4096 =
          (ptsToUninit (rb.sp - 8320#64) 32 ∗ ptsToUninit (rb.sp - 96#64 - 4096#64 - 4096#64) 8 ∗
           ptsToUninit ((rb.sp - 8320#64) + 40#64) 4056) := by
        rw [AtomSep.ptsToUninit_add (m := 32) (n := 4064) (by decide),
            show (rb.sp - 8320#64) + BitVec.ofNat 64 32 = rb.sp - 96#64 - 4096#64 - 4096#64 from by
              simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
            AtomSep.ptsToUninit_add (m := 8) (n := 4056) (by decide),
            show (rb.sp - 96#64 - 4096#64 - 4096#64) + BitVec.ofNat 64 8 =
              (rb.sp - 8320#64) + 40#64 from by
              simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, ← AtomSep.sepConj_assoc]
      have htB : ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 =
          (ptsToUninit ((rb.sp - 8320#64) + 4096#64) 32 ∗ ptsToUninit (rb.sp - 96#64 - 4096#64) 8 ∗
           ptsToUninit ((rb.sp - 8320#64) + 4136#64) 4056) := by
        rw [AtomSep.ptsToUninit_add (m := 32) (n := 4064) (by decide),
            show ((rb.sp - 8320#64) + 4096#64) + BitVec.ofNat 64 32 = rb.sp - 96#64 - 4096#64 from by
              simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
            AtomSep.ptsToUninit_add (m := 8) (n := 4056) (by decide),
            show (rb.sp - 96#64 - 4096#64) + BitVec.ofNat 64 8 = (rb.sp - 8320#64) + 4136#64 from by
              simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, ← AtomSep.sepConj_assoc]
      refine Reaches.bupd_left
        (Q := ctx ∗ regsOwn rb0 ∗ StackBelow (rb.sp - 8320#64) stackRem ∗
          ptsTo (rb.sp - 8320#64) .full [] ∗
          ptsToUninit ((rb.sp - 8320#64) + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
            (4096 - ([] : List (BitVec 8)).length) ∗
          ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
          readSavedFrame rb ∗ ptsTo pathPtr dqPath [] ∗
          ptsTo (pathPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) dqPath pathBytes ∗ rest)
        (by
          dsimp only [readSavedFrame]
          simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil,
            show (rb.sp - 8320#64) + 8240#64 = (rb.sp - 96#64) + 16#64 from by
              simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
            show (rb.sp - 96#64) + 16#64 + 16#64 = (rb.sp - 96#64) + 32#64 from by
              simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
            show (rb.sp - 96#64) + 32#64 + 16#64 = (rb.sp - 96#64) + 48#64 from by
              simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
            show (rb.sp - 96#64) + 48#64 + 16#64 = (rb.sp - 96#64) + 64#64 from by
              simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
            show (rb.sp - 96#64) + 64#64 + 16#64 = (rb.sp - 96#64) + 80#64 from by
              simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
          rw [hsA, hsB, htA, htB]; sep_frame) ?_
      refine read_file_copy_ok_loop hcode sretPtr pathPtr dqPath pathBytes.length stackRem
        rb hsp_align hsp_bound pathBytes [] rb0 hne_path hnnul (by simp) hlen hpbnd
        (by rw [hrb0]; dsimp only; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)
        (by rw [hrb0]; simp) (by rw [hrb0]) (by rw [hrb0])
        (by rw [hrb0]; dsimp only; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)
        (by rw [hrb0]; dsimp only; simp only [List.length_nil,
          BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)
        (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_
      intro rEnd hr_sp hr_x1 hr_x8 hr_x29 hr_cs
      simp only [List.nil_append]
      have hsp_sub_al : (rb.sp - 8320#64).toNat % 16 = 0 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
        change (rb.sp.toNat - 8320) % 16 = 0; omega
      rw [show 4096 - pathBytes.length = 1 + (4095 - pathBytes.length) from by omega,
          AtomSep.ptsToUninit_add (by omega)]
      have hrEnd_eq : rEnd = { rEnd with
          sp := rb.sp - 8320#64, x1 := BitVec.ofNat 64 pathBytes.length,
          x8 := sretPtr, x29 := rb.sp - 96#64 } := by
        cases rEnd; dsimp only at hr_sp hr_x1 hr_x8 hr_x29
        subst hr_sp hr_x1 hr_x8 hr_x29; rfl
      rw [show regsOwn rEnd = regsOwn _ from congrArg regsOwn hrEnd_eq]; clear hrEnd_eq
      dsimp only [readSavedFrame]; sym_steps 5
      have hcpath_nul := AtomSep.ptsTo_append (addr := rb.sp - 8320#64) (dq := .full)
        (bs1 := pathBytes) (bs2 := [0#8]) (by simp; omega)
      refine reaches_inspect_regs fun rbOpen hrbOpen => ?_
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbOpen ∗ StackBelow (rb.sp - 8320#64) stackRem ∗
          ptsTo (rb.sp - 8320#64) .full (pathBytes ++ [0#8]) ∗
          ptsToUninit ((rb.sp - 8320#64) + BitVec.ofNat 64 pathBytes.length + 1#64)
            (4095 - pathBytes.length) ∗
          ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
          readSavedFrame rb ∗ ptsTo pathPtr dqPath pathBytes ∗ rest)
        (by rw [hcpath_nul]; dsimp only [readSavedFrame]; sep_cancel) ?_
      exact hk rbOpen (by rw [hrbOpen]) (by rw [hrbOpen]) (by rw [hrbOpen]; dsimp only; decide)
        (by rw [hrbOpen]) (by rw [hrbOpen]) (by rw [hrbOpen]; exact hr_cs) hsp_bound
  · exfalso
    simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pathBytes.length < 2 ^ 64)] at hbr_le
    change ¬ pathBytes.length ≤ 4095 at hbr_le; omega

/-- Missing-file `libsignal_cli_io::read_file` contract (`0-sorry`). -/
theorem read_file_missing_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioReadFileAtom.id) ctx
      (readFileMissingSpec sretPtr pathPtr dqFs dqPath entries pathBytes) := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have herr_code : ctx ⊢ CodeAtomLoaded errno_locationAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven_open := hpl.ven_read_file_open
  have hven_err1 := hpl.ven_read_file_errno1
  have hven_err2 := hpl.ven_read_file_errno2
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [readFileMissingSpec, IoDefs.readFileMissingSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hsret_nz, hsret_al, hsret_bnd,
    hlen, hnnul, hpbnd, hvalid, hnone, hanc⟩ => ?_
  have hne_path : pathBytes ≠ [] := by rintro rfl; exact Bool.noConfusion hvalid.1
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (8320 + 112) ∗ ptsTo pathPtr dqPath pathBytes ∗
      (ptsToUninit sretPtr 24 ∗ openatCap ∗ fsEntries dqFs entries ∗ ErrnoOwn))
    (by sep_cancel) ?_
  refine read_file_prologue_to_open hcode sretPtr pathPtr dqPath pathBytes 112 rb hsp
    hx8 hx0 hx1 hlen hnnul hpbnd hne_path ?_
  intro rOpen hr_sp hr_x0 hr_x1 hr_x24 _ hr_cs hsp_bound
  have hsp_sub_al : (rb.sp - 8320#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 8320) % 16 = 0; omega
  have hrOpen_eq : rOpen = { rOpen with
      sp := rb.sp - 8320#64, x0 := rb.sp - 8320#64, x24 := sretPtr } := by
    cases rOpen; dsimp only at hr_sp hr_x0 hr_x24; subst hr_sp hr_x0 hr_x24; rfl
  rw [show regsOwn rOpen = regsOwn _ from congrArg regsOwn hrOpen_eq]; clear hrOpen_eq
  have hopen := musl_open_enoent_val_ok (onExit := onExit)
    (rb.sp - 8320#64) dqFs .full entries pathBytes hpl.runtime hrt
  have _hp_path : pathBytes.length < PATH_MAX := by dsimp [PATH_MAX]; exact hlen
  have _hp_x1 : rOpen.x1.truncate 32 = O_CLOEXEC_W32 := hr_x1
  sym_call hopen; unfold ErrnoValOwn; sym_open_inv as ⟨tp⟩
  have hcs1 : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hr_cs
  have hcpath_uninit : ptsToUninit (rb.sp - 8320#64) 4096 =
      (ptsToUninit (rb.sp - 8320#64) (pathBytes ++ [0#8]).length ∗
       ptsToUninit ((rb.sp - 8320#64) + BitVec.ofNat 64 pathBytes.length + 1#64)
         (4095 - pathBytes.length)) := by
    rw [show (pathBytes ++ [0#8]).length = pathBytes.length + 1 from by simp,
        show (4096 : Nat) = (pathBytes.length + 1) + (4095 - pathBytes.length) from by omega,
        AtomSep.ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  refine reaches_inspect_regs fun rbAfterOpen hrbAfterOpen => ?_
  have hsp_r1 : rbAfterOpen.sp = rb.sp - 8320#64 := by rw [hrbAfterOpen]
  have hx0_r1 : rbAfterOpen.x0 = -1#64 := by rw [hrbAfterOpen]; dsimp only; exact hinv
  have hx24_r1 : rbAfterOpen.x24 = sretPtr := by rw [hrbAfterOpen]
  have hcs_r1 : SimdUntouchedCs rb rbAfterOpen := by rw [hrbAfterOpen]; exact hcs1
  clear hrbAfterOpen
  refine Reaches.bupd_left
    (Q := (ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rbAfterOpen ∗
      StackBelow (rb.sp - 8320#64) 112 ∗ ptsToUninit (rb.sp - 8320#64) 4096 ∗
      ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
      readSavedFrame rb ∗ ptsToUninit sretPtr 24 ∗ openatCap ∗ fsEntries dqFs entries ∗
      ptsTo pathPtr dqPath pathBytes ∗ ptsToU32 (tp - 0xa4#64) .full 2#32)
    (by rw [AtomSep.sepConj_assoc (P := ctx), hcpath_uninit]; dsimp only [readSavedFrame]; sep_frame) ?_
  have hcode' : (ctx ∗ tpidrOwn .discarded tp) ⊢ CodeAtomLoaded ioReadFileAtom pl :=
    Entails.trans (AtomSep.sepConj_elim_left _ _) hcode
  have herr_call : AbiCallOk onExit (pl.symAddr "__errno_location")
      (ctx ∗ tpidrOwn .discarded tp) (errnoLocationPtrSpec tp) :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_mono herr_code Entails.rfl)
      (errno_location_two_sym_ok tp hpl.sym_errno_loc2)
  rw [← hsp_r1]
  have hsp_r1_al : rbAfterOpen.sp.toNat % 16 = 0 := by rw [hsp_r1]; exact hsp_sub_al
  sym_branch hbr_tbz
  · exfalso; rw [hx0_r1] at hbr_tbz; exact Bool.noConfusion hbr_tbz
  · sym_call herr_call
    have hcs2 : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hcs_r1
    apply Reaches.assert_pure (φ := rb_ret.x0 = tp - 0xa4#64) (by sep_frame)
    intro hx0_p1
    rw [← AtomSep.sepConj_assoc (P := ctx)]
    refine reaches_inspect_regs fun rbPreLdr1 hrbPreLdr1 => ?_
    have hsp_p1 : rbPreLdr1.sp = rb.sp - 8320#64 := by rw [hrbPreLdr1]; exact hsp_r1
    have hx0_p1' : rbPreLdr1.x0 = tp - 0xa4#64 := by rw [hrbPreLdr1]; exact hx0_p1
    have hx24_p1 : rbPreLdr1.x24 = sretPtr := by rw [hrbPreLdr1]; exact hx24_r1
    have hcs_p1 : SimdUntouchedCs rb rbPreLdr1 := by rw [hrbPreLdr1]; exact hcs2
    clear hrbPreLdr1
    have hrb1_eq : rbPreLdr1 = { rbPreLdr1 with sp := rb.sp - 8320#64, x0 := tp - 0xa4#64 } := by
      cases rbPreLdr1; dsimp only at hsp_p1 hx0_p1'; subst hsp_p1 hx0_p1'; rfl
    rw [show regsOwn rbPreLdr1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    dsimp only [ptsToU32]; sym_steps 2; sym_branch _hbr_eq4; rw [hsp_r1]
    sym_call herr_call
    have hcs3 : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hcs_p1
    apply Reaches.assert_pure (φ := rb_ret.x0 = tp - 0xa4#64) (by sep_frame)
    intro hx0_p2
    rw [← AtomSep.sepConj_assoc (P := ctx)]
    refine reaches_inspect_regs fun rbPreLdr2 hrbPreLdr2 => ?_
    have hsp_p2 : rbPreLdr2.sp = rb.sp - 8320#64 := by rw [hrbPreLdr2]
    have hx0_p2' : rbPreLdr2.x0 = tp - 0xa4#64 := by rw [hrbPreLdr2]; exact hx0_p2
    have hx24_p2 : rbPreLdr2.x24 = sretPtr := by rw [hrbPreLdr2]; dsimp only; exact hx24_p1
    have hcs_p2 : SimdUntouchedCs rb rbPreLdr2 := by rw [hrbPreLdr2]; exact hcs3
    clear hrbPreLdr2
    have hrb2_eq : rbPreLdr2 = { rbPreLdr2 with
        sp := rb.sp - 8320#64, x0 := tp - 0xa4#64, x24 := sretPtr } := by
      cases rbPreLdr2; dsimp only at hsp_p2 hx0_p2' hx24_p2
      subst hsp_p2 hx0_p2' hx24_p2; rfl
    rw [show regsOwn rbPreLdr2 = regsOwn _ from congrArg regsOwn hrb2_eq]; clear hrb2_eq
    sym_steps 2; sym_branch _hbr_ne2
    have hsret_split : ptsToUninit sretPtr 24 =
        (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
      AtomSep.ptsToUninit_add (m := 16) (n := 8) (by decide)
    have herr_fold :
        (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 2#32)) ⊢ ErrnoOwn :=
      Entails.trans (AtomSep.sepExists_intro
        (fun t => tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full 2#32) tp)
        (errnoValOwn_entails_errnoOwn 2#32)
    refine reaches_inspect_regs fun rbPreSret hrbPreSret => ?_
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rbPreSret ∗ StackBelow (rb.sp - 8320#64) 112 ∗
        ptsToUninit (rb.sp - 8320#64) 4096 ∗ ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗
        ptsToUninit (rb.sp - 128#64) 32 ∗ readSavedFrame rb ∗ ptsToUninit sretPtr 16 ∗
        ptsToUninit (sretPtr + 16#64) 8 ∗ openatCap ∗ fsEntries dqFs entries ∗
        ptsTo pathPtr dqPath pathBytes ∗ ErrnoOwn)
      (by
        rw [hsret_split]
        refine Entails.trans (Q := (tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 2#32)) ∗
          (ctx ∗ regsOwn rbPreSret ∗ StackBelow (rb.sp - 8320#64) 112 ∗
            ptsToUninit (rb.sp - 8320#64) 4096 ∗ ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗
            ptsToUninit (rb.sp - 128#64) 32 ∗ readSavedFrame rb ∗ ptsToUninit sretPtr 16 ∗
            ptsToUninit (sretPtr + 16#64) 8 ∗ openatCap ∗ fsEntries dqFs entries ∗
            ptsTo pathPtr dqPath pathBytes)) (by dsimp only [readSavedFrame]; sep_cancel) ?_
        rw [AtomSep.sepConj_comm]
        exact Entails.trans (AtomSep.sepConj_mono Entails.rfl herr_fold) (by sep_perm)) ?_
    have hrb_sret : rbPreSret = { rbPreSret with sp := rb.sp - 8320#64, x24 := sretPtr } := by
      rw [hrbPreSret]
    rw [show regsOwn rbPreSret = regsOwn _ from congrArg regsOwn hrb_sret]
    dsimp only [readSavedFrame]; sym_steps 12; sym_stack_free
    have hsret16 :
        ptsTo sretPtr .full (leBytes64 0#64 ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) =
          (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64) := by
      simpa [ptsToU64] using AtomSep.ptsTo_append (addr := sretPtr) (dq := .full)
        (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
    rw [hsret16]
    have ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩ : SimdUntouchedCs rb rbPreSret := by
      rw [hrbPreSret]; exact hcs_p2
    sym_ret

theorem read_file_missing_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileMissingSpec sretPtr pathPtr dqFs dqPath entries pathBytes) := by
  rw [hpl.sym_read_file]
  exact read_file_missing_atom_ok sretPtr pathPtr dqFs dqPath entries pathBytes hpl hctx

/-- Existing-file `libsignal_cli_io::read_file` contract (`0-sorry`). -/
theorem read_file_existing_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes content : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr ioReadFileAtom.id) ctx
      (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries pathBytes content
        physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hven_open := hpl.ven_read_file_open
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [readFileExistingSpec, IoDefs.readFileExistingSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hsret_nz, hsret_al, hsret_bnd, hlen, hnnul,
    hpbnd, hvalid, hentries, hanc, hphys_in, hslots_in⟩ => ?_
  have hne_path : pathBytes ≠ [] := by rintro rfl; exact Bool.noConfusion hvalid.1
  let stackRem := 112 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  have hstack_eq : 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) =
      8320 + stackRem := by dsimp only [stackRem]; omega
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (8320 + stackRem) ∗ ptsTo pathPtr dqPath pathBytes ∗
      (ptsToUninit sretPtr 24 ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail))
    (by rw [← hstack_eq]; sep_cancel) ?_
  refine read_file_prologue_to_open hcode sretPtr pathPtr dqPath pathBytes stackRem rb hsp
    hx8 hx0 hx1 hlen hnnul hpbnd hne_path ?_
  intro rOpen hr_sp hr_x0 hr_x1 hr_x24 hr_x29 hr_cs hsp_bound
  have hsp_sub_al : (rb.sp - 8320#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 8320) % 16 = 0; omega
  have hrOpen_eq : rOpen = { rOpen with
      sp := rb.sp - 8320#64, x0 := rb.sp - 8320#64, x24 := sretPtr, x29 := rb.sp - 96#64 } := by
    cases rOpen; dsimp only at hr_sp hr_x0 hr_x24 hr_x29
    subst hr_sp hr_x0 hr_x24 hr_x29; rfl
  rw [show regsOwn rOpen = regsOwn _ from congrArg regsOwn hrOpen_eq]; clear hrOpen_eq
  have hstack_open : 112 ≤ stackRem := by dsimp only [stackRem]; omega
  have _hp_path : pathBytes.length < PATH_MAX := by dsimp [PATH_MAX]; exact hlen
  have _hp_flags : rOpen.x1.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32 := by rw [hr_x1]; decide
  sym_call (musl_open_rdonly_in_runtime_ctx (onExit := onExit)
    (rb.sp - 8320#64) dqFs .full entries pathBytes content hpl.runtime hrt)
  sym_open_inv as ⟨fd⟩
  have hfd_ge : 3 ≤ fd := by assumption
  have hfd_lt : fd < FsState.maxOpenFds := by assumption
  have hx0_fd : rb_ret.x0 = BitVec.ofNat 64 fd := by assumption
  have ⟨_, hfd_ze, hfd_bit31⟩ := fd_slt_zero_false hfd_lt
  have hcs1 : SimdUntouchedCs rb rb_ret :=
    simdUntouchedCs_trans hcs (by unfold SimdUntouchedCs; exact hr_cs)
  sym_branch hbr_tbz
  · rw [hx0_fd]; sym_steps 7; simp only [ze32_zero_orr, hfd_ze]
    have hcpath_uninit : ptsToUninit (rb.sp - 8320#64) 4096 =
        (ptsToUninit (rb.sp - 8320#64) (pathBytes ++ [0#8]).length ∗
         ptsToUninit ((rb.sp - 8320#64) + BitVec.ofNat 64 pathBytes.length + 1#64)
           (4095 - pathBytes.length)) := by
      rw [show (pathBytes ++ [0#8]).length = pathBytes.length + 1 from by simp,
          show (4096 : Nat) = (pathBytes.length + 1) + (4095 - pathBytes.length) from by omega,
          AtomSep.ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    have hout32_split : ptsToUninit (rb.sp - 128#64) 32 =
        (ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8) := by
      simpa [show (rb.sp - 128#64) + BitVec.ofNat 64 24 = rb.sp - 104#64 from by
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] using
        AtomSep.ptsToUninit_add (addr := rb.sp - 128#64) (m := 24) (n := 8) (by decide)
    let cloexec := (rOpen.x1.truncate 32 &&& O_CLOEXEC_W32) != 0#32
    rw [show ((rOpen.x1.truncate 32 &&& O_CLOEXEC_W32) != 0#32) = cloexec from rfl]
    refine reaches_inspect_regs fun rb0 hrb0 => ?_
    refine Reaches.bupd_left
      (Q := ctx ∗ regsOwn rb0 ∗ StackBelow (rb.sp - 8320#64) stackRem ∗
        ptsToUninit (rb.sp - 8320#64) 4096 ∗ ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗
        ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗
        ptsToUninit sretPtr 24 ∗
        fdOwn (BitVec.ofNat 64 fd) .full
          { path := cStringOfBytes pathBytes, accMode := .rdonly, append := false,
            cloexec := cloexec, offset := 0 } ∗
        stdioOpenTok ∗
        fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physAvail slotsAvail)
      (by rw [hcpath_uninit, hout32_split]; dsimp only [readSavedFrame]; sep_frame) ?_
    refine reaches_prepend_zero_vec (block := m.Block)
      (target := ctx ∗ regsOwn rb0 ∗ StackBelow (rb.sp - 8320#64) stackRem ∗
        ptsToUninit (rb.sp - 8320#64) 4096 ∗ ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗
        ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗
        ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block 0 1#64 [] ∗
        fdOwn (BitVec.ofNat 64 fd) .full
          { path := cStringOfBytes pathBytes, accMode := .rdonly, append := false,
            cloexec := cloexec, offset := ([] : List (BitVec 8)).length } ∗
        stdioOpenTok ∗
        fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physAvail slotsAvail)
      (by sep_cancel) ?_
    exact IoReadFile.read_file_existing_loop m sretPtr pathPtr dqFs dqPath entries pathBytes content
      fd physAvail slotsAvail cloexec rb hpl hctx hm hsp hsp_bound hsret_nz hsret_al hsret_bnd
      hvalid.2.2.2.2 hentries hfd_ge hfd_lt
      (FILE_CAP + 1) [] content 0 physAvail slotsAvail 1#64 rb0
      (by simp) (by simp) (by simp) (by decide) (.inl rfl)
      (remGrowPhys_init FILE_CAP hphys_in) (remGrowSteps_init_slots FILE_CAP hslots_in)
      (by rw [hrb0]) (by rw [hrb0])
      (by rw [hrb0]; dsimp only; decide) (by rw [hrb0])
      (by rw [hrb0]; dsimp only [FILE_CAP, IoDefs.FILE_CAP, List.length]; decide)
      (by rw [hrb0]) (by rw [hrb0]; dsimp only; decide)
      (by rw [hrb0]; dsimp only [FILE_CAP, IoDefs.FILE_CAP]; decide)
      (by rw [hrb0]; rfl) (by rw [hrb0]) (by unfold SimdUntouchedCs; rw [hrb0]; exact hcs1)
  · exfalso; rw [hx0_fd, hfd_bit31] at hbr_tbz; exact Bool.noConfusion hbr_tbz

/-- Symbol-addressed existing-file `libsignal_cli_io::read_file` contract (`0-sorry`). -/
theorem read_file_existing_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes content : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries pathBytes content
        physAvail slotsAvail) := by
  rw [hpl.sym_read_file]
  exact read_file_existing_atom_ok m sretPtr pathPtr dqFs dqPath entries pathBytes content
    physAvail slotsAvail hpl hctx hm

end LibsignalBinary.Proofs.Cli.Io

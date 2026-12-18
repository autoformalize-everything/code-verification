/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.Base
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.IoBase1

/-!
# CLI Process I/O Base Primitives & `write_stdout` (`LibsignalBinary.Proofs.Cli.IoBase`)

Establishes the shared placement/context bundle and low-level contracts for `libsignal_cli_io`
([LibsignalBinary](../../../README.md)):
1. `IoPlacement` & `IoLoadedCtx` over `GeneratedLean.CliAtoms` + `RuntimeLoadedCtx`,
2. Concrete-value `ErrnoValOwn` (`__errno_location` + `muslOpenEnoentValSpec` yielding `ENOENT = 2`),
3. Musl `read` and `write` contracts on open local file descriptors `3 ≤ fd < maxOpenFds`
   (`muslReadFileSpec` & `muslWriteFileSpec`),
4. Crate-local `RawVecInner<u8>::finish_grow` (`ioFinishGrowAtom` fresh + realloc),
5. `libsignal_cli_io::write_stdout` (`ioWriteStdoutAtom`, arbitrary-length chunked `SYS_write` loop).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.IoBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  CodeAtomLoaded StackBelow Reaches
  regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit tpidrOwn emp false_elim
  fdOwn fdCredit fsEntries stdoutStream svc0InstrWord codeAt
  OPEN_AUX_MASK ValidRelFilePath cStringOfBytes updateFsEntries spliceFileWrite
  ptsTo_append ptsToUninit_add stackBelow_free_uninit
  sepConj_elim_left sepConj_elim_right sepConj_mono_right sepExists_intro sepExists_mono
  codeAtomLoaded_word_noReloc atomAddr_add_off_add4 zeroExtend_truncate32_of_lt sbfm64_sxtw
)
open AtomSep.ObjLink (LinkPlacement CodeAtom relocSiteAt)
open VerifiedLibraries.MuslRust (
  readAtom writeAtom syscall_cpAtom syscall_cp_cAtom syscall_retAtom errno_locationAtom
  ErrnoOwn syscallErrThreshold syscallRetOkSpec syscall_ret_sym_fast_ok
  muslStdoutWriteSpec write_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open LibsignalBinary.Generated.Runtime (openAtom)
open LibsignalBinary.Proofs.Runtime.Defs (
  finishGrowU8FreshSpec finishGrowU8ReallocSpec openatCap
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoBase1 (
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append reaches_pure_4th
  musl_open_enoent_val_ok_aux musl_read_file_sym_ok_aux musl_write_file_sym_ok_aux
  io_finish_grow_u8_fresh_atom_ok_aux io_finish_grow_u8_realloc_atom_ok_aux
)
open LibsignalBinary.Generated.Cli (
  rNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdinAtom
  rNvCs4gLz47EVBAN_16libsignal_cli_io10write_fileAtom
  rNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdoutAtom
  rNvCs4gLz47EVBAN_16libsignal_cli_io9read_fileAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4gLz47EVBAN_16libsignal_cli_ioAtom
)

/-! ## 1. Symbol Constants, Placement Invariants, and Code Context -/

/-- Mangled symbol name for `libsignal_cli_io::read_stdin`. -/
@[expose] def readStdinSym : String :=
  "_RNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdin"

/-- Mangled symbol name for `libsignal_cli_io::write_file`. -/
@[expose] def writeFileSym : String :=
  "_RNvCs4gLz47EVBAN_16libsignal_cli_io10write_file"

/-- Mangled symbol name for `libsignal_cli_io::write_stdout`. -/
@[expose] def writeStdoutSym : String :=
  "_RNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdout"

/-- Mangled symbol name for `libsignal_cli_io::read_file`. -/
@[expose] def readFileSym : String :=
  "_RNvCs4gLz47EVBAN_16libsignal_cli_io9read_file"

abbrev ioReadStdinAtom := rNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdinAtom
abbrev ioWriteFileAtom := rNvCs4gLz47EVBAN_16libsignal_cli_io10write_fileAtom
abbrev ioWriteStdoutAtom := rNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdoutAtom
abbrev ioReadFileAtom := rNvCs4gLz47EVBAN_16libsignal_cli_io9read_fileAtom
#derive_code_word_tree ioReadFileAtom
abbrev ioFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4gLz47EVBAN_16libsignal_cli_ioAtom

/-- Static placement invariants for `libsignal_cli_io` and its musl/allocator dependencies. -/
structure IoPlacement (pl : LinkPlacement) : Prop where
  runtime : RuntimePlacement pl := by exact {}
  sym_read_stdin : pl.symAddr readStdinSym = pl.atomAddr ioReadStdinAtom.id := by decide
  sym_write_file : pl.symAddr writeFileSym = pl.atomAddr ioWriteFileAtom.id := by decide
  sym_write_stdout : pl.symAddr writeStdoutSym = pl.atomAddr ioWriteStdoutAtom.id := by decide
  sym_read_file : pl.symAddr readFileSym = pl.atomAddr ioReadFileAtom.id := by decide
  sym_read : pl.symAddr "read" = pl.atomAddr readAtom.id := by decide
  sym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by decide
  sym_errno_loc2 : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  ndef_rust_dealloc : pl.undefWeak rustDeallocSym = false := by decide
  ven_read_cp : pl.veneerAt readAtom.id 0x28 = none := by decide
  ven_read_ret : pl.veneerAt readAtom.id 0x30 = none := by decide
  ven_write_cp : pl.veneerAt writeAtom.id 0x28 = none := by decide
  ven_write_ret : pl.veneerAt writeAtom.id 0x30 = none := by decide
  ven_fg_realloc : pl.veneerAt ioFinishGrowAtom.id 40 = none := by decide
  ven_fg_shim : pl.veneerAt ioFinishGrowAtom.id 84 = none := by decide
  ven_fg_alloc : pl.veneerAt ioFinishGrowAtom.id 96 = none := by decide
  ven_write_stdout_write : pl.veneerAt ioWriteStdoutAtom.id 72 = none := by decide
  ven_write_stdout_errno : pl.veneerAt ioWriteStdoutAtom.id 84 = none := by decide
  ven_write_file_open : pl.veneerAt ioWriteFileAtom.id 128 = none := by decide
  ven_write_file_errno1 : pl.veneerAt ioWriteFileAtom.id 136 = none := by decide
  ven_write_file_write : pl.veneerAt ioWriteFileAtom.id 208 = none := by decide
  ven_write_file_errno2 : pl.veneerAt ioWriteFileAtom.id 220 = none := by decide
  ven_write_file_close : pl.veneerAt ioWriteFileAtom.id 264 = none := by decide
  ven_read_stdin_read : pl.veneerAt ioReadStdinAtom.id 84 = none := by decide
  ven_read_stdin_errno : pl.veneerAt ioReadStdinAtom.id 96 = none := by decide
  ven_read_stdin_memcpy : pl.veneerAt ioReadStdinAtom.id 216 = none := by decide
  ven_read_stdin_fg : pl.veneerAt ioReadStdinAtom.id 280 = none := by decide
  ven_read_stdin_dealloc : pl.veneerAt ioReadStdinAtom.id 416 = none := by decide
  ven_read_file_open : pl.veneerAt ioReadFileAtom.id 132 = none := by decide
  ven_read_file_errno1 : pl.veneerAt ioReadFileAtom.id 140 = none := by decide
  ven_read_file_errno2 : pl.veneerAt ioReadFileAtom.id 156 = none := by decide
  ven_read_file_read : pl.veneerAt ioReadFileAtom.id 228 = none := by decide
  ven_read_file_errno3 : pl.veneerAt ioReadFileAtom.id 240 = none := by decide
  ven_read_file_memcpy : pl.veneerAt ioReadFileAtom.id 360 = none := by decide
  ven_read_file_fg : pl.veneerAt ioReadFileAtom.id 432 = none := by decide
  ven_read_file_dealloc : pl.veneerAt ioReadFileAtom.id 496 = none := by decide
  ven_read_file_close : pl.veneerAt ioReadFileAtom.id 504 = none := by decide

/-- Persistent code context for `libsignal_cli_io` (`RuntimeLoadedCtx` + `read`/`write` + the 5
`libsignal_cli_io` atoms). -/
@[expose] def IoLoadedCtx (pl : LinkPlacement) : SepProp :=
  RuntimeLoadedCtx pl ∗
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded ioReadStdinAtom pl ∗
  CodeAtomLoaded ioWriteFileAtom pl ∗
  CodeAtomLoaded ioWriteStdoutAtom pl ∗
  CodeAtomLoaded ioReadFileAtom pl ∗
  CodeAtomLoaded ioFinishGrowAtom pl

instance instSepPersistentIoLoadedCtx (pl : LinkPlacement) :
    SepPersistent (IoLoadedCtx pl) := by
  unfold IoLoadedCtx
  infer_instance

/-! ## 2. Arithmetic Helper -/

attribute [local simp] readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

theorem fd_slt_zero_false {fd : BitVec 64} (h : fd.toNat < FsState.maxOpenFds) :
    (fd.truncate 32).slt 0#32 = false := by
  have hlt : fd.toNat < 2 ^ 31 := by dsimp [FsState.maxOpenFds] at h; omega
  have htr : (fd.truncate 32).toNat = fd.toNat := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  unfold BitVec.slt BitVec.toInt
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  rw [htr, h0]
  have hcond : 2 * fd.toNat < 2 ^ 32 := by omega
  simp only [hcond, ↓reduceIte, show (2 * 0 < 2 ^ 32) from by decide,
    decide_eq_false_iff_not]
  omega

/-! ## 3. Concrete-Value `ErrnoValOwn` & `musl_open_enoent_val_ok` -/

/-- Thread-local `errno` slot holding the concrete 32-bit value `val`. -/
@[expose] def ErrnoValOwn (val : BitVec 32) : SepProp :=
  ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val

theorem errnoValOwn_entails_errnoOwn (val : BitVec 32) :
    ErrnoValOwn val ⊢ ErrnoOwn := by
  unfold ErrnoValOwn ErrnoOwn
  refine sepExists_mono fun tp => ?_
  exact sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) val

/-- `AbiSpec` for `__errno_location()` given `tpidrOwn .discarded tp` in context. -/
@[expose] def errnoLocationPtrSpec (tp : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = tp - 0xa4#64⌝

/-- `__errno_location` (`2` underscores) returns `tp - 0xa4#64`. -/
theorem errno_location_two_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "__errno_location")
      (CodeAtomLoaded errno_locationAtom pl ∗ tpidrOwn .discarded tp)
      (errnoLocationPtrSpec tp) := by
  rw [hsym_errno]
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [errnoLocationPtrSpec]
  sym_steps
  sym_ret

/-- Refined `open` contract on a missing path (`O_RDONLY | O_CLOEXEC` without `O_CREAT`) exposing
`ErrnoValOwn 2#32` (`ENOENT = 2`) in the postcondition (`stackNeed := 112`). -/
@[expose] def muslOpenEnoentValSpec (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜rb.x0 = pathPtr ∧
      rb.x1.truncate 32 = O_CLOEXEC_W32 ∧
      0#8 ∉ pathBytes ∧
      pathBytes.length < PATH_MAX ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none⌝ ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗
    ErrnoOwn
  post := fun _ rb' =>
    ⌜rb'.x0 = -1#64⌝ ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗
    ErrnoValOwn 2#32

/-- Musl `open(pathPtr, O_RDONLY | O_CLOEXEC)` on a missing path sets `errno := ENOENT` (`2#32`)
and returns `-1#64` (`0-sorry`). -/
theorem musl_open_enoent_val_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (entries : FsPath → Option FsEntry)
    (pathBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      (muslOpenEnoentValSpec pathPtr dqFs dqPath entries pathBytes) :=
  musl_open_enoent_val_ok_aux pathPtr dqFs dqPath entries pathBytes hpl hctx

/-! ## 4. Musl `read` & `write` Contracts on Local File Descriptors (`3 ≤ fd < maxOpenFds`) -/

/-- `AbiSpec` for musl `read(fd, buf, count)` on an open local file `3 ≤ fd < maxOpenFds`
(`count ≤ MAX_RW_COUNT`, `stackNeed := 32`). -/
@[expose] def muslReadFileSpec (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).slt 0#32 = false ∧
      (rb.x0.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧
      fd.toNat < FsState.maxOpenFds ∧
      desc.kind = .localFile ∧
      desc.accMode.canRead = true ∧
      (normalizePath desc.path).isEmpty = false ∧
      entries (normalizePath desc.path) = some (.file content) ∧
      desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE ∧
      rb.x2.toNat ≤ MAX_RW_COUNT ∧
      (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    fdOwn fd .full desc ∗
    fsEntries dqFs entries ∗
    ptsToUninit rb.x1 rb.x2.toNat
  post := fun rb rb' =>
    let chunk := (content.drop desc.offset).take rb.x2.toNat
    ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
    fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
    fsEntries dqFs entries ∗
    ptsTo rb.x1 .full chunk ∗
    ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)

/-- Musl `read` (`readAtom`) satisfies `muslReadFileSpec` (`0-sorry`). -/
theorem musl_read_file_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "read") ctx
      (muslReadFileSpec fd dqFs desc entries content) :=
  musl_read_file_sym_ok_aux fd dqFs desc entries content
    hpl.runtime (Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel))
    hpl.sym_read hpl.ven_read_cp hpl.ven_read_ret

/-- `AbiSpec` for musl `write(fd, buf, count)` on an open local file `3 ≤ fd < maxOpenFds`
(`count = writeBytes.length ≤ MAX_RW_COUNT`, `stackNeed := 32`). -/
@[expose] def muslWriteFileSpec (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content writeBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).slt 0#32 = false ∧
      (rb.x0.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧
      fd.toNat < FsState.maxOpenFds ∧
      desc.kind = .localFile ∧
      desc.accMode.canWrite = true ∧
      desc.append = false ∧
      (normalizePath desc.path).isEmpty = false ∧
      entries (normalizePath desc.path) = some (.file content) ∧
      writeBytes.length = rb.x2.toNat ∧
      desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE ∧
      writeBytes.length ≤ MAX_RW_COUNT ∧
      (writeBytes = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    fdOwn fd .full desc ∗
    fsEntries .full entries ∗
    ptsTo rb.x1 dqBuf writeBytes
  post := fun rb rb' =>
    let normPath := normalizePath desc.path
    let newContent := spliceFileWrite content desc.offset writeBytes
    ⌜rb'.x0 = rb.x2⌝ ∗
    fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
    fsEntries .full (updateFsEntries entries normPath (some (.file newContent))) ∗
    ptsTo rb.x1 dqBuf writeBytes

/-- Musl `write` (`writeAtom`) satisfies `muslWriteFileSpec` (`0-sorry`). -/
theorem musl_write_file_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content writeBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "write") ctx
      (muslWriteFileSpec fd dqBuf desc entries content writeBytes) :=
  musl_write_file_sym_ok_aux fd dqBuf desc entries content writeBytes
    hpl.runtime (Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel))
    hpl.sym_write hpl.ven_write_cp hpl.ven_write_ret

/-! ## 5. Crate-Local `RawVecInner<u8>::finish_grow` (`ioFinishGrowAtom`) -/

/-- Crate-local `ioFinishGrowAtom` satisfies `finishGrowU8FreshSpec` (`0-sorry`). -/
theorem io_finish_grow_u8_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : IoPlacement pl)
    (hctx : ctx ⊢ IoLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr ioFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) :=
  io_finish_grow_u8_fresh_atom_ok_aux m outPtr physAvail slotsAvail allocStackNeed
    (Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel))
    hpl.ven_fg_shim hpl.ven_fg_alloc hshim halloc

/-- Crate-local `ioFinishGrowAtom` satisfies `finishGrowU8ReallocSpec` (`0-sorry`). -/
theorem io_finish_grow_u8_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : IoPlacement pl)
    (hctx : ctx ⊢ IoLoadedCtx pl)
    (hrealloc :
      ∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
          (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail
            reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr ioFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        reallocStackNeed) :=
  io_finish_grow_u8_realloc_atom_ok_aux m outPtr oldPtr bs physAvail slotsAvail reallocStackNeed
    (Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel))
    hpl.ven_fg_realloc hrealloc

/-! ## 6. `libsignal_cli_io::write_stdout` (`ioWriteStdoutAtom`) -/

/-- `AbiSpec` for `libsignal_cli_io::write_stdout(bytes: &[u8]) -> Result<(), IoError>`:
writes all of `bytes` to `stdoutStream` in `≤ 0x7ffff000`-byte chunks and returns `0#64` (`Ok(())`,
`stackNeed := 96`). -/
@[expose] def writeStdoutSpec (basePtr : BitVec 64) (dq : Dfrac)
    (bytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧
      rb.x1.toNat = bytes.length ∧
      basePtr.toNat + bytes.length ≤ 2 ^ 64⌝ ∗
    ptsTo basePtr dq bytes ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo basePtr dq bytes ∗
    stdoutStream (outBytes ++ bytes)

#derive_abi_frames writeStdoutSpec

/-- Callee-saved registers not saved in `write_stdout`'s 64-byte frame (`x25..x28`, `d8..d15`). -/
private def WriteStdoutUntouchedCs (rb rbL : MachineRegs) : Prop :=
  rbL.x25 = rb.x25 ∧ rbL.x26 = rb.x26 ∧ rbL.x27 = rb.x27 ∧ rbL.x28 = rb.x28 ∧
  rbL.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧
  rbL.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
  rbL.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
  rbL.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
  rbL.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
  rbL.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
  rbL.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
  rbL.simd.v15.truncate 64 = rb.simd.v15.truncate 64

private theorem reaches_inspect_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ r : MachineRegs, r = rb → Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  hk rb rfl

private def writeStdoutSavedFrame (rb : MachineRegs) : SepProp :=
  let sp' := rb.sp - 64#64
  ptsTo sp' .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp' + 16#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (sp' + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp' + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private theorem bv_sub_of_le64 {a b : Nat} (ha : a < 2 ^ 64) (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hle ha
  rw [BitVec.toNat_sub_of_le]
  · simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact hle

private theorem bv_min_if64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if BitVec.ofNat 64 a < BitVec.ofNat 64 b then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (min a b) := by
  have hlt_iff : (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hlt : a < b
  · simp [hlt_iff.mpr hlt, Nat.min_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 a < BitVec.ofNat 64 b) from fun h => hlt (hlt_iff.mp h),
          Nat.min_eq_right (Nat.le_of_not_lt hlt)]

private theorem write_stdout_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl)
    (basePtr : BitVec 64) (dq : Dfrac) (bytes outBytes : List (BitVec 8))
    (rb : MachineRegs)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp96 : 96 ≤ rb.sp.toNat)
    (hlen_lt : bytes.length < 2 ^ 64)
    (hbase_bnd : basePtr.toNat + bytes.length ≤ 2 ^ 64) :
    ∀ (remFuel : Nat) (written : Nat) (rbL : MachineRegs),
      bytes.length - written ≤ remFuel →
      written ≤ bytes.length →
      rbL.sp = rb.sp - 64#64 →
      rbL.x19 = BitVec.ofNat 64 bytes.length →
      rbL.x20 = basePtr →
      rbL.x23 = BitVec.ofNat 64 written →
      rbL.x24 = BitVec.ofNat 64 MAX_RW_COUNT →
      WriteStdoutUntouchedCs rb rbL →
      Reaches onExit (pl.atomAddr ioWriteStdoutAtom.id + 36#64)
        (ctx ∗ regsOwn rbL ∗ StackBelow (rb.sp - 64#64) 32 ∗
          writeStdoutSavedFrame rb ∗
          ptsTo basePtr dq bytes ∗
          stdoutStream (outBytes ++ bytes.take written))
        (fun pc' =>
          ⌜pc' = rb.x30⌝ ∗
            AtomSep.sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb rb'⌝ ∗
                regsOwn rb' ∗
                  StackBelow rb.sp 96 ∗
                    (⌜rb'.x0 = 0#64⌝ ∗
                     ptsTo basePtr dq bytes ∗
                     stdoutStream (outBytes ++ bytes))) := by
  have hcode : ctx ⊢ CodeAtomLoaded ioWriteStdoutAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hven_wr := hpl.ven_write_stdout_write
  have hrt : ctx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hsp_bound : 64 ≤ rb.sp.toNat := by omega
  have hsp_sub_al : (rb.sp - 64#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 64) % 16 = 0
    omega
  intro remFuel
  induction remFuel with
  | zero =>
    intro written rbL hfuel hw_le hspL hx19 hx20 hx23 hx24 hcsL
    have hw_eq : written = bytes.length := by omega
    subst hw_eq
    have hrbL_eq : rbL = { rbL with
        sp := rb.sp - 64#64,
        x19 := BitVec.ofNat 64 bytes.length,
        x20 := basePtr,
        x23 := BitVec.ofNat 64 bytes.length,
        x24 := BitVec.ofNat 64 MAX_RW_COUNT } := by
      cases rbL; dsimp only at hspL hx19 hx20 hx23 hx24
      subst hspL hx19 hx20 hx23 hx24; rfl
    rw [show regsOwn rbL = regsOwn { rbL with
        sp := rb.sp - 64#64,
        x19 := BitVec.ofNat 64 bytes.length,
        x20 := basePtr,
        x23 := BitVec.ofNat 64 bytes.length,
        x24 := BitVec.ofNat 64 MAX_RW_COUNT } from congrArg regsOwn hrbL_eq]
    dsimp only [writeStdoutSavedFrame]
    sym_steps 5
    sym_branch hbr_done
    · sym_steps
      sym_stack_free
      rw [List.take_length]
      rcases hcsL with ⟨hx25, hx26, hx27, hx28, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      sym_ret
    · exfalso
      simp at hbr_done
  | succ fuel ih =>
    intro written rbL hfuel hw_le hspL hx19 hx20 hx23 hx24 hcsL
    by_cases hw_done : written = bytes.length
    · exact ih written rbL (by omega) hw_le hspL hx19 hx20 hx23 hx24 hcsL
    · have hw_lt : written < bytes.length := by omega
      have hw64 : written < 2 ^ 64 := Nat.lt_trans hw_lt hlen_lt
      let rem := bytes.length - written
      let want := min rem MAX_RW_COUNT
      have hmax_val : MAX_RW_COUNT = 2147479552 := rfl
      have hwant_pos : 1 ≤ want := by dsimp only [want, rem]; omega
      have hwant_le_rem : want ≤ rem := Nat.min_le_left _ _
      have hwant_le_max : want ≤ MAX_RW_COUNT := Nat.min_le_right _ _
      have hwant64 : want < 2 ^ 64 := by omega
      have hrem64 : rem < 2 ^ 64 := by dsimp only [rem]; omega
      have hmax64 : MAX_RW_COUNT < 2 ^ 64 := by decide
      have hrbL_eq : rbL = { rbL with
          sp := rb.sp - 64#64,
          x19 := BitVec.ofNat 64 bytes.length,
          x20 := basePtr,
          x23 := BitVec.ofNat 64 written,
          x24 := BitVec.ofNat 64 MAX_RW_COUNT } := by
        cases rbL; dsimp only at hspL hx19 hx20 hx23 hx24
        subst hspL hx19 hx20 hx23 hx24; rfl
      rw [show regsOwn rbL = regsOwn { rbL with
          sp := rb.sp - 64#64,
          x19 := BitVec.ofNat 64 bytes.length,
          x20 := basePtr,
          x23 := BitVec.ofNat 64 written,
          x24 := BitVec.ofNat 64 MAX_RW_COUNT } from congrArg regsOwn hrbL_eq]
      clear hrbL_eq
      dsimp only [writeStdoutSavedFrame]
      sym_steps 5
      sym_branch hbr_done
      · exfalso
        simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlen_lt, Nat.mod_eq_of_lt hw64] at hbr_done
        omega
      · sym_steps 3
        simp only [bv_sub_of_le64 hlen_lt hw_le, decide_eq_true_eq]
        rw [bv_min_if64 (a := bytes.length - written) hrem64 hmax64,
            show min (bytes.length - written) MAX_RW_COUNT = want from rfl]
        let chunk := (bytes.drop written).take want
        have htl_w : (bytes.take written).length = written :=
          List.length_take_of_le hw_le
        have hchunk_len : chunk.length = want := by
          dsimp only [chunk]
          rw [List.length_take, List.length_drop]
          omega
        have hbytes_eq :
            bytes = bytes.take written ++ (chunk ++ bytes.drop (written + want)) := by
          dsimp only [chunk]
          rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
        have hsplit1 := ptsTo_append (addr := basePtr) (dq := dq)
          (bs1 := bytes.take written) (bs2 := chunk ++ bytes.drop (written + want))
          (by rw [htl_w, List.length_append, hchunk_len, List.length_drop]; omega)
        have hsplit2 := ptsTo_append (addr := basePtr + BitVec.ofNat 64 written) (dq := dq)
          (bs1 := chunk) (bs2 := bytes.drop (written + want))
          (by rw [hchunk_len, List.length_drop]; omega)
        rw [htl_w] at hsplit1
        rw [hchunk_len] at hsplit2
        have hpts_split :
            ptsTo basePtr dq bytes =
              (ptsTo basePtr dq (bytes.take written) ∗
               ptsTo (basePtr + BitVec.ofNat 64 written) dq chunk ∗
               ptsTo (basePtr + BitVec.ofNat 64 written + BitVec.ofNat 64 want) dq
                 (bytes.drop (written + want))) := by
          exact (congrArg (ptsTo basePtr dq) hbytes_eq).trans (hsplit1.trans (congrArg _ hsplit2))
        have hwrite_call : AbiCallOk onExit (pl.symAddr "write") ctx
            (muslStdoutWriteSpec dq chunk (outBytes ++ bytes.take written)) :=
          AbiCallOk.mono_ctx
            (Entails.trans hctx (by unfold IoLoadedCtx RuntimeLoadedCtx; sep_cancel))
            (write_sym_ok dq chunk (outBytes ++ bytes.take written)
              hpl.sym_write hpl.runtime.sym_syscall_cp hpl.runtime.sym_syscall_cp_c
              hpl.runtime.ndef_syscall_cp_c hpl.runtime.sym_syscall_ret
              hpl.runtime.ven_syscall_cp hpl.ven_write_cp hpl.ven_write_ret)
        conv in (ptsTo basePtr dq bytes) => rw [hpts_split]
        have _hpure_wr1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).truncate 32 = 1#32 := rfl
        have _hpure_wr2 : (BitVec.ofNat 64 want).toNat = chunk.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64, hchunk_len]
        have _hpure_wr3 : BitVec.ofNat 64 want < syscallErrThreshold := by
          rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64]
          exact Nat.lt_of_le_of_lt hwant_le_max (by decide)
        have _hpure_wr4 : chunk = [] → (basePtr + BitVec.ofNat 64 written).toNat ≤ USER_VA_LIMIT := by
          intro hnil
          rw [hnil] at hchunk_len
          simp at hchunk_len
          omega
        sym_call hwrite_call
        rcases hcsL with ⟨h25L, h26L, h27L, h28L, v8L, v9L, v10L, v11L, v12L, v13L, v14L, v15L⟩
        have hcs_ret : WriteStdoutUntouchedCs rb rb_ret :=
          ⟨hcs.x25_eq.trans h25L, hcs.x26_eq.trans h26L, hcs.x27_eq.trans h27L, hcs.x28_eq.trans h28L,
           hcs.d8_eq.trans v8L, hcs.d9_eq.trans v9L, hcs.d10_eq.trans v10L, hcs.d11_eq.trans v11L,
           hcs.d12_eq.trans v12L, hcs.d13_eq.trans v13L, hcs.d14_eq.trans v14L, hcs.d15_eq.trans v15L⟩
        have hmin_want : min chunk.length MAX_RW_COUNT = want := by
          rw [hchunk_len]
          exact Nat.min_eq_left hwant_le_max
        have hchunk_take : chunk.take (min chunk.length MAX_RW_COUNT) = chunk := by
          rw [hmin_want, List.take_of_length_le (Nat.le_of_eq hchunk_len)]
        have hout_eq :
            (outBytes ++ bytes.take written) ++ chunk.take (min chunk.length MAX_RW_COUNT) =
              outBytes ++ bytes.take (written + want) := by
          rw [hchunk_take, List.append_assoc]
          congr 1
          dsimp only [chunk]
          exact (List.take_add (l := bytes) (i := written) (j := want)).symm
        apply Reaches.assert_pure
          (φ := rb_ret.x0 = BitVec.ofNat 64 (min chunk.length MAX_RW_COUNT)) (by sep_frame)
        intro hx0_wr
        rw [hmin_want] at hx0_wr
        rw [hout_eq]
        refine reaches_inspect_regs fun rbAfter hrbAfter => ?_
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn rbAfter ∗ StackBelow (rb.sp - 64#64) 32 ∗
            writeStdoutSavedFrame rb ∗
            ptsTo basePtr dq bytes ∗
            stdoutStream (outBytes ++ bytes.take (written + want)))
          (by rw [hpts_split]; dsimp only [writeStdoutSavedFrame]; sep_frame) ?_
        have hx0_a : rbAfter.x0 = BitVec.ofNat 64 want := by
          rw [hrbAfter]; dsimp only; exact hx0_wr
        have hx19_a : rbAfter.x19 = BitVec.ofNat 64 bytes.length := by
          rw [hrbAfter]
        have hx20_a : rbAfter.x20 = basePtr := by
          rw [hrbAfter]
        have hx22_a : rbAfter.x22 = BitVec.ofNat 64 want := by
          rw [hrbAfter]
        have hx23_a : rbAfter.x23 = BitVec.ofNat 64 written := by
          rw [hrbAfter]
        have hx24_a : rbAfter.x24 = BitVec.ofNat 64 MAX_RW_COUNT := by
          rw [hrbAfter]
        have hsp_a : rbAfter.sp = rb.sp - 64#64 := by
          rw [hrbAfter]
        have hcs_a : WriteStdoutUntouchedCs rb rbAfter := by
          rw [hrbAfter]
          exact ⟨h25L, h26L, h27L, h28L,
            hcs_ret.2.2.2.2.1, hcs_ret.2.2.2.2.2.1, hcs_ret.2.2.2.2.2.2.1,
            hcs_ret.2.2.2.2.2.2.2.1, hcs_ret.2.2.2.2.2.2.2.2.1,
            hcs_ret.2.2.2.2.2.2.2.2.2.1, hcs_ret.2.2.2.2.2.2.2.2.2.2.1,
            hcs_ret.2.2.2.2.2.2.2.2.2.2.2⟩
        clear hrbAfter
        sym_branch hbr_cbz
        · exfalso
          rw [hx0_a, beq_iff_eq] at hbr_cbz
          have hz := congrArg BitVec.toNat hbr_cbz
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64] at hz
          change want = 0 at hz
          omega
        · sym_branch hbr_tbz
          · sym_steps 2
            sym_branch hbr_loop
            · have hadd_ww :
                  BitVec.ofNat 64 want + BitVec.ofNat 64 written =
                    BitVec.ofNat 64 (written + want) := by
                apply BitVec.eq_of_toNat_eq
                have hww64 : written + want < 2 ^ 64 := by omega
                simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64,
                      Nat.mod_eq_of_lt hw64, Nat.mod_eq_of_lt hww64, Nat.add_comm]
              refine reaches_inspect_regs fun rbNext hrbNext => ?_
              exact ih (written + want) rbNext
                (by omega) (by dsimp only [rem] at hwant_le_rem; omega)
                (by rw [hrbNext]; exact hsp_a)
                (by rw [hrbNext]; exact hx19_a)
                (by rw [hrbNext]; exact hx20_a)
                (by rw [hrbNext]; dsimp only; rw [hx0_a, hx23_a, hadd_ww])
                (by rw [hrbNext]; exact hx24_a)
                (by
                  rw [hrbNext]
                  rcases hcs_a with ⟨a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, b8⟩
                  exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, b8⟩)
            · exfalso
              rw [hx0_a, hx22_a] at hbr_loop
              exact absurd (BitVec.le_refl _) (of_decide_eq_false hbr_loop)
          · exfalso
            rw [hx0_a] at hbr_tbz
            have hlt63 : want < 2 ^ 63 := by omega
            have hb63 : (BitVec.ofNat 64 want).getLsbD 63 = false := by
              rw [BitVec.getLsbD_ofNat]
              exact Nat.testBit_lt_two_pow hlt63
            simp only [hb63] at hbr_tbz
            exact Bool.noConfusion hbr_tbz

/-- `libsignal_cli_io::write_stdout` (`ioWriteStdoutAtom`) satisfies `writeStdoutSpec` (`0-sorry`). -/
theorem write_stdout_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (basePtr : BitVec 64) (dq : Dfrac) (bytes outBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteStdoutAtom.id) ctx
      (writeStdoutSpec basePtr dq bytes outBytes) := by
  have hcode : ctx ⊢ CodeAtomLoaded ioWriteStdoutAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [writeStdoutSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1_len, hbase_bnd⟩ => ?_
  apply Reaches.assert_pure (φ := 96 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp96
  have hlen_lt : bytes.length < 2 ^ 64 := by rw [← hx1_len]; exact rb.x1.isLt
  have hx1_eq : rb.x1 = BitVec.ofNat 64 bytes.length := by rw [← hx1_len]; simp
  sym_stack_alloc 64
  sym_steps 9
  refine reaches_inspect_regs fun rb0 hrb0 => ?_
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗ StackBelow (rb.sp - 64#64) 32 ∗
      writeStdoutSavedFrame rb ∗
      ptsTo basePtr dq bytes ∗
      stdoutStream (outBytes ++ bytes.take 0))
    (by
      dsimp only [writeStdoutSavedFrame]
      simp only [List.take, List.append_nil]
      sep_cancel)
    ?_
  exact write_stdout_loop hpl hctx basePtr dq bytes outBytes rb hsp hsp96 hlen_lt hbase_bnd
    bytes.length 0 rb0 (by omega) (by omega)
    (by rw [hrb0])
    (by rw [hrb0]; exact hx1_eq)
    (by rw [hrb0]; exact hx0)
    (by rw [hrb0])
    (by rw [hrb0]; dsimp only; decide)
    (by rw [hrb0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Symbol-addressed `libsignal_cli_io::write_stdout` contract (`0-sorry`). -/
theorem write_stdout_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (basePtr : BitVec 64) (dq : Dfrac) (bytes outBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeStdoutSym) ctx
      (writeStdoutSpec basePtr dq bytes outBytes) := by
  rw [hpl.sym_write_stdout]
  exact write_stdout_atom_ok basePtr dq bytes outBytes hpl hctx

end LibsignalBinary.Proofs.Cli.IoBase

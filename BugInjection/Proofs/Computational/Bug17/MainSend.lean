/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookSync -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain2a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.PanicFmtAny
public import BugInjection.Proofs.Computational.Bug17.Carve
public import BugInjection.Proofs.Computational.Bug17.MainSendKit
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.MainExecParse5
import LibsignalBinary.Proofs.Cli.MainExecCommit1
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain1
import LibsignalBinary.Proofs.Cli.MainExecMain2
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import GeneratedLean.CliAtoms

/-!
# Mutated `main` Execution Proof for `Synthetic/Bug17` (`Bug17.MainSend`)

Verifies `bug17MainAtom + 0x000 .. +0x1040` on a 2-argument `["send", peerAddr]` invocation
using the 16 carved sub-windows from `Bug17.MainSendKit` (`0` `maxHeartbeats`, `0` `sorry`):
parses args, reads `stdin` & `"coins"`, opens `Stores`, calls `libsignal_cli::run`, commits
6 empty + 2 singleton directories, writes `outBs ++ ikBs ++ stdinBs` to `stdout`, and aborts
via `panic_fmt` (`SIGABRT`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug17.MainSend

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk CodeAtomLoaded MachineRegs StackBelow Reaches
  ValidRelFilePath cStringOfBytes updateFsEntries emp ptsTo ptsToU64 ptsToUninit ptsTo_append
  regsOwn fdCredit fsEntries stdinStream stdoutStream
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
)
open VerifiedLibraries.MuslRust (
  memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30 rawVecGrowCapGen rawVecGrowCapGen_ge_req
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Defs (
  openatCap openatCap_intro
  cstrPaddedPtsTo strlenPaddedSpec_frameX16 strlenPaddedSpec_frameX30
  utf8Validate FromUtf8ResultOwn fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookPlacement PanicHookLoadedCtx PanicLocationAt)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraPlacement PanicHookExtraCtx isZeroSlowPathSym
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (EmptyEnviron)
open LibsignalBinary.Proofs.Cli.LinkPanicHookSync (isZeroSlowPathSpec)
open LibsignalBinary.Proofs.Cli.Coins (nextGlobalAtom leftGlobalAtom CoinsGlobalsOwn CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliOptAddressOwn DirEntrySliceOwn DirOwn StoresState StoresOwn
  CliCallVal CliCallOwn CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (identitiesDirBytes sessionsDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainDataCtx CliMainDataCtxPart1 CliMainDataCtxPart2)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval cliRunSpec_frameX16 cliRunSpec_frameX30 cliRunAtom)
open LibsignalBinary.Proofs.Cli.IoBase (write_stdout_sym_ok writeStdoutSpec_frameX16 writeStdoutSpec_frameX30)
open LibsignalBinary.Proofs.Cli.IoDefs (
  STDIN_CAP FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  RustVecU8Buf file_cap_le_max_malloc_req mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
  reallocPhysCost_le_io_step reallocSlotsCost_le_io_step
  reaches_bupd_focus reaches_extract_pure reaches_dealloc_vec_buf
  ptsTo_leBytes64_pair bv_add_nat64 bv_sub_of_le64
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.Io (
  read_stdin_sym_ok readStdinSpec_frameX16 readStdinSpec_frameX30
  read_file_existing_sym_ok readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
  write_file_ok_sym_ok writeFileOkSpec_frameX16 writeFileOkSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cliDoReserveAtom cli_do_reserve_grow_atom_ok ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirEffectivePath idKeyPairFileBytes)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit
  reaches_forget_vecHdr24 ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  addressAtom cliAddressSpec_frameX16 cliAddressSpec_frameX30 cliAddressAllocLen
  coinsPathBytes cmdSendBytes CommitEntryValid CommitStoresValid commitStoresEntries
  COMMIT_ENTRY_PHYS COMMIT_ENTRY_SLOTS DirHeapOwn
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  CliArgvCstrsOwn cliArgvCstrsOwn_getElem cliArgvCstrsOwn_slice_ptsTo utf8Validate_eq_none_of_ascii
)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  VecHeapOwn cliAddressOwn_to_words rustVecU8Own_to_vecHeapOwn vecHeapOwn_dealloc
)
open LibsignalBinary.Proofs.Cli.MainExecCommit1 (
  DirEntryRest dirEntry_borrow dirEntry_restore rawVecGrowCapGen_le_bound getLsbD_63_false_of_lt
)
open LibsignalBinary.Proofs.Cli.MainExecCommit (
  reaches_inspect_any reaches_rw2 reaches_ent1 reaches_forget_dirHdr40 dirOwn_open_hdr4
)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (rodata_extract)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (reaches_add_ro)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (
  MAX_SEND_PLAINTEXT reaches_perm ofNat_add_one_ne_zero rustVecU8Buf_leak_persist
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl)
open BugInjection.Proofs.Computational.Tier1b.PanicFmtAny (PanicHookAbortPreAny panic_fmt_static_any_ok)
open BugInjection.Proofs.Computational.Bug17.Carve (
  bug17Pl bug17FullPlacement bug17MainAtom bug17PanicStrAtom bug17PanicLocAtom bug17CliSrcStrAtom
)
open BugInjection.Proofs.Computational.Bug17.MainSendKit
open LibsignalBinary.Generated.Cli (
  cst8Atom cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom cst16_off80Atom cst16_off90Atom
)
open CryptoVerification.BugInjection.MutantAtoms (
  cst16_off40AtomId cst16_off50AtomId cst16_off60AtomId cst16_off70AtomId cst16_off80AtomId cst16_off90AtomId
  rNvCs1I412x8Eqqt_13libsignal_cli7addressAtomId rNvCs1I412x8Eqqt_13libsignal_cli3runAtomId
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0AtomId rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0AtomId
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtomId
)

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  strlenPaddedSpec_frameX16 strlenPaddedSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  cliAddressSpec_frameX16 cliAddressSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  readStdinSpec_frameX16 readStdinSpec_frameX30
  readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
  cliRunSpec_frameX16 cliRunSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  writeFileOkSpec_frameX16 writeFileOkSpec_frameX30
  writeStdoutSpec_frameX16 writeStdoutSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
  word64OfBytesLE_leBytes64_pair_0 word64OfBytesLE_leBytes64_pair_8

private abbrev b17IoPl := bug17FullPlacement.cliAll.hrm.io
private abbrev b17DropPl := bug17FullPlacement.cliAll.storesDrop
private abbrev b17ParsePl := bug17FullPlacement.cliAll.parse
private abbrev b17DoResId :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtomId

private theorem selfPtr_add16 (sp : BitVec 64) :
    ((sp - 96#64) - 0x28#64) + BitVec.ofNat 64 16 = (sp - 96#64) - 0x18#64 := by bv_omega
private theorem selfPtr_add8 (sp : BitVec 64) :
    (sp - 96#64) - 0x20#64 = ((sp - 96#64) - 0x28#64) + 8#64 := by bv_omega
private theorem selfPtr_eq_spF (sp : BitVec 64) :
    (sp - 96#64) - 0x28#64 = (sp - 1264#64) + 0x468#64 := by bv_omega

local macro "b17_join_pair " p:term "," w0:term "," w1:term : tactic =>
  `(tactic| (have hjp := ptsToU64_pair_eq $p $w0 $w1
             simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hjp
             sep_rw [Entails.of_eq hjp]; clear hjp))

private abbrev FrameC0 (spF cstrBufPtr sendPtr addrPtr : BitVec 64) (addrLen : Nat) : SepProp :=
  p64 spF 0#64 ∗ pu (spF + 0x08#64) 64 ∗ pu (spF + 0x48#64) 8 ∗ pu (spF + 0x50#64) 8 ∗
  pu (spF + 0x58#64) 16 ∗ pu (spF + 0x68#64) 8 ∗ pu (spF + 0x70#64) 24 ∗ pu (spF + 0x88#64) 320 ∗
  pu (spF + 0x1c8#64) 24 ∗ pu (spF + 0x1e0#64) 8 ∗ pu (spF + 0x1e8#64) 312 ∗ pu (spF + 0x320#64) 8 ∗
  pu (spF + 0x328#64) 8 ∗ pu (spF + 0x330#64) 8 ∗ pu (spF + 0x338#64) 296 ∗ pu (spF + 0x460#64) 48 ∗
  p64x2 cstrBufPtr sendPtr (BitVec.ofNat 64 cmdSendBytes.length) ∗
  p64x2 (cstrBufPtr + 16#64) addrPtr (BitVec.ofNat 64 addrLen)

private abbrev Frame540 (spF devWord : BitVec 64) : SepProp :=
  pu (spF + 0x48#64) 8 ∗ p64 (spF + 0x50#64) devWord ∗ pu (spF + 0x58#64) 16 ∗
  p64 (spF + 0x68#64) SEND_TAG ∗ pu (spF + 0x70#64) 24 ∗ pu (spF + 0x1c8#64) 344

private abbrev FrameStdinSlots (spF inPtr : BitVec 64) (inCap stdinLen : Nat) : SepProp :=
  p64 (spF + 0x48#64) (BitVec.ofNat 64 stdinLen) ∗
  p64 (spF + 0x58#64) inPtr ∗ p64 (spF + 0x60#64) (BitVec.ofNat 64 inCap)

private abbrev CommitLoopRegs (rb : MachineRegs) (sp0 : BitVec 64) (idx : Nat) : Prop :=
  rb.sp = sp0 - 1264#64 ∧ rb.x21 = BitVec.ofNat 64 idx ∧
  rb.x23 = (sp0 - 1264#64) + 0x1d8#64 ∧ rb.x25 = SEND_TAG ∧
  rb.x27 = 40#64 ∧ rb.x29 = sp0 - 96#64

/-! ## 1. Stage 1a (`+0x000 .. +0x0c0`): Prologue & `argv` C-String Collection -/

private theorem bug17_main_collect_cstrs {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {argv0Ptr sendPtr addrPtr : BitVec 64}
    {addrBs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = 3#64) (hx1 : rb0.x1 = argv0Ptr)
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 16 ≤ 2 ^ 64)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) [(sendPtr, cmdSendBytes), (addrPtr, addrBs)])
    (hphys : IO_STEP_PHYS ≤ physAvail) (hslots : IO_STEP_SLOTS ≤ slotsAvail)
    (hk : ∀ (rbc0 : MachineRegs) (cstrBufPtr : BitVec 64) (pa1 sa1 : Nat),
      pa1 = physAvail - mallocPhysCost 32 → sa1 = slotsAvail - mallocSlotsCost 32 →
      cstrBufPtr ≠ 0#64 → cstrBufPtr.toNat % 8 = 0 → cstrBufPtr.toNat + 32 ≤ 2 ^ 64 →
      rbc0.sp = rb0.sp - 1264#64 → rbc0.x19 = cstrBufPtr →
      rbc0.x22 = cstrBufPtr + 32#64 → rbc0.x23 = 2#64 → rbc0.x29 = rb0.sp - 96#64 →
      Reaches onExit (b17MainPC + 0xc0#64)
        (ctx ∗ regsOwn rbc0 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          FrameC0 (rb0.sp - 1264#64) cstrBufPtr sendPtr addrPtr addrBs.length ∗
          m.Heap pa1 sa1 ∗ rest) post) :
    Reaches onExit b17MainPC
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (bug17MainStackNeed m rstk) ∗
        m.Heap physAvail slotsAvail ∗ rest) post := by
  let spF := rb0.sp - 1264#64
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have hsp96_sub : (rb0.sp - 96#64) - 1168#64 = spF := by dsimp [spF]; bv_omega
  have hstk_split1 : bug17MainStackNeed m rstk = 96 + (1168 + bug17MainStackRem m rstk) := by
    dsimp [bug17MainStackNeed, bug17MainStackRem]; omega
  rw [hstk_split1]
  refine reaches_with_b17Sub_entry deps.codeMain (by sep_frame; exact Entails.rfl) fun _ => ?_
  sym_stack_alloc 96; sym_steps 7; sym_stack_alloc 1168
  rw [show 96 + (1168 + bug17MainStackRem m rstk) - 96 - 1168 = bug17MainStackRem m rstk by omega,
      hsp96_sub, hx0, hx1]
  b17_split_uninit spF, 1168, [8, 64, 8, 8, 16, 8, 24, 320, 24, 8, 312, 8, 8, 8, 296, 48]
  sym_steps 3
  rw [hsp96_sub, show (3#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
    0#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = 3#64 by decide]
  sym_steps 3
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 1#64 by decide]
  sym_steps 4
  rw [show (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true from rfl]
  simp only [decide_true, Bool.and_self, ↓reduceIte]
  refine step_bug17_ccmp_44 (by sep_frame; exact Entails.rfl) ?_
  rw [bug17_ccmp_44_pstate _ _ rfl rfl rfl]
  sym_branch hbr_ls; sym_branch hbr_empty; sym_steps 2
  b17_call b17Win0000, 0, 0x68, deps.runtime.rust_no_alloc_shim_ok deps.runtimeCtx
  sym_steps 3
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 by decide]
  have halloc_stk : m.mallocStackNeed ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hmp32 : mallocPhysCost 32 ≤ IO_STEP_PHYS := mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; decide)
  have hms32 : mallocSlotsCost 32 ≤ IO_STEP_SLOTS := mallocSlotsCost_le_io_step 32
  have hal1_p : mallocPhysCost 32 ≤ physAvail := by omega
  have hal1_s : mallocSlotsCost 32 ≤ slotsAvail := by omega
  b17_call b17Win0000, 0, 0x78, deps.runtime.rust_alloc_ok m physAvail slotsAvail deps.runtimeCtx deps.mallocCtx
  set cstrBufPtr := rb_ret.x0
  sym_open_inv as ⟨hcstr_nz, hcstr_al, _, hcstr_bnd⟩
  let pa1 := physAvail - mallocPhysCost 32; let sa1 := slotsAvail - mallocSlotsCost 32
  sym_branch hbr_oom1
  · exact absurd (beq_iff_eq.mp hbr_oom1) hcstr_nz
  · sym_steps 4; sym_branch hbr_lo2; sym_steps 4
    b17_split_uninit cstrBufPtr, 32, [16, 16]
    have hget0 := Entails.trans hctx_argv (cliArgvCstrsOwn_getElem (k := 0) (by simp) hargv_bnd)
    have hget1 := Entails.trans hctx_argv (cliArgvCstrsOwn_getElem (k := 1) (by simp) hargv_bnd)
    simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
      Nat.mul_one, List.getElem_cons_succ] at hget0 hget1
    have hstk64 : 64 ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
    refine b17_add_exists hget0 (by sep_frame; exact Entails.rfl) fun pad0 => ?_
    sym_steps 2
    b17_call b17Win0000, 0, 0xac, deps.runtime.strlen_ok sendPtr .discarded cmdSendBytes pad0 deps.runtimeCtx
    refine reaches_extract_pure (P := ⌜rb_ret.x0 = BitVec.ofNat 64 cmdSendBytes.length⌝)
      (by sep_cancel; exact Entails.rfl) Entails.rfl fun hlen0 => ?_
    rw [hlen0]; sym_steps 3; sym_branch hbr_ne0
    refine b17_add_exists hget1 (by sep_frame; exact Entails.rfl) fun pad1 => ?_
    sym_steps 2
    b17_call b17Win0000, 0, 0xac, deps.runtime.strlen_ok addrPtr .discarded addrBs pad1 deps.runtimeCtx
    refine reaches_extract_pure (P := ⌜rb_ret.x0 = BitVec.ofNat 64 addrBs.length⌝)
      (by sep_cancel; exact Entails.rfl) Entails.rfl fun hlen1 => ?_
    rw [hlen1]; sym_steps 3; sym_branch hbr_ne1
    b17_exit b17Win0000, 0, 0xc0#64
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbc0 hrbc0 => ?_
    exact reaches_perm (hk rbc0 cstrBufPtr pa1 sa1 rfl rfl hcstr_nz (by omega)
      (by omega) (by rw [hrbc0]) (by rw [hrbc0]) (by rw [hrbc0])
      (by rw [hrbc0]) (by rw [hrbc0])) (by dsimp only [FrameC0, p64, p64x2, pu, spF]; sep_cancel)

/-! ## 2. Stage 1b (`+0x0c0 .. +0x540`): UTF-8 Validation, `"send"` Match, & `address()` -/

private theorem bug17_main_parse_addr_358_540 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb358 : MachineRegs} {sendPtr addrPtr strBufPtr : BitVec 64}
    {addrBs rName : List (BitVec 8)} {rDev : BitVec 8}
    {pa2 sa2 : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (haddr_len : addrBs.length ≤ 16384)
    (haddr_bnd : addrPtr.toNat + addrBs.length ≤ 2 ^ 64)
    (hstr_nz : strBufPtr ≠ 0#64) (hstr_al : strBufPtr.toNat % 16 = 0)
    (hstr_bnd : strBufPtr.toNat + 64 ≤ 2 ^ 64)
    (hparse_addr : parseCliAddress uuidTryParse addrBs = some (rName, rDev))
    (hphys : IO_STEP_PHYS ≤ pa2) (hslots : IO_STEP_SLOTS ≤ sa2)
    (hsp : rb358.sp = rb0.sp - 1264#64) (h21 : rb358.x21 = strBufPtr)
    (h25 : rb358.x25 = 4#64) (h29 : rb358.x29 = rb0.sp - 96#64)
    (hk : ∀ (rb540 : MachineRegs) (nameCap pa' sa' : Nat) (namePtr devWord : BitVec 64),
      pa2 - IO_STEP_PHYS ≤ pa' → sa2 - IO_STEP_SLOTS ≤ sa' →
      nameCap < 2 ^ 63 → devWord.truncate 8 = rDev →
      rb540.sp = rb0.sp - 1264#64 → rb540.x20 = BitVec.ofNat 64 rName.length →
      rb540.x23 = 0#64 → rb540.x24 = BitVec.ofNat 64 nameCap →
      rb540.x26 = namePtr → rb540.x29 = rb0.sp - 96#64 →
      Reaches onExit (b17MainPC + 0x540#64)
        (ctx ∗ regsOwn rb540 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          p64 (rb0.sp - 1264#64) 0#64 ∗ pu ((rb0.sp - 1264#64) + 0x08#64) 64 ∗
          Frame540 (rb0.sp - 1264#64) devWord ∗ pu ((rb0.sp - 1264#64) + 0x88#64) 320 ∗
          pu ((rb0.sp - 1264#64) + 0x320#64) 320 ∗ pu ((rb0.sp - 1264#64) + 0x460#64) 48 ∗
          VecHeapOwn m.Block nameCap namePtr rName ∗ m.Heap pa' sa' ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x358#64)
      ((ctx ∗ ptsTo sendPtr .discarded cmdSendBytes ∗ ptsTo addrPtr .discarded addrBs) ∗
        regsOwn rb358 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        p64 (rb0.sp - 1264#64) 0#64 ∗ pu ((rb0.sp - 1264#64) + 0x08#64) 64 ∗
        pu ((rb0.sp - 1264#64) + 0x48#64) 8 ∗ pu ((rb0.sp - 1264#64) + 0x50#64) 8 ∗
        pu ((rb0.sp - 1264#64) + 0x58#64) 16 ∗ pu ((rb0.sp - 1264#64) + 0x68#64) 8 ∗
        pu ((rb0.sp - 1264#64) + 0x70#64) 24 ∗ pu ((rb0.sp - 1264#64) + 0x88#64) 320 ∗
        pu ((rb0.sp - 1264#64) + 0x1c8#64) 32 ∗ pu ((rb0.sp - 1264#64) + 0x1e8#64) 312 ∗
        p64 ((rb0.sp - 1264#64) + 0x320#64) 4#64 ∗ p64 ((rb0.sp - 1264#64) + 0x328#64) strBufPtr ∗
        p64 ((rb0.sp - 1264#64) + 0x330#64) 2#64 ∗ pu ((rb0.sp - 1264#64) + 0x338#64) 296 ∗
        pu ((rb0.sp - 1264#64) + 0x460#64) 48 ∗
        p64 strBufPtr sendPtr ∗ p64 (strBufPtr + 8#64) (BitVec.ofNat 64 cmdSendBytes.length) ∗
        p64x2 (strBufPtr + 16#64) addrPtr (BitVec.ofNat 64 addrBs.length) ∗
        pu (strBufPtr + 32#64) 32 ∗ m.Block strBufPtr 64 ∗ m.Heap pa2 sa2 ∗ rest) post := by
  set spF := rb0.sp - 1264#64; dsimp only [p64, p64x2, pu]
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have htoS' : (ctx ∗ ptsTo sendPtr .discarded cmdSendBytes ∗ ptsTo addrPtr .discarded addrBs) ⊢ ctx :=
    sepConj_elim_left _ _
  have hp1d0 : ∀ (p : BitVec 64) (l : Nat),
      (ptsToU64 (spF + 0x1c8#64 + 8#64) .full p ∗ ptsToU64 (spF + 0x1c8#64 + 16#64) .full (BitVec.ofNat 64 l)) =
      p64x2 (spF + 0x1d0#64) p (BitVec.ofNat 64 l) := fun p l => by
    rw [show (spF + 0x1c8#64) + 8#64 = spF + 0x1d0#64 by bv_omega,
        show (spF + 0x1c8#64) + 16#64 = (spF + 0x1d0#64) + 8#64 by bv_omega,
        ← ptsTo_leBytes64_pair]
  b17_regs rb358,
    { rb358 with sp := spF, x21 := strBufPtr, x25 := 4#64, x29 := rb0.sp - 96#64 }, [hsp h21 h25 h29]
  b17_enter b17Win0358, 0x358, 0, Entails.trans htoS' deps.codeMain, b17Win0358_ok
  sym_steps 2
  have haddr_stk : 1200 + m.mallocStackNeed ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have haddr_alloc_le : cliAddressAllocLen addrBs ≤ addrBs.length := by
    unfold cliAddressAllocLen; rw [hparse_addr]; unfold parseCliAddress at hparse_addr
    split at hparse_addr; · cases hparse_addr
    · split at hparse_addr; · cases hparse_addr
      · split at hparse_addr; · cases hparse_addr
        · injection hparse_addr with hp; cases hp; dsimp only; rw [List.length_take]; exact Nat.min_le_right _ _
  have hopt_p : optAllocPhysCost (cliAddressAllocLen addrBs) ≤ IO_STEP_PHYS := by
    unfold optAllocPhysCost; split; · exact Nat.zero_le _
    · exact mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; omega)
  have hopt_s : optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ IO_STEP_SLOTS := by
    unfold optAllocSlotsCost; split; · exact Nat.zero_le _
    · exact mallocSlotsCost_le_io_step _
  have haddr_p : optAllocPhysCost (cliAddressAllocLen addrBs) ≤ pa2 := by omega
  have haddr_s : optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ sa2 := by omega
  have h1c8_bnd32 : (spF + 0x1c8#64).toNat + 32 ≤ 2 ^ 64 :=
    (spF1264_off_props 0x1c8 32 hspF_al hspF_ge hspF_bnd).2.2
  have hcall_addr := liftB17AtomOk' b17Win0358 0x358 htoS'
    (deps.address_ok (spF + 0x1c8#64) addrPtr .discarded addrBs pa2 sa2)
  rw [show (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0358.id 0x358).atomAddr addressAtom.id =
      (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0358.id 0x358).atomAddr
        rNvCs1I412x8Eqqt_13libsignal_cli7addressAtomId by decide] at hcall_addr
  have := b17_veneer_none b17Win0358 0x358 0x08
  sym_call hcall_addr
  rw [hparse_addr]; dsimp only [CliOptAddressOwn]
  refine reaches_ent1 (cliAddressOwn_to_words m.Block (spF + 0x1c8#64) rName rDev) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨nameCap, namePtr, devWord, _, hnc63, hdev_eq⟩
  rw [show (spF + 0x1c8#64) + 24#64 = spF + 0x1e0#64 by bv_omega,
      ← AtomSep.sepConj_assoc (ptsToU64 (spF + 0x1c8#64 + 8#64) _ _), hp1d0]
  dsimp only [p64x2]; unfold ptsToU64; sym_steps 2; sym_branch hbr_addr_none
  · exact absurd (beq_iff_eq.mp hbr_addr_none) (ofNat_add_one_ne_zero hnc63)
  · sym_steps 7; b17_exit b17Win0358, 0x358, 0x524#64
    b17_enter b17Win0524, 0x524, 0, Entails.trans htoS' deps.codeMain, b17Win0524_ok
    sym_steps 2; sym_branch hbr_x25_0
    b17_forget [bupd_pts8 strBufPtr, bupd_pts8 (strBufPtr + 8#64), bupd_pts16 (strBufPtr + 16#64)]
    b17_merge_uninit strBufPtr, 64, [8, 8, 16, 32]
    sym_steps 3
    have hfree_stk : m.freeStackNeed ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
    let pa3 := pa2 - optAllocPhysCost (cliAddressAllocLen addrBs)
    let sa3 := sa2 - optAllocSlotsCost (cliAddressAllocLen addrBs)
    have := b17_veneer_none b17Win0524 0x524 0x18
    sym_call (liftB17SymOk' b17Win0524 0x524 htoS'
      (dealloc_no_refund_in_runtime_ctx m strBufPtr 64 pa3 sa3 b17DropPl deps.runtimeCtx deps.mallocCtx))
    b17_exit b17Win0524, 0x524, 0x540#64
    b17_forget [bupd_pts8 (spF + 0x1c8#64), bupd_pts16 (spF + 0x1d0#64), bupd_pts8 (spF + 0x1e0#64),
                bupd_pts8 (spF + 0x320#64), bupd_pts8 (spF + 0x328#64), bupd_pts8 (spF + 0x330#64)]
    b17_merge_uninit (spF + 0x1c8#64), 344, [8, 16, 8, 312]
    b17_merge_uninit (spF + 0x320#64), 320, [8, 8, 8, 296]
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb540 hrb540 => ?_
    exact reaches_perm (hk rb540 nameCap pa3 sa3 namePtr devWord (by dsimp [pa3]; omega)
      (by dsimp [sa3]; omega) hnc63 hdev_eq (by rw [hrb540]) (by rw [hrb540])
      (by rw [hrb540]) (by rw [hrb540]) (by rw [hrb540]) (by rw [hrb540]))
      (by dsimp only [Frame540, p64, pu, spF]; sep_cancel)

private theorem bug17_main_parse_send_2d8_358 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb2d8 : MachineRegs} {sendPtr strBufPtr : BitVec 64}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hsp : rb2d8.sp = rb0.sp - 1264#64) (h20 : rb2d8.x20 = 2#64)
    (h21 : rb2d8.x21 = strBufPtr) (h29 : rb2d8.x29 = rb0.sp - 96#64)
    (hk : ∀ rb358 : MachineRegs,
      rb358.sp = rb0.sp - 1264#64 → rb358.x21 = strBufPtr →
      rb358.x25 = 4#64 → rb358.x29 = rb0.sp - 96#64 →
      Reaches onExit (b17MainPC + 0x358#64)
        (ctx ∗ regsOwn rb358 ∗ ptsTo sendPtr .discarded cmdSendBytes ∗
          p64 ((rb0.sp - 1264#64) + 0x320#64) 4#64 ∗
          p64 ((rb0.sp - 1264#64) + 0x328#64) strBufPtr ∗
          p64 ((rb0.sp - 1264#64) + 0x330#64) 2#64 ∗
          p64 strBufPtr sendPtr ∗
          p64 (strBufPtr + 8#64) (BitVec.ofNat 64 cmdSendBytes.length) ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x2d8#64)
      (ctx ∗ regsOwn rb2d8 ∗ ptsTo sendPtr .discarded cmdSendBytes ∗
        p64 ((rb0.sp - 1264#64) + 0x320#64) 4#64 ∗
        p64 ((rb0.sp - 1264#64) + 0x328#64) strBufPtr ∗
        p64 ((rb0.sp - 1264#64) + 0x330#64) 2#64 ∗
        p64x2 strBufPtr sendPtr (BitVec.ofNat 64 cmdSendBytes.length) ∗ rest) post := by
  set spF := rb0.sp - 1264#64; dsimp only [p64, p64x2]
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  b17_regs rb2d8,
    { rb2d8 with sp := spF, x20 := 2#64, x21 := strBufPtr, x29 := rb0.sp - 96#64 },
    [hsp h20 h21 h29]
  b17_enter b17Win02d8, 0x2d8, 0, deps.codeMain, b17Win02d8_ok
  sym_steps 2; sym_branch hbr_cmn25; sym_steps 2; sym_branch hbr_ne2
  rw [ptsTo_leBytes64_pair strBufPtr sendPtr (BitVec.ofNat 64 cmdSendBytes.length)]
  unfold ptsToU64; sym_steps 2; sym_branch hbr_len4
  have hsend_w32 : cmdSendBytes = leBytes32 0x646e6573#32 := by decide
  sym_steps 5; sym_branch hbr_send
  b17_exit b17Win02d8, 0x2d8, 0x358#64
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb358 hrb358 => ?_
  exact reaches_perm (hk rb358 (by rw [hrb358]) (by rw [hrb358]) (by rw [hrb358]) (by rw [hrb358]))
    (by dsimp only [p64, spF]; sep_cancel)

private theorem bug17_main_parse_utf8_114_2d8_gen {onExit : ProcessOutcome → Prop}
    {pl : AtomSep.ObjLink.LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit bug17Pl} {rstk : Nat}
    {rb0 rb114 : MachineRegs} {addrPtr cstrBufPtr strBufPtr : BitVec 64}
    {addrBs : List (BitVec 8)} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded b17Win00c0 pl)
    (hven : ∀ off, pl.veneerAt b17Win00c0.id off = none)
    (hfrom_utf8 : AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Sym) ctx
      (LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Spec addrPtr ((rb0.sp - 1264#64) + 0x1c8#64) .discarded addrBs))
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (haddr_nz : addrPtr ≠ 0#64) (haddr_bnd : addrPtr.toNat + addrBs.length < 2 ^ 64)
    (hutf8_addr : utf8Validate addrBs = none)
    (hsp : rb114.sp = rb0.sp - 1264#64) (h19 : rb114.x19 = cstrBufPtr)
    (h21 : rb114.x21 = strBufPtr) (h22 : rb114.x22 = cstrBufPtr + 32#64)
    (h29 : rb114.x29 = rb0.sp - 96#64)
    (hk : ∀ rb2d8 : MachineRegs,
      rb2d8.sp = rb0.sp - 1264#64 → rb2d8.x20 = 2#64 → rb2d8.x21 = strBufPtr →
      rb2d8.x29 = rb0.sp - 96#64 →
      Reaches onExit (pl.atomAddr b17Win00c0.id + 0x218#64)
        (ctx ∗ regsOwn rb2d8 ∗ ptsTo addrPtr .discarded addrBs ∗
          StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          pu ((rb0.sp - 1264#64) + 0x1c8#64) 32 ∗
          p64 ((rb0.sp - 1264#64) + 0x320#64) 4#64 ∗ p64 ((rb0.sp - 1264#64) + 0x328#64) strBufPtr ∗
          p64 ((rb0.sp - 1264#64) + 0x330#64) 2#64 ∗
          p64x2 (strBufPtr + 16#64) addrPtr (BitVec.ofNat 64 addrBs.length) ∗ rest) post) :
    Reaches onExit (pl.atomAddr b17Win00c0.id + 0x54#64)
      (ctx ∗ regsOwn rb114 ∗ ptsTo addrPtr .discarded addrBs ∗
        StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        pu ((rb0.sp - 1264#64) + 0x1c8#64) 24 ∗ pu ((rb0.sp - 1264#64) + 0x1e0#64) 8 ∗
        p64 ((rb0.sp - 1264#64) + 0x320#64) 4#64 ∗ p64 ((rb0.sp - 1264#64) + 0x328#64) strBufPtr ∗
        p64 ((rb0.sp - 1264#64) + 0x330#64) 1#64 ∗
        p64x2 (cstrBufPtr + 16#64) addrPtr (BitVec.ofNat 64 addrBs.length) ∗
        pu (strBufPtr + 16#64) 16 ∗ rest) post := by
  set spF := rb0.sp - 1264#64; dsimp only [p64, p64x2, pu]
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  obtain ⟨h1c8_nz, h1c8_al, h1c8_bnd⟩ := spF1264_off_props 0x1c8 24 hspF_al hspF_ge hspF_bnd
  change spF + 0x1c8#64 ≠ 0#64 at h1c8_nz; change (spF + 0x1c8#64).toNat % 8 = 0 at h1c8_al
  change (spF + 0x1c8#64).toNat + 24 ≤ 2 ^ 64 at h1c8_bnd
  have hp1d0 : ∀ (p : BitVec 64) (l : Nat),
      (ptsToU64 (spF + 0x1c8#64 + 8#64) .full p ∗ ptsToU64 (spF + 0x1c8#64 + 16#64) .full (BitVec.ofNat 64 l)) =
      p64x2 (spF + 0x1d0#64) p (BitVec.ofNat 64 l) := fun p l => by
    rw [show (spF + 0x1c8#64) + 8#64 = spF + 0x1d0#64 by bv_omega,
        show (spF + 0x1c8#64) + 16#64 = (spF + 0x1d0#64) + 8#64 by bv_omega,
        ← ptsTo_leBytes64_pair]
  b17_regs rb114,
    { rb114 with
      sp := spF, x19 := cstrBufPtr, x21 := strBufPtr,
      x22 := cstrBufPtr + 32#64, x29 := rb0.sp - 96#64 }, [hsp h19 h21 h22 h29]
  have hcode' : (ctx ∗ ptsTo addrPtr .discarded addrBs) ⊢ CodeAtomLoaded b17Win00c0 pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  sym_steps 6
  have := hven 0x6c
  sym_call (AbiCallOk.mono_ctx (sepConj_elim_left _ _) hfrom_utf8)
  rw [hutf8_addr]; dsimp only [FromUtf8ResultOwn]
  have hu4_split : ptsTo (spF + 0x1c8#64) .full (leBytes64 0#64) =
      (ptsTo (spF + 0x1c8#64) .full (leBytes32 0#32) ∗ ptsTo (spF + 0x1cc#64) .full (leBytes32 0#32)) := by
    have h := ptsTo_append (addr := spF + 0x1c8#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
    rwa [show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl,
         show (spF + 0x1c8#64) + 4#64 = spF + 0x1cc#64 by bv_omega] at h
  rw [AtomSep.sepConj_assoc, hp1d0]; dsimp only [p64x2]; unfold ptsToU64; rw [hu4_split]
  sym_steps 1; sym_branch hbr_u1; sym_steps 3; sym_branch hbr_grow; sym_steps 7
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) + 1#64 = 2#64 by decide]
  sym_branch hbr_loop; sym_steps 1
  b17_forget [bupd_pts4 (spF + 0x1c8#64), bupd_pts4 (spF + 0x1cc#64), bupd_pts16 (spF + 0x1d0#64)]
  b17_merge_uninit (spF + 0x1c8#64), 32, [4, 4, 16, 8]
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb2d8 hrb2d8 => ?_
  exact reaches_perm (hk rb2d8 (by rw [hrb2d8]) (by rw [hrb2d8]) (by rw [hrb2d8]) (by rw [hrb2d8]))
    (by dsimp only [p64, p64x2, pu, spF]; sep_cancel)

private theorem bug17_main_parse_utf8_0c0_114_gen {onExit : ProcessOutcome → Prop}
    {pl : AtomSep.ObjLink.LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit bug17Pl} {rstk : Nat}
    {rb0 rbc0 : MachineRegs} {sendPtr cstrBufPtr : BitVec 64}
    {pa1 sa1 : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded b17Win00c0 pl)
    (hven : ∀ off, pl.veneerAt b17Win00c0.id off = none)
    (hfrom_utf8 : AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Sym) ctx
      (LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Spec sendPtr ((rb0.sp - 1264#64) + 0x1c8#64) .discarded cmdSendBytes))
    (hno_shim : AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym) ctx
      VerifiedLibraries.RustStd.rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (VerifiedLibraries.RustStd.rdlAllocSpec m.Heap m.Block pa1 sa1 m.mallocStackNeed))
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hsend_nz : sendPtr ≠ 0#64) (hsend_bnd : sendPtr.toNat + cmdSendBytes.length < 2 ^ 64)
    (hphys : mallocPhysCost 64 ≤ pa1) (hslots : mallocSlotsCost 64 ≤ sa1)
    (hsp : rbc0.sp = rb0.sp - 1264#64) (h19 : rbc0.x19 = cstrBufPtr)
    (h22 : rbc0.x22 = cstrBufPtr + 32#64) (h23 : rbc0.x23 = 2#64) (h29 : rbc0.x29 = rb0.sp - 96#64)
    (hk : ∀ (rb114 : MachineRegs) (strBufPtr : BitVec 64),
      strBufPtr ≠ 0#64 → strBufPtr.toNat % 16 = 0 → strBufPtr.toNat + 64 ≤ 2 ^ 64 →
      rb114.sp = rb0.sp - 1264#64 → rb114.x19 = cstrBufPtr → rb114.x21 = strBufPtr →
      rb114.x22 = cstrBufPtr + 32#64 → rb114.x29 = rb0.sp - 96#64 →
      Reaches onExit (pl.atomAddr b17Win00c0.id + 0x54#64)
        (ctx ∗ regsOwn rb114 ∗ ptsTo sendPtr .discarded cmdSendBytes ∗
          StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          pu ((rb0.sp - 1264#64) + 0x1c8#64) 24 ∗
          p64 ((rb0.sp - 1264#64) + 0x320#64) 4#64 ∗ p64 ((rb0.sp - 1264#64) + 0x328#64) strBufPtr ∗
          p64 ((rb0.sp - 1264#64) + 0x330#64) 1#64 ∗
          p64x2 cstrBufPtr sendPtr (BitVec.ofNat 64 cmdSendBytes.length) ∗
          p64x2 strBufPtr sendPtr (BitVec.ofNat 64 cmdSendBytes.length) ∗
          pu (strBufPtr + 16#64) 16 ∗ pu (strBufPtr + 32#64) 32 ∗
          m.Block strBufPtr 64 ∗ m.Heap (pa1 - mallocPhysCost 64) (sa1 - mallocSlotsCost 64) ∗ rest) post) :
    Reaches onExit (pl.atomAddr b17Win00c0.id + 0#64)
      (ctx ∗ regsOwn rbc0 ∗ ptsTo sendPtr .discarded cmdSendBytes ∗
        StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        pu ((rb0.sp - 1264#64) + 0x1c8#64) 24 ∗
        pu ((rb0.sp - 1264#64) + 0x320#64) 8 ∗ pu ((rb0.sp - 1264#64) + 0x328#64) 8 ∗
        pu ((rb0.sp - 1264#64) + 0x330#64) 8 ∗
        p64x2 cstrBufPtr sendPtr (BitVec.ofNat 64 cmdSendBytes.length) ∗
        m.Heap pa1 sa1 ∗ rest) post := by
  set spF := rb0.sp - 1264#64; dsimp only [p64, p64x2, pu]
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  b17_regs rbc0,
    { rbc0 with
      sp := spF, x19 := cstrBufPtr, x22 := cstrBufPtr + 32#64,
      x23 := 2#64, x29 := rb0.sp - 96#64 }, [hsp h19 h22 h23 h29]
  have halloc_stk : m.mallocStackNeed ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  obtain ⟨h1c8_nz, h1c8_al, h1c8_bnd⟩ := spF1264_off_props 0x1c8 24 hspF_al hspF_ge hspF_bnd
  change spF + 0x1c8#64 ≠ 0#64 at h1c8_nz; change (spF + 0x1c8#64).toNat % 8 = 0 at h1c8_al
  change (spF + 0x1c8#64).toNat + 24 ≤ 2 ^ 64 at h1c8_bnd
  have hutf8_send : utf8Validate cmdSendBytes = none := utf8Validate_eq_none_of_ascii (by decide)
  have hcode' : (ctx ∗ ptsTo sendPtr .discarded cmdSendBytes) ⊢ CodeAtomLoaded b17Win00c0 pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  sym_steps 2
  have := hven 0x08
  sym_call (AbiCallOk.mono_ctx (sepConj_elim_left _ _) hfrom_utf8)
  rw [hutf8_send]; dsimp only [FromUtf8ResultOwn]
  have hp1d0 : ∀ (p : BitVec 64) (l : Nat),
      (ptsToU64 (spF + 0x1c8#64 + 8#64) .full p ∗ ptsToU64 (spF + 0x1c8#64 + 16#64) .full (BitVec.ofNat 64 l)) =
      p64x2 (spF + 0x1d0#64) p (BitVec.ofNat 64 l) := fun p l => by
    rw [show (spF + 0x1c8#64) + 8#64 = spF + 0x1d0#64 by bv_omega,
        show (spF + 0x1c8#64) + 16#64 = (spF + 0x1d0#64) + 8#64 by bv_omega,
        ← ptsTo_leBytes64_pair]
  rw [AtomSep.sepConj_assoc, hp1d0]; dsimp only [p64x2]; unfold ptsToU64
  sym_steps 2; sym_branch hbr_u0; sym_steps 1
  b17_forget [bupd_pts8 (spF + 0x1c8#64), bupd_pts16 (spF + 0x1d0#64)]
  b17_merge_uninit (spF + 0x1c8#64), 24, [8, 16]
  have := hven 0x1c
  sym_call (AbiCallOk.mono_ctx (sepConj_elim_left _ _) hno_shim)
  sym_steps 2
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 by decide,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 by decide]
  have := hven 0x28
  sym_call (AbiCallOk.mono_ctx (sepConj_elim_left _ _) halloc)
  set strBufPtr := rb_ret.x0
  sym_open_inv as ⟨hstr_nz, hstr_al, _, hstr_bnd⟩
  sym_branch hbr_oom2
  · exact absurd (beq_iff_eq.mp hbr_oom2) hstr_nz
  · b17_split_uninit strBufPtr, 64, [16, 16, 32]
    sym_steps 8; sym_branch hbr_eq1
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb114 hrb114 => ?_
    exact reaches_perm (hk rb114 strBufPtr hstr_nz hstr_al (by omega)
      (by rw [hrb114]) (by rw [hrb114]) (by rw [hrb114]) (by rw [hrb114]) (by rw [hrb114]))
      (by dsimp only [p64, p64x2, pu, spF]; sep_cancel)

private theorem bug17_main_parse_utf8_addr {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rbc0 : MachineRegs} {argv0Ptr sendPtr addrPtr cstrBufPtr : BitVec 64}
    {addrBs rName : List (BitVec 8)} {rDev : BitVec 8}
    {pa1 sa1 : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (haddr_len : addrBs.length ≤ 16384) (hargv_bnd : (argv0Ptr + 8#64).toNat + 16 ≤ 2 ^ 64)
    (hutf8_addr : utf8Validate addrBs = none)
    (hparse_addr : parseCliAddress uuidTryParse addrBs = some (rName, rDev))
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) [(sendPtr, cmdSendBytes), (addrPtr, addrBs)])
    (hphys : 2 * IO_STEP_PHYS ≤ pa1) (hslots : 2 * IO_STEP_SLOTS ≤ sa1)
    (hsp : rbc0.sp = rb0.sp - 1264#64) (h19 : rbc0.x19 = cstrBufPtr)
    (h22 : rbc0.x22 = cstrBufPtr + 32#64) (h23 : rbc0.x23 = 2#64) (h29 : rbc0.x29 = rb0.sp - 96#64)
    (hk : ∀ (rb540 : MachineRegs) (nameCap pa' sa' : Nat) (namePtr devWord : BitVec 64),
      pa1 - 2 * IO_STEP_PHYS ≤ pa' → sa1 - 2 * IO_STEP_SLOTS ≤ sa' →
      nameCap < 2 ^ 63 → devWord.truncate 8 = rDev →
      rb540.sp = rb0.sp - 1264#64 → rb540.x20 = BitVec.ofNat 64 rName.length →
      rb540.x23 = 0#64 → rb540.x24 = BitVec.ofNat 64 nameCap →
      rb540.x26 = namePtr → rb540.x29 = rb0.sp - 96#64 →
      Reaches onExit (b17MainPC + 0x540#64)
        (ctx ∗ regsOwn rb540 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          p64 (rb0.sp - 1264#64) 0#64 ∗ pu ((rb0.sp - 1264#64) + 0x08#64) 64 ∗
          Frame540 (rb0.sp - 1264#64) devWord ∗ pu ((rb0.sp - 1264#64) + 0x88#64) 320 ∗
          pu ((rb0.sp - 1264#64) + 0x320#64) 320 ∗ pu ((rb0.sp - 1264#64) + 0x460#64) 48 ∗
          VecHeapOwn m.Block nameCap namePtr rName ∗ m.Heap pa' sa' ∗ rest) post) :
    Reaches onExit (b17MainPC + 0xc0#64)
      (ctx ∗ regsOwn rbc0 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        FrameC0 (rb0.sp - 1264#64) cstrBufPtr sendPtr addrPtr addrBs.length ∗
        m.Heap pa1 sa1 ∗ rest) post := by
  have hmp64 : mallocPhysCost 64 ≤ IO_STEP_PHYS := mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; decide)
  have hms64 : mallocSlotsCost 64 ≤ IO_STEP_SLOTS := mallocSlotsCost_le_io_step 64
  have hsl0 := Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 0) (by simp) hargv_bnd)
  have hsl1 := Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 1) (by simp) hargv_bnd)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsl0 hsl1
  refine reaches_add_ro (Entails.trans hsl0 (sepConj_elim_left _ _))
    (Entails.trans hsl0 (sepConj_elim_right _ _)) fun ⟨hsend_nz, _, hsend_bnd⟩ => ?_
  refine reaches_add_ro (Entails.trans hsl1 (sepConj_elim_left _ _))
    (Entails.trans hsl1 (sepConj_elim_right _ _)) fun ⟨haddr_nz, _, haddr_bnd⟩ => ?_
  have htoS : (ctx ∗ ptsTo addrPtr .discarded addrBs ∗ ptsTo sendPtr .discarded cmdSendBytes) ⊢ ctx :=
    sepConj_elim_left _ _
  let pa2 := pa1 - mallocPhysCost 64; let sa2 := sa1 - mallocSlotsCost 64
  dsimp only [FrameC0]
  refine reaches_with_b17Sub b17Win00c0 0xc0 0 (Entails.trans htoS deps.codeMain) b17Win00c0_ok
    (by decide) (by sep_frame; exact Entails.rfl) fun hcode0 => ?_
  refine reaches_perm (bug17_main_parse_utf8_0c0_114_gen hcode0 (b17_veneer_none b17Win00c0 0xc0)
    (liftB17SymOk' b17Win00c0 0xc0 htoS (deps.runtime.from_utf8_ok sendPtr ((rb0.sp - 1264#64) + 0x1c8#64) .discarded cmdSendBytes deps.runtimeCtx))
    (liftB17SymOk' b17Win00c0 0xc0 htoS (deps.runtime.rust_no_alloc_shim_ok deps.runtimeCtx))
    (liftB17SymOk' b17Win00c0 0xc0 htoS (deps.runtime.rust_alloc_ok m pa1 sa1 deps.runtimeCtx deps.mallocCtx))
    hsp0_al hsp0_bnd hsend_nz hsend_bnd (pa1 := pa1) (sa1 := sa1) (by omega) (by omega)
    hsp h19 h22 h23 h29
    fun rb114 strBufPtr hstr_nz hstr_al hstr_bnd a0 a1 a2 a3 a4 => ?_) (by sep_frame; exact Entails.rfl)
  refine reaches_perm (bug17_main_parse_utf8_114_2d8_gen hcode0 (b17_veneer_none b17Win00c0 0xc0)
    (liftB17SymOk' b17Win00c0 0xc0 htoS (deps.runtime.from_utf8_ok addrPtr ((rb0.sp - 1264#64) + 0x1c8#64) .discarded addrBs deps.runtimeCtx))
    hsp0_al hsp0_bnd haddr_nz haddr_bnd hutf8_addr (rb114 := rb114) a0 a1 a2 a3 a4
    fun rb2d8 b0 b1 b2 b3 => ?_) (by sep_frame; exact Entails.rfl)
  b17_exit b17Win00c0, 0xc0, 0x2d8#64
  refine reaches_perm (bug17_main_parse_send_2d8_358 deps hsp0_al hsp0_bnd (rb2d8 := rb2d8) b0 b1 b2 b3
    fun rb358 u0 u1 u2 u3 => ?_) (by sep_frame; exact Entails.rfl)
  exact reaches_perm (bug17_main_parse_addr_358_540 deps hsp0_al hsp0_bnd haddr_len
    (Nat.le_of_lt haddr_bnd) hstr_nz hstr_al hstr_bnd
    hparse_addr (pa2 := pa2) (sa2 := sa2) (by dsimp [pa2]; omega) (by dsimp [sa2]; omega)
    (rb358 := rb358) u0 u1 u2 u3
    fun rb540 nameCap pa3 sa3 namePtr devWord hpa3 hsa3 hnc63 hdev_eq s0 s1 s2 s3 s4 s5 =>
      hk rb540 nameCap pa3 sa3 namePtr devWord (by dsimp [pa2] at hpa3; omega)
        (by dsimp [sa2] at hsa3; omega) hnc63 hdev_eq s0 s1 s2 s3 s4 s5)
    (by dsimp only [pa2, sa2]; sep_frame)

/-! ## 3. Stage 2 (`+0x540 .. +0x778`): `read_stdin`, `read_file("coins")`, & `Stores::open()` -/

private theorem bug17_main_read_stdin_coins {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb540 : MachineRegs} {namePtr devWord : BitVec 64} {nameCap pa1 sa1 : Nat}
    {rName stdinBs coinsBs : List (BitVec 8)}
    {entries : FsPath → Option FsEntry} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hstdin_le : stdinBs.length ≤ MAX_SEND_PLAINTEXT)
    (hcoins_file : entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coinsBs))
    (hcoins_anc : ancestorWalkErrno? { entries := entries } (cStringOfBytes coinsPathBytes) = none)
    (hcoins_le : coinsBs.length ≤ FILE_CAP) (hpa1 : 2 * IO_CALL_PHYS ≤ pa1) (hsa1 : 2 * IO_CALL_SLOTS ≤ sa1)
    (hsp540 : rb540.sp = rb0.sp - 1264#64) (h20_540 : rb540.x20 = BitVec.ofNat 64 rName.length)
    (h23_540 : rb540.x23 = 0#64) (h24_540 : rb540.x24 = BitVec.ofNat 64 nameCap)
    (h26_540 : rb540.x26 = namePtr) (h29_540 : rb540.x29 = rb0.sp - 96#64)
    (hk : ∀ (rb5a4 : MachineRegs) (inPtr cPtr : BitVec 64) (inCap cCap pa3 sa3 : Nat),
      pa1 - 2 * IO_CALL_PHYS ≤ pa3 → sa1 - 2 * IO_CALL_SLOTS ≤ sa3 →
      inCap ≤ STDIN_CAP → cCap ≤ FILE_CAP →
      rb5a4.sp = rb0.sp - 1264#64 → rb5a4.x20 = BitVec.ofNat 64 rName.length →
      rb5a4.x24 = BitVec.ofNat 64 nameCap → rb5a4.x25 = SEND_TAG →
      rb5a4.x26 = namePtr → rb5a4.x29 = rb0.sp - 96#64 →
      Reaches onExit (b17MainPC + 0x5a4#64)
        (ctx ∗ regsOwn rb5a4 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          FrameStdinSlots (rb0.sp - 1264#64) inPtr inCap stdinBs.length ∗
          p64 ((rb0.sp - 1264#64) + 0x50#64) devWord ∗
          p64 ((rb0.sp - 1264#64) + 0x68#64) SEND_TAG ∗ pu ((rb0.sp - 1264#64) + 0x70#64) 24 ∗
          p64x2 ((rb0.sp - 1264#64) + 0x1c8#64) (BitVec.ofNat 64 cCap) cPtr ∗
          p64 ((rb0.sp - 1264#64) + 0x1d8#64) (BitVec.ofNat 64 coinsBs.length) ∗
          pu ((rb0.sp - 1264#64) + 0x1e0#64) 320 ∗
          RustVecU8Buf m.Block inCap inPtr stdinBs ∗ RustVecU8Buf m.Block cCap cPtr coinsBs ∗
          openatCap ∗ fsEntries .full entries ∗ m.Heap pa3 sa3 ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x540#64)
      (ctx ∗ regsOwn rb540 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        Frame540 (rb0.sp - 1264#64) devWord ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ stdinStream stdinBs ∗ m.Heap pa1 sa1 ∗ rest) post := by
  set spF := rb0.sp - 1264#64; dsimp only [Frame540, p64, pu]
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  b17_regs rb540,
    { rb540 with
      sp := spF, x20 := BitVec.ofNat 64 rName.length, x23 := 0#64,
      x24 := BitVec.ofNat 64 nameCap, x26 := namePtr, x29 := rb0.sp - 96#64 },
    [hsp540 h20_540 h23_540 h24_540 h26_540 h29_540]
  b17_enter b17Win0540, 0x540, 0, deps.codeMain, b17Win0540_ok
  sym_steps 4
  rw [show (if SEND_TAG.msb = true then SEND_TAG ^^^ 0x8000000000000000#64 else 1#64) = 2#64 by decide]
  sym_steps 1; sym_branch hbr_hi; sym_steps 1
  obtain ⟨h70_nz, h70_al, h70_bnd⟩ := spF1264_off_props 0x70 24 hspF_al hspF_ge hspF_bnd
  change spF + 0x70#64 ≠ 0#64 at h70_nz; change (spF + 0x70#64).toNat % 8 = 0 at h70_al
  change (spF + 0x70#64).toNat + 24 ≤ 2 ^ 64 at h70_bnd
  have hstdin_stk : 4320 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤
      bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hpa1_call : IO_CALL_PHYS ≤ pa1 := by omega
  have hsa1_call : IO_CALL_SLOTS ≤ sa1 := by omega
  b17_call b17Win0540, 0x540, 0x38,
    read_stdin_sym_ok m (spF + 0x70#64) stdinBs pa1 sa1 b17IoPl deps.ioCtx deps.mallocCtx
  have hstdin_cap : stdinBs.length ≤ STDIN_CAP := by dsimp [STDIN_CAP, MAX_SEND_PLAINTEXT] at *; omega
  simp only [hstdin_cap, ↓reduceIte]
  sym_open_inv as ⟨inCap, inPtr, pa2, sa2, hinCap_le, hpa2, hsa2⟩
  unfold ptsToU64 at *
  b17_join_pair (spF + 0x70#64), (BitVec.ofNat 64 inCap), inPtr
  b17_split_uninit (spF + 0x1c8#64), 344, [24, 320]
  sym_steps 9
  have hro97 := rodata_extract l97A coinsPathBytes
    (Entails.trans deps.mainDataCtx (by unfold CliMainDataCtx CliMainDataCtxPart2; sep_cancel))
  refine b17_add_ro hro97.1 hro97.2 (by sep_frame; exact Entails.rfl) fun h97_bnd => ?_
  rw [show (0x204d38#64 : BitVec 64) = bug17Pl.atomAddr l97A.id by decide,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 5#64) = 5#64 by decide]
  generalize bug17Pl.atomAddr l97A.id = p97 at h97_bnd ⊢
  obtain ⟨h1c8_nz, h1c8_al, h1c8_bnd⟩ := spF1264_off_props 0x1c8 24 hspF_al hspF_ge hspF_bnd
  change spF + 0x1c8#64 ≠ 0#64 at h1c8_nz; change (spF + 0x1c8#64).toNat % 8 = 0 at h1c8_al
  change (spF + 0x1c8#64).toNat + 24 ≤ 2 ^ 64 at h1c8_bnd
  have hrf_stk : 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤
      bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hpa2_call : IO_CALL_PHYS ≤ pa2 := by omega
  have hsa2_call : IO_CALL_SLOTS ≤ sa2 := by omega
  have h97_valid : ValidRelFilePath (cStringOfBytes coinsPathBytes) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h97_nnul : 0#8 ∉ coinsPathBytes := by decide
  refine reaches_ent1 (openatCap_intro []) (by sep_frame; exact Entails.rfl) ?_
  b17_call b17Win0540, 0x540, 0x60,
    read_file_existing_sym_ok m (spF + 0x1c8#64) p97 .full .discarded
      entries coinsPathBytes coinsBs pa2 sa2 b17IoPl deps.ioCtx deps.mallocCtx
  simp only [hcoins_le, ↓reduceIte]
  sym_open_inv as ⟨cCap, cPtr, pa3, sa3, hcCap_le, hpa3, hsa3⟩
  b17_exit b17Win0540, 0x540, 0x5a4#64
  rw [← ptsToU64_pair_eq (spF + 0x58#64), show (spF + 0x58#64) + 8#64 = spF + 0x60#64 by rw [BitVec.add_assoc]; rfl]
  unfold ptsToU64 at *
  b17_join_pair (spF + 0x1c8#64), (BitVec.ofNat 64 cCap), cPtr
  b17_forget [bupd_pts16 (spF + 0x70#64), bupd_pts8 (spF + 0x80#64)]
  b17_merge_uninit (spF + 0x70#64), 24, [16, 8]
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb5a4 hrb5a4 => ?_
  exact reaches_perm (hk rb5a4 inPtr cPtr inCap cCap pa3 sa3 (by omega) (by omega) hinCap_le hcCap_le
    (by rw [hrb5a4]) (by rw [hrb5a4]) (by rw [hrb5a4]) (by rw [hrb5a4])
    (by rw [hrb5a4]) (by rw [hrb5a4])) (by dsimp only [FrameStdinSlots, p64, p64x2, pu, spF]; sep_cancel)

private theorem bug17_main_coins_check_64c {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb5a4 : MachineRegs} {inPtr cPtr namePtr next0 : BitVec 64}
    {inCap cCap nameCap left0 : Nat} {rName stdinBs coinsBs : List (BitVec 8)}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hstdin_le : stdinBs.length ≤ MAX_SEND_PLAINTEXT)
    (hinCap_le : inCap ≤ STDIN_CAP) (hcCap_le : cCap ≤ FILE_CAP)
    (hsp5a4 : rb5a4.sp = rb0.sp - 1264#64) (h20_5a4 : rb5a4.x20 = BitVec.ofNat 64 rName.length)
    (h24_5a4 : rb5a4.x24 = BitVec.ofNat 64 nameCap) (h25_5a4 : rb5a4.x25 = SEND_TAG)
    (h26_5a4 : rb5a4.x26 = namePtr) (h29_5a4 : rb5a4.x29 = rb0.sp - 96#64)
    (hk : ∀ rb64c : MachineRegs,
      rb64c.sp = rb0.sp - 1264#64 → rb64c.x20 = BitVec.ofNat 64 rName.length →
      rb64c.x24 = BitVec.ofNat 64 nameCap → rb64c.x25 = SEND_TAG →
      rb64c.x26 = namePtr → rb64c.x29 = rb0.sp - 96#64 →
      Reaches onExit (b17MainPC + 0x64c#64)
        (ctx ∗ regsOwn rb64c ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          FrameStdinSlots (rb0.sp - 1264#64) inPtr inCap stdinBs.length ∗
          pu ((rb0.sp - 1264#64) + 0x1c8#64) 344 ∗
          CoinsState bug17Pl .discarded cPtr coinsBs ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x5a4#64)
      (ctx ∗ regsOwn rb5a4 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        FrameStdinSlots (rb0.sp - 1264#64) inPtr inCap stdinBs.length ∗
        p64x2 ((rb0.sp - 1264#64) + 0x1c8#64) (BitVec.ofNat 64 cCap) cPtr ∗
        p64 ((rb0.sp - 1264#64) + 0x1d8#64) (BitVec.ofNat 64 coinsBs.length) ∗
        pu ((rb0.sp - 1264#64) + 0x1e0#64) 320 ∗
        CoinsGlobalsOwn bug17Pl next0 left0 ∗ RustVecU8Buf m.Block cCap cPtr coinsBs ∗ rest) post := by
  set spF := rb0.sp - 1264#64; dsimp only [FrameStdinSlots, p64, p64x2, pu]
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  b17_regs rb5a4,
    { rb5a4 with
      sp := spF, x20 := BitVec.ofNat 64 rName.length,
      x24 := BitVec.ofNat 64 nameCap, x25 := SEND_TAG, x26 := namePtr, x29 := rb0.sp - 96#64 },
    [hsp5a4 h20_5a4 h24_5a4 h25_5a4 h26_5a4 h29_5a4]
  b17_enter b17Win05a4, 0x5a4, 0, deps.codeMain, b17Win05a4_ok
  sym_steps 3; sym_branch hbr_c_err
  · exact absurd (beq_iff_eq.mp hbr_c_err) (ofNat_add_one_ne_zero (by dsimp [FILE_CAP] at hcCap_le; omega))
  · sym_steps 1; sym_branch hbr_in_err
    · exact absurd (beq_iff_eq.mp hbr_in_err) (ofNat_add_one_ne_zero (by dsimp [STDIN_CAP] at hinCap_le; omega))
    · let pl5a4 := shiftAtomPl bug17Pl bug17MainAtom.id b17Win05a4.id 0x5a4
      have hnext_eq : pl5a4.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0AtomId =
          bug17Pl.atomAddr nextGlobalAtom.id := by decide
      have hleft_eq : pl5a4.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0AtomId =
          bug17Pl.atomAddr leftGlobalAtom.id := by decide
      have hnext_al : (pl5a4.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0AtomId).toNat % 8 = 0 ∧
          (pl5a4.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0AtomId).toNat + 8 ≤ 2 ^ 64 := by decide
      have hleft_al : (pl5a4.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0AtomId).toNat % 8 = 0 ∧
          (pl5a4.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0AtomId).toNat + 8 ≤ 2 ^ 64 := by decide
      unfold CoinsGlobalsOwn ptsToU64; rw [← hnext_eq, ← hleft_eq]
      sym_steps 8; sym_branch hbr_ne_send; sym_steps 4; sym_branch hbr_over1m
      · b17_exit b17Win05a4, 0x5a4, 0x64c#64
        rw [hnext_eq, hleft_eq]
        have hcoins_inst :
            (p64 (bug17Pl.atomAddr nextGlobalAtom.id) cPtr ∗
              p64 (bug17Pl.atomAddr leftGlobalAtom.id) (BitVec.ofNat 64 coinsBs.length) ∗
              RustVecU8Buf m.Block cCap cPtr coinsBs) ⊢ |==> CoinsState bug17Pl .discarded cPtr coinsBs := by
          have h := rustVecU8Buf_leak_persist bug17Pl m.Block (cap := cCap) (ptr := cPtr) (bs := coinsBs)
            (by dsimp [FILE_CAP] at hcCap_le; omega)
          unfold CoinsGlobalsOwn ptsToU64 at h; exact Entails.trans (by sep_perm) h
        refine reaches_bupd_focus hcoins_inst (by sep_frame; exact Entails.rfl) Entails.rfl ?_
        b17_forget [bupd_pts16 (spF + 0x1c8#64), bupd_pts8 (spF + 0x1d8#64)]
        b17_merge_uninit (spF + 0x1c8#64), 344, [16, 8, 320]
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb64c hrb64c => ?_
        exact reaches_perm (hk rb64c (by rw [hrb64c]) (by rw [hrb64c]) (by rw [hrb64c])
          (by rw [hrb64c]) (by rw [hrb64c]) (by rw [hrb64c])) (by dsimp only [FrameStdinSlots, p64, pu, spF]; sep_perm)
      · exfalso; simp only [decide_eq_false_iff_not, BitVec.le_def] at hbr_over1m
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MAX_SEND_PLAINTEXT] at *; omega)] at hbr_over1m
        exact hbr_over1m (Nat.le_trans hstdin_le (by decide))

private theorem bug17_open_stores_64c_6d0 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {rb : MachineRegs} {spF inPtr namePtr devWord : BitVec 64}
    {rNameLen : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl)
    (hmd1 : ctx ⊢ CliMainDataCtxPart1 bug17Pl) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (h20 : rb.x20 = BitVec.ofNat 64 rNameLen) (h26 : rb.x26 = namePtr)
    (hk : ∀ rb6d0 : MachineRegs,
      rb6d0.sp = spF → rb6d0.x3 = inPtr → rb6d0.x8 = 8#64 →
      rb6d0.x9 = (bug17Pl.atomAddr cst16_off80Atom.id &&& ~~~0xfff#64) →
      rb6d0.x10 = (bug17Pl.atomAddr cst16_off90Atom.id &&& ~~~0xfff#64) →
      rb6d0.x20 = spF + 0x320#64 → rb6d0.x24 = rb.x24 → rb6d0.x25 = rb.x25 →
      rb6d0.x27 = rb.x27 → rb6d0.x29 = rb.x29 →
      Reaches onExit (b17MainPC + 0x6d0#64)
        (ctx ∗ regsOwn rb6d0 ∗ p64x2 (spF + 0x50#64) devWord inPtr ∗
          p64x2 (spF + 0x98#64) namePtr (BitVec.ofNat 64 rNameLen) ∗
          p64x2 (spF + 0xa8#64) devWord rb.x22 ∗ p64 (spF + 0x338#64) 1#64 ∗
          p64 (spF + 0x360#64) 0x2047b8#64 ∗ ptsTo (spF + 0x368#64) .full cst16_off40Atom.bytes ∗
          p64 (spF + 0x388#64) 0x20475b#64 ∗ ptsTo (spF + 0x390#64) .full cst16_off50Atom.bytes ∗
          p64 (spF + 0x3b0#64) 0x20477b#64 ∗ ptsTo (spF + 0x3b8#64) .full cst16_off60Atom.bytes ∗
          p64 (spF + 0x3d8#64) 0x204792#64 ∗ ptsTo (spF + 0x3e0#64) .full cst16_off70Atom.bytes ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x64c#64)
      (ctx ∗ regsOwn rb ∗ p64x2 (spF + 0x50#64) devWord inPtr ∗
        pu (spF + 0x98#64) 16 ∗ pu (spF + 0xa8#64) 16 ∗ pu (spF + 0x338#64) 8 ∗
        pu (spF + 0x360#64) 8 ∗ pu (spF + 0x368#64) 16 ∗ pu (spF + 0x388#64) 8 ∗
        pu (spF + 0x390#64) 16 ∗ pu (spF + 0x3b0#64) 8 ∗ pu (spF + 0x3b8#64) 16 ∗
        pu (spF + 0x3d8#64) 8 ∗ pu (spF + 0x3e0#64) 16 ∗ rest) post := by
  have hc40 := rodata_cst16 cst16_off40Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc50 := rodata_cst16 cst16_off50Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc60 := rodata_cst16 cst16_off60Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc70 := rodata_cst16 cst16_off70Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  dsimp only [p64, p64x2, p128, p128x2, pu]
  b17_regs rb, { rb with sp := spF, x20 := BitVec.ofNat 64 rNameLen, x26 := namePtr }, [hsp h20 h26]
  b17_enter b17Win064c, 0x64c, 0, hcode, b17Win064c_ok
  refine b17_add_ro (ctx_pure_and hc40.1 (ctx_pure_and hc50.1 (ctx_pure_and hc60.1 hc70.1)))
    (ctx_dup hc40.2 (ctx_dup hc50.2 (ctx_dup hc60.2 hc70.2))) (by sep_frame; exact Entails.rfl)
    fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => ?_
  let pl6 := shiftAtomPl bug17Pl bug17MainAtom.id b17Win064c.id 0x64c
  rw [show bug17Pl.atomAddr cst16_off40Atom.id = pl6.atomAddr cst16_off40AtomId by decide,
      show bug17Pl.atomAddr cst16_off50Atom.id = pl6.atomAddr cst16_off50AtomId by decide,
      show bug17Pl.atomAddr cst16_off60Atom.id = pl6.atomAddr cst16_off60AtomId by decide,
      show bug17Pl.atomAddr cst16_off70Atom.id = pl6.atomAddr cst16_off70AtomId by decide]
  sym_steps 33; b17_exit b17Win064c, 0x64c, 0x6d0#64
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 by decide,
      show AtomSep.Pure.readSlice cst16_off40Atom.bytes 0 16 = cst16_off40Atom.bytes by decide,
      show AtomSep.Pure.readSlice cst16_off50Atom.bytes 0 16 = cst16_off50Atom.bytes by decide,
      show AtomSep.Pure.readSlice cst16_off60Atom.bytes 0 16 = cst16_off60Atom.bytes by decide,
      show AtomSep.Pure.readSlice cst16_off70Atom.bytes 0 16 = cst16_off70Atom.bytes by decide]
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb6d0 hrb6d0 => ?_
  exact reaches_perm (hk rb6d0 (by rw [hrb6d0]) (by rw [hrb6d0]) (by rw [hrb6d0]; dsimp only; decide)
    (by rw [hrb6d0]; dsimp only; decide) (by rw [hrb6d0]; dsimp only; decide) (by rw [hrb6d0])
    (by rw [hrb6d0]) (by rw [hrb6d0]) (by rw [hrb6d0]) (by rw [hrb6d0])) (by sep_cancel)

private theorem bug17_open_stores_700_778 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {rb : MachineRegs} {spF : BitVec 64}
    {nameCap : Nat} {v0 : BitVec 128} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (h8 : rb.x8 = 8#64) (h9 : rb.x9 = bug17Pl.atomAddr cst8Atom.id)
    (h24 : rb.x24 = BitVec.ofNat 64 nameCap) (h25 : rb.x25 = SEND_TAG) (hv0 : rb.simd.v0 = v0)
    (hk : ∀ rb778 : MachineRegs,
      rb778.sp = spF → rb778.x0 = rb.x0 → rb778.x1 = spF + 0x88#64 → rb778.x2 = spF + 0x320#64 →
      rb778.x3 = rb.x3 → rb778.x4 = rb.x4 → rb778.x20 = rb.x20 → rb778.x22 = spF + 0x320#64 →
      rb778.x23 = spF + 0x88#64 → rb778.x25 = SEND_TAG → rb778.x29 = rb.x29 →
      Reaches onExit (b17MainPC + 0x778#64)
        (ctx ∗ regsOwn rb778 ∗ p64x2 (spF + 0x88#64) SEND_TAG (BitVec.ofNat 64 nameCap) ∗
          p64 (spF + 0xb8#64) rb.x27 ∗ p64 (spF + 0x320#64) 0#64 ∗ p64 (spF + 0x330#64) 0#64 ∗
          p64 (spF + 0x340#64) 0#64 ∗ p64 (spF + 0x348#64) 0#64 ∗ p64 (spF + 0x358#64) 0#64 ∗
          p64 (spF + 0x378#64) 8#64 ∗ p64 (spF + 0x380#64) 0#64 ∗ p64 (spF + 0x3a0#64) 8#64 ∗
          p64 (spF + 0x3a8#64) 0#64 ∗ p64 (spF + 0x3c8#64) 8#64 ∗ p64 (spF + 0x3d0#64) 0#64 ∗
          p64 (spF + 0x3f0#64) 8#64 ∗ p64 (spF + 0x3f8#64) 0#64 ∗ p64 (spF + 0x418#64) 8#64 ∗
          p64 (spF + 0x420#64) 0#64 ∗ p64 (spF + 0x428#64) 0x204938#64 ∗ p128 (spF + 0x430#64) v0 ∗
          p64 (spF + 0x440#64) 8#64 ∗ p64 (spF + 0x448#64) 0#64 ∗ p64 (spF + 0x450#64) 0x204980#64 ∗
          p64 (spF + 0x458#64) 6#64 ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x700#64)
      (ctx ∗ regsOwn rb ∗ pu (spF + 0x88#64) 16 ∗ pu (spF + 0xb8#64) 8 ∗
        pu (spF + 0x320#64) 8 ∗ pu (spF + 0x330#64) 8 ∗ pu (spF + 0x340#64) 16 ∗
        pu (spF + 0x358#64) 8 ∗ pu (spF + 0x378#64) 16 ∗ pu (spF + 0x3a0#64) 16 ∗
        pu (spF + 0x3c8#64) 16 ∗ pu (spF + 0x3f0#64) 16 ∗ pu (spF + 0x418#64) 72 ∗ rest) post := by
  dsimp only [p64, p64x2, p128, p128x2, pu]
  let rb_in : MachineRegs :=
    { rb with sp := spF, x8 := 8#64, x9 := bug17Pl.atomAddr cst8Atom.id,
              x24 := BitVec.ofNat 64 nameCap, x25 := SEND_TAG, simd := { rb.simd with v0 := v0 } }
  have hrb_eq : rb = rb_in := by
    cases rb; rename_i simd; cases simd; dsimp only [rb_in] at hsp h8 h9 h24 h25 hv0 ⊢
    subst hsp h8 h9 h24 h25 hv0; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  b17_split_uninit (spF + 0x340#64), 16, [8, 8]; b17_split_uninit (spF + 0x378#64), 16, [8, 8]
  b17_split_uninit (spF + 0x3a0#64), 16, [8, 8]; b17_split_uninit (spF + 0x3c8#64), 16, [8, 8]
  b17_split_uninit (spF + 0x3f0#64), 16, [8, 8]
  b17_split_uninit (spF + 0x418#64), 72, [8, 8, 8, 16, 8, 8, 8, 8]
  b17_enter b17Win064c, 0x64c, 0xb4, hcode, b17Win064c_ok
  sym_steps 30; b17_exit b17Win064c, 0x64c, 0x778#64
  rw [show bug17Pl.atomAddr cst8Atom.id = 0x204938#64 by decide,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 6#64) = 6#64 by decide]
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb778 hrb778 => ?_
  exact reaches_perm (hk rb778 (by rw [hrb778]) (by rw [hrb778]) (by rw [hrb778]) (by rw [hrb778])
    (by rw [hrb778]) (by rw [hrb778]) (by rw [hrb778]) (by rw [hrb778]) (by rw [hrb778])
    (by rw [hrb778]) (by rw [hrb778])) (by sep_perm)

private theorem bug17_main_open_stores_64c {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {inPtr namePtr devWord : BitVec 64}
    {inCap nameCap : Nat} {rName stdinBs : List (BitVec 8)} {rDev : BitVec 8}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hdev : devWord.truncate 8 = rDev)
    (hsp : rb.sp = rb0.sp - 1264#64) (h20 : rb.x20 = BitVec.ofNat 64 rName.length)
    (h24 : rb.x24 = BitVec.ofNat 64 nameCap) (h25 : rb.x25 = SEND_TAG)
    (h26 : rb.x26 = namePtr) (h29 : rb.x29 = rb0.sp - 96#64)
    (hk : ∀ rb778 : MachineRegs,
      rb778.sp = rb0.sp - 1264#64 → rb778.x0 = (rb0.sp - 1264#64) + 0x1c8#64 →
      rb778.x1 = (rb0.sp - 1264#64) + 0x88#64 → rb778.x2 = (rb0.sp - 1264#64) + 0x320#64 →
      rb778.x3 = inPtr → rb778.x4 = BitVec.ofNat 64 stdinBs.length →
      rb778.x20 = (rb0.sp - 1264#64) + 0x320#64 → rb778.x22 = (rb0.sp - 1264#64) + 0x320#64 →
      rb778.x23 = (rb0.sp - 1264#64) + 0x88#64 → rb778.x25 = SEND_TAG → rb778.x29 = rb0.sp - 96#64 →
      Reaches onExit (b17MainPC + 0x778#64)
        (ctx ∗ regsOwn rb778 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          FrameStdinSlots (rb0.sp - 1264#64) inPtr inCap stdinBs.length ∗
          p64 ((rb0.sp - 1264#64) + 0x50#64) devWord ∗
          CliCallOwn m.Block ((rb0.sp - 1264#64) + 0x88#64) .full (.send rName rDev) ∗
          pu ((rb0.sp - 1264#64) + 0xc0#64) 264 ∗
          StoresOwn bug17Pl m.Block ((rb0.sp - 1264#64) + 0x320#64) .full {} ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x64c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        FrameStdinSlots (rb0.sp - 1264#64) inPtr inCap stdinBs.length ∗
        p64 ((rb0.sp - 1264#64) + 0x50#64) devWord ∗
        pu ((rb0.sp - 1264#64) + 0x88#64) 320 ∗ pu ((rb0.sp - 1264#64) + 0x320#64) 320 ∗
        VecHeapOwn m.Block nameCap namePtr rName ∗ rest) post := by
  set spF := rb0.sp - 1264#64; dsimp only [FrameStdinSlots, p64, pu]
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have hmd1 : ctx ⊢ CliMainDataCtxPart1 bug17Pl :=
    Entails.trans deps.mainDataCtx (by unfold CliMainDataCtx; sep_cancel)
  have hc80 := rodata_cst16 cst16_off80Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc90 := rodata_cst16 cst16_off90Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hp50 : (p64 (spF + 0x50#64) devWord ∗ p64 (spF + 0x58#64) inPtr) = p64x2 (spF + 0x50#64) devWord inPtr := by
    rw [show spF + 0x58#64 = (spF + 0x50#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact ptsToU64_pair_eq (spF + 0x50#64) devWord inPtr
  sep_rw [Entails.of_eq hp50]
  b17_split_uninit (spF + 0x88#64), 320, [16, 16, 16, 8, 264]
  b17_split_uninit (spF + 0x320#64), 320, [8, 8, 8, 8, 16, 8, 8, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 72]
  refine reaches_perm (bug17_open_stores_64c_6d0 deps.codeMain hmd1 hspF_al (rb := rb)
    (inPtr := inPtr) (namePtr := namePtr) (devWord := devWord) (rNameLen := rName.length) hsp h20 h26
    fun rb6d0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 => ?_) (by dsimp only [p64, p64x2, pu]; sep_frame; exact Entails.rfl)
  dsimp only [p64, p64x2, p128, p128x2, pu]
  b17_regs rb6d0,
    { rb6d0 with
      sp := spF, x8 := 8#64,
      x9 := (bug17Pl.atomAddr cst16_off80Atom.id &&& ~~~0xfff#64),
      x10 := (bug17Pl.atomAddr cst16_off90Atom.id &&& ~~~0xfff#64), x20 := spF + 0x320#64 },
    [s0 s2 s3 s4 s5]
  b17_enter b17Win064c, 0x64c, 0x84, deps.codeMain, b17Win064c_ok
  refine b17_add_ro (ctx_pure_and hc80.1 hc90.1) (ctx_dup hc80.2 hc90.2) (by sep_frame; exact Entails.rfl)
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => ?_
  let pl6 := shiftAtomPl bug17Pl bug17MainAtom.id b17Win064c.id 0x64c
  rw [show bug17Pl.atomAddr cst16_off80Atom.id = pl6.atomAddr cst16_off80AtomId by decide,
      show bug17Pl.atomAddr cst16_off90Atom.id = pl6.atomAddr cst16_off90AtomId by decide]
  sym_steps 10; b17_exit b17Win064c, 0x64c, 0x700#64
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb700 hrb700 => ?_
  have h9_700 : rb700.x9 = bug17Pl.atomAddr cst8Atom.id := by rw [hrb700]; dsimp only; decide
  refine reaches_perm (bug17_open_stores_700_778 deps.codeMain hspF_al (rb := rb700)
    (v0 := rb700.simd.v0) (by rw [hrb700]) (by rw [hrb700]) h9_700 (by rw [hrb700, s6, h24])
    (by rw [hrb700, s7, h25]) rfl
    fun rb778 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 => ?_) (by dsimp only [p64, p64x2, p128, pu]; sep_frame; exact Entails.rfl)
  have hcall56 : (spF + 0x88#64).toNat + 56 ≤ 2 ^ 64 := (spF1264_off_props 0x88 56 hspF_al hspF_ge hspF_bnd).2.2
  have hst320 : (spF + 0x320#64).toNat + 320 ≤ 2 ^ 64 := (spF1264_off_props 0x320 320 hspF_al hspF_ge hspF_bnd).2.2
  have hpack := pack_empty_stores_at_320 m.Block hst320
  rw [show bug17Pl.atomAddr l51A.id = 0x2047b8#64 by decide,
      show bug17Pl.atomAddr l46A.id = 0x20475b#64 by decide,
      show bug17Pl.atomAddr l48A.id = 0x20477b#64 by decide,
      show bug17Pl.atomAddr l49A.id = 0x204792#64 by decide,
      show bug17Pl.atomAddr l47A.id = 0x20476a#64 by decide,
      show bug17Pl.atomAddr cst8Atom.id = 0x204938#64 by decide,
      show bug17Pl.atomAddr l53A.id = 0x204980#64 by decide] at hpack
  rw [hrb700] at r1 r4 r5 r6 r10 ⊢
  rw [show AtomSep.Pure.readSlice cst16_off80Atom.bytes 0 16 = cst16_off80Atom.bytes by decide,
      show AtomSep.Pure.readSlice cst16_off90Atom.bytes 0 16 = cst16_off90Atom.bytes by decide]
  refine reaches_ent1 (pack_send_callOwn_at_88 m.Block hcall56 hdev) (by dsimp only [p64, p64x2, p128, pu]; sep_frame; exact Entails.rfl) ?_
  refine reaches_ent1 hpack (by dsimp only [p64, p64x2, p128, pu]; simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_
  exact reaches_perm (hk rb778 r0 r1 r2 r3 (by rw [r4, s1]) r5 r6 r7 r8 r9 (by rw [r10, s9, h29]))
    (by dsimp only [FrameStdinSlots, p64, p64x2, pu, spF] at hp50 ⊢; rw [← hp50]; sep_cancel)

/-! ## 4. Stage 3 (`+0x778 .. +0x888`): `bl run`, `Stores` + `out` Shuffle, Second `memcpy` -/

private theorem bug17_shuffle_7a0_810 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {rb : MachineRegs} {spF : BitVec 64} {s : StoresSimd}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (h20 : rb.x20 = spF + 0x320#64) (h24 : rb.x24 = spF + 0x88#64)
    (hk : ∀ rb810 : MachineRegs,
      rb810.sp = spF → rb810.x1 = spF + 0x320#64 → rb810.x2 = 320#64 →
      rb810.x8 = s.d4.c → rb810.x9 = s.d0.c → rb810.x10 = s.d5.c → rb810.x11 = s.d7.c →
      rb810.x20 = spF + 0x320#64 → rb810.x21 = rb.x21 → rb810.x22 = rb.x22 →
      rb810.x23 = rb.x23 → rb810.x24 = spF + 0x88#64 → rb810.x25 = rb.x25 → rb810.x29 = rb.x29 →
      Reaches onExit (b17MainPC + 0x810#64)
        (ctx ∗ regsOwn rb810 ∗ p128 (spF + 0x348#64) s.d1.a ∗ p128 (spF + 0x358#64) s.d1.b ∗
          p64 (spF + 0x368#64) s.d1.c ∗ p128x2 (spF + 0x370#64) s.d2.a s.d2.b ∗
          p64 (spF + 0x390#64) s.d2.c ∗ p128 (spF + 0x398#64) s.d3.a ∗
          p128 (spF + 0x3a8#64) s.d3.b ∗ p64 (spF + 0x3b8#64) s.d3.c ∗
          p128x2 (spF + 0x3c0#64) s.d4.a s.d4.b ∗ p128 (spF + 0x3e8#64) s.d5.a ∗
          p128 (spF + 0x3f8#64) s.d5.b ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x7a0#64)
      (ctx ∗ regsOwn rb ∗ p64 (spF + 0xa8#64) s.d0.c ∗ p128x2 (spF + 0xb0#64) s.d1.a s.d1.b ∗
        p64 (spF + 0xd0#64) s.d1.c ∗ p128 (spF + 0xd8#64) s.d2.a ∗ p128 (spF + 0xe8#64) s.d2.b ∗
        p64 (spF + 0xf8#64) s.d2.c ∗ p128 (spF + 0x100#64) s.d3.a ∗ p128 (spF + 0x110#64) s.d3.b ∗
        p64 (spF + 0x120#64) s.d3.c ∗ p128x2 (spF + 0x128#64) s.d4.a s.d4.b ∗
        p64 (spF + 0x148#64) s.d4.c ∗ p128 (spF + 0x150#64) s.d5.a ∗ p128 (spF + 0x160#64) s.d5.b ∗
        p64 (spF + 0x170#64) s.d5.c ∗ p64 (spF + 0x1c0#64) s.d7.c ∗
        pu (spF + 0x348#64) 16 ∗ pu (spF + 0x358#64) 16 ∗ pu (spF + 0x368#64) 8 ∗
        pu (spF + 0x370#64) 32 ∗ pu (spF + 0x390#64) 8 ∗ pu (spF + 0x398#64) 16 ∗
        pu (spF + 0x3a8#64) 16 ∗ pu (spF + 0x3b8#64) 8 ∗ pu (spF + 0x3c0#64) 32 ∗
        pu (spF + 0x3e8#64) 16 ∗ pu (spF + 0x3f8#64) 16 ∗ rest) post := by
  dsimp only [p64, p64x2, p128, p128x2, pu]
  b17_regs rb, { rb with sp := spF, x20 := spF + 0x320#64, x24 := spF + 0x88#64 }, [hsp h20 h24]
  b17_enter b17Win0778, 0x778, 0x28, hcode, b17Win0778_ok
  sym_steps 28; b17_exit b17Win0778, 0x778, 0x810#64
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb810 hrb810 => ?_
  exact reaches_perm (hk rb810 (by rw [hrb810]) (by rw [hrb810]) (by rw [hrb810]; dsimp only; decide)
    (by rw [hrb810]) (by rw [hrb810]) (by rw [hrb810]) (by rw [hrb810]) (by rw [hrb810])
    (by rw [hrb810]) (by rw [hrb810]) (by rw [hrb810]) (by rw [hrb810]) (by rw [hrb810])
    (by rw [hrb810])) (by sep_cancel)

private theorem bug17_shuffle_810_874 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {rb : MachineRegs} {spF outPtr : BitVec 64}
    {outCap outLen : Nat} {s : StoresSimd} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (h1 : rb.x1 = spF + 0x320#64) (h2 : rb.x2 = 320#64)
    (h8 : rb.x8 = s.d4.c) (h9 : rb.x9 = s.d0.c) (h10 : rb.x10 = s.d5.c) (h11 : rb.x11 = s.d7.c)
    (h21 : rb.x21 = spF + 0x1c8#64) (h22 : rb.x22 = spF + 0x320#64)
    (h23 : rb.x23 = spF + 0x88#64) (h24 : rb.x24 = spF + 0x88#64)
    (hk : ∀ rb874 : MachineRegs,
      rb874.sp = spF → rb874.x0 = spF + 0x1d8#64 → rb874.x1 = spF + 0x320#64 → rb874.x2 = 320#64 →
      rb874.x23 = spF + 0x1d8#64 → rb874.x25 = rb.x25 → rb874.x29 = rb.x29 →
      Reaches onExit (b17MainPC + 0x874#64)
        (ctx ∗ regsOwn rb874 ∗ p64 spF (BitVec.ofNat 64 outLen) ∗
          p64x2 (spF + 0x08#64) (BitVec.ofNat 64 outCap) outPtr ∗ p64 (spF + 0x1d0#64) 8#64 ∗
          p64 (spF + 0x308#64) (BitVec.ofNat 64 outCap) ∗ p64 (spF + 0x310#64) outPtr ∗
          p128x2 (spF + 0x320#64) s.d0.a s.d0.b ∗ p64 (spF + 0x340#64) s.d0.c ∗
          p64 (spF + 0x3e0#64) s.d4.c ∗ p64 (spF + 0x408#64) s.d5.c ∗
          p128 (spF + 0x410#64) s.d6.a ∗ p128 (spF + 0x420#64) s.d6.b ∗ p64 (spF + 0x430#64) s.d6.c ∗
          p128x2 (spF + 0x438#64) s.d7.a s.d7.b ∗ p64 (spF + 0x458#64) s.d7.c ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x810#64)
      (ctx ∗ regsOwn rb ∗ p64 spF 0#64 ∗ pu (spF + 0x08#64) 16 ∗ pu (spF + 0x1d0#64) 8 ∗
        p128 (spF + 0x88#64) s.d0.a ∗ p128 (spF + 0x98#64) s.d0.b ∗
        p128x2 (spF + 0x178#64) s.d6.a s.d6.b ∗ p64 (spF + 0x198#64) s.d6.c ∗
        p128x2 (spF + 0x1a0#64) s.d7.a s.d7.b ∗
        p64 (spF + 0x308#64) (BitVec.ofNat 64 outCap) ∗ p64 (spF + 0x310#64) outPtr ∗
        p64 (spF + 0x318#64) (BitVec.ofNat 64 outLen) ∗
        pu (spF + 0x320#64) 32 ∗ pu (spF + 0x340#64) 8 ∗ pu (spF + 0x3e0#64) 8 ∗
        pu (spF + 0x408#64) 8 ∗ pu (spF + 0x410#64) 16 ∗ pu (spF + 0x420#64) 16 ∗
        pu (spF + 0x430#64) 8 ∗ pu (spF + 0x438#64) 32 ∗ pu (spF + 0x458#64) 8 ∗ rest) post := by
  dsimp only [p64, p64x2, p128, p128x2, pu]
  b17_regs rb,
    { rb with
      sp := spF, x1 := spF + 0x320#64, x2 := 320#64, x8 := s.d4.c,
      x9 := s.d0.c, x10 := s.d5.c, x11 := s.d7.c, x21 := spF + 0x1c8#64,
      x22 := spF + 0x320#64, x23 := spF + 0x88#64, x24 := spF + 0x88#64 },
    [hsp h1 h2 h8 h9 h10 h11 h21 h22 h23 h24]
  b17_enter b17Win0778, 0x778, 0x98, hcode, b17Win0778_ok
  sym_steps 25; b17_exit b17Win0778, 0x778, 0x874#64
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 by decide]
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb874 hrb874 => ?_
  exact reaches_perm (hk rb874 (by rw [hrb874]) (by rw [hrb874]) (by rw [hrb874]) (by rw [hrb874])
    (by rw [hrb874]) (by rw [hrb874]) (by rw [hrb874])) (by sep_cancel)

private theorem bug17_run_shuffle_778 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {inPtr cPtr : BitVec 64}
    {rName stdinBs coinsBs outBs : List (BitVec 8)} {rDev : BitVec 8}
    {entries : FsPath → Option FsEntry} {st' : StoresState} {pa sa : Nat}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hdom : rd entries (.send rName rDev) {} stdinBs coinsBs)
    (heval : re entries (.send rName rDev) {} stdinBs coinsBs = .ok (st', outBs))
    (hstdin_lt : stdinBs.length < 2 ^ 30) (hphys : rp stdinBs.length ≤ pa) (hslots : rs stdinBs.length ≤ sa)
    (hin_bnd : inPtr.toNat + stdinBs.length ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 1264#64) (h0 : rb.x0 = (rb0.sp - 1264#64) + 0x1c8#64)
    (h1 : rb.x1 = (rb0.sp - 1264#64) + 0x88#64) (h2 : rb.x2 = (rb0.sp - 1264#64) + 0x320#64)
    (h3 : rb.x3 = inPtr) (h4 : rb.x4 = BitVec.ofNat 64 stdinBs.length)
    (h20 : rb.x20 = (rb0.sp - 1264#64) + 0x320#64) (h22 : rb.x22 = (rb0.sp - 1264#64) + 0x320#64)
    (h23 : rb.x23 = (rb0.sp - 1264#64) + 0x88#64) (h25 : rb.x25 = SEND_TAG) (h29 : rb.x29 = rb0.sp - 96#64)
    (hk : ∀ (rb888 : MachineRegs) (outCap pa' sa' : Nat) (outPtr : BitVec 64),
      pa - rp stdinBs.length ≤ pa' → sa - rs stdinBs.length ≤ sa' → CommitLoopRegs rb888 rb0.sp 0 →
      Reaches onExit (b17MainPC + 0x888#64)
        (ctx ∗ regsOwn rb888 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          p64 (rb0.sp - 1264#64) (BitVec.ofNat 64 outBs.length) ∗
          p64 ((rb0.sp - 1264#64) + 0x08#64) (BitVec.ofNat 64 outCap) ∗
          p64 ((rb0.sp - 1264#64) + 0x10#64) outPtr ∗ pu ((rb0.sp - 1264#64) + 0x18#64) 48 ∗
          p64 ((rb0.sp - 1264#64) + 0x50#64) 1#64 ∗ pu ((rb0.sp - 1264#64) + 0x1c8#64) 16 ∗
          StoresOwn bug17Pl m.Block ((rb0.sp - 1264#64) + 0x1d8#64) .full st' ∗
          VecHeapOwn m.Block outCap outPtr outBs ∗ ptsTo inPtr .full stdinBs ∗
          openatCap ∗ fsEntries .full entries ∗ CliHwStorageInv bug17Pl ∗ m.Heap pa' sa' ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x778#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        p64 (rb0.sp - 1264#64) 0#64 ∗ pu ((rb0.sp - 1264#64) + 0x08#64) 64 ∗
        pu ((rb0.sp - 1264#64) + 0x50#64) 8 ∗
        CliCallOwn m.Block ((rb0.sp - 1264#64) + 0x88#64) .full (.send rName rDev) ∗
        pu ((rb0.sp - 1264#64) + 0xc0#64) 264 ∗ pu ((rb0.sp - 1264#64) + 0x1c8#64) 344 ∗
        StoresOwn bug17Pl m.Block ((rb0.sp - 1264#64) + 0x320#64) .full {} ∗
        ptsTo inPtr .full stdinBs ∗ CoinsState bug17Pl .discarded cPtr coinsBs ∗
        openatCap ∗ fsEntries .full entries ∗ CliHwStorageInv bug17Pl ∗ m.Heap pa sa ∗ rest) post := by
  set spF := rb0.sp - 1264#64; dsimp only [p64, p64x2, p128, p128x2, pu]
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  b17_regs rb,
    { rb with
      sp := spF, x0 := spF + 0x1c8#64, x1 := spF + 0x88#64, x2 := spF + 0x320#64,
      x3 := inPtr, x4 := BitVec.ofNat 64 stdinBs.length, x20 := spF + 0x320#64,
      x22 := spF + 0x320#64, x23 := spF + 0x88#64, x25 := SEND_TAG, x29 := rb0.sp - 96#64 },
    [hsp h0 h1 h2 h3 h4 h20 h22 h23 h25 h29]
  obtain ⟨h1c8_nz, h1c8_al, h1c8_bnd⟩ := spF1264_off_props 0x1c8 344 hspF_al hspF_ge hspF_bnd
  obtain ⟨h88_nz, h88_al, h88_bnd⟩ := spF1264_off_props 0x88 56 hspF_al hspF_ge hspF_bnd
  obtain ⟨h320_nz, h320_al, h320_bnd⟩ := spF1264_off_props 0x320 320 hspF_al hspF_ge hspF_bnd
  change spF + 0x1c8#64 ≠ 0#64 at h1c8_nz; change (spF + 0x1c8#64).toNat % 8 = 0 at h1c8_al
  change (spF + 0x1c8#64).toNat + 344 ≤ 2 ^ 64 at h1c8_bnd
  change spF + 0x88#64 ≠ 0#64 at h88_nz; change (spF + 0x88#64).toNat % 8 = 0 at h88_al
  change (spF + 0x88#64).toNat + 56 ≤ 2 ^ 64 at h88_bnd
  change spF + 0x320#64 ≠ 0#64 at h320_nz; change (spF + 0x320#64).toNat % 8 = 0 at h320_al
  change (spF + 0x320#64).toNat + 320 ≤ 2 ^ 64 at h320_bnd
  have hrun_stk : rstk ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  b17_enter b17Win0778, 0x778, 0, deps.codeMain, b17Win0778_ok
  have hcall_run := liftB17AtomOk b17Win0778 0x778
    (deps.run_ok (spF + 0x1c8#64) (spF + 0x88#64) (spF + 0x320#64)
      inPtr cPtr .full .full .discarded entries (.send rName rDev) {} stdinBs coinsBs pa sa)
  rw [show (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0778.id 0x778).atomAddr cliRunAtom.id =
      (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0778.id 0x778).atomAddr
        rNvCs1I412x8Eqqt_13libsignal_cli3runAtomId by decide] at hcall_run
  have hnot_panic : (re entries (.send rName rDev) {} stdinBs coinsBs).isPanic = false := by rw [heval]; rfl
  have := b17_veneer_none b17Win0778 0x778 0x00; sym_call hcall_run
  rw [heval]; dsimp only; sym_open_inv as ⟨pa1, sa1, _np', _tp', hpa1, hsa1⟩
  dsimp only [CliRunResultOwn]; sym_open_inv as ⟨_⟩
  rw [show (spF + 0x1c8#64) + 320#64 = spF + 0x308#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_ent1 (storesOwn_to_simdBytes m.Block (spF + 0x1c8#64) st') (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap0, buf0, s, hcap0_63, ha0_eq⟩
  refine reaches_ent1 (rustVecU8Own_to_vecHeapOwn m.Block (spF + 0x308#64) outBs) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨outCap, outPtr, _, _⟩
  set S := storesSimdBytes s
  have hS320 : S.length = 320 := storesSimdBytes_length s
  have hhead8 : ptsTo (spF + 0x1c8#64) .full S =
      (p64 (spF + 0x1c8#64) (BitVec.ofNat 64 cap0) ∗ ptsTo (spF + 0x1d0#64) .full (S.drop 8)) := by
    have htake : S = leBytes64 (BitVec.ofNat 64 cap0) ++ S.drop 8 := by
      dsimp only [S, storesSimdBytes, dirSimdBytes]; rw [ha0_eq, AtomSep.Pure.leBytes128_append]
      simp only [List.append_assoc]
      have hl : (leBytes64 (BitVec.ofNat 64 cap0)).length = 8 := rfl
      rw [List.drop_append, hl, Nat.sub_self, List.drop_zero, List.drop_of_length_le (by omega), List.nil_append]
    conv_lhs => rw [htake]
    rw [ptsTo_append (by simp [List.length_drop, hS320]),
        show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap0)).length = 8#64 from rfl,
        show (spF + 0x1c8#64) + 8#64 = spF + 0x1d0#64 by rw [BitVec.add_assoc]; rfl]
  rw [hhead8]; dsimp only [p64]; sym_steps 2; sym_branch hbr_err
  · exact absurd (beq_iff_eq.mp hbr_err) (ofNat_add_one_ne_zero hcap0_63)
  · refine reaches_rw2 hhead8.symm (by sep_frame; exact Entails.rfl) ?_
    b17_merge_uninit (spF + 0x88#64), 320, [56, 264]; sym_steps 5
    have hmc_stk : (0 : Nat) ≤ bug17MainStackRem m rstk := Nat.zero_le _
    have h88_320 : (spF + 0x88#64).toNat + 320 ≤ 2 ^ 64 := (spF1264_off_props 0x88 320 hspF_al hspF_ge hspF_bnd).2.2
    have h1c8_320 : (spF + 0x1c8#64).toNat + 320 ≤ 2 ^ 64 := (spF1264_off_props 0x1c8 320 hspF_al hspF_ge hspF_bnd).2.2
    have hS_len : S.length = (320#64 : BitVec 64).toNat := hS320
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 320#64) = 320#64 by decide]
    b17_call b17Win0778, 0x778, 0x24,
      AbiCallOk.mono_ctx deps.memcpyCtx (memcpy_uninit_sym_ok .full S b17ParsePl.sym_memcpy)
    sym_open_inv as ⟨_⟩; b17_exit b17Win0778, 0x778, 0x7a0#64
    refine reaches_forget_ptsTo (spF + 0x1c8#64) 320 (by sep_frame; exact Entails.rfl) hS320 ?_
    b17_split_uninit (spF + 0x08#64), 64, [16, 48]
    b17_split_uninit (spF + 0x1c8#64), 320, [8, 8, 304]
    b17_split_uninit (spF + 0x320#64), 320, [32, 8, 16, 16, 8, 32, 8, 16, 16, 8, 32, 8, 16, 16, 8, 16, 16, 8, 32, 8]
    rw [storesSimdBytes_split_88 spF s,
        show (spF + 0x308#64) + 8#64 = spF + 0x310#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 0x308#64) + 16#64 = spF + 0x318#64 by rw [BitVec.add_assoc]; rfl]
    unfold ptsToU64
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb7a0 hrb7a0 => ?_
    refine reaches_perm (bug17_shuffle_7a0_810 deps.codeMain hspF_al (rb := rb7a0) (spF := spF) (s := s)
      (by rw [hrb7a0]) (by rw [hrb7a0]) (by rw [hrb7a0])
      fun rb810 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 => ?_) (by sep_frame; exact Entails.rfl)
    refine reaches_perm (bug17_shuffle_810_874 deps.codeMain hspF_al (rb := rb810) (spF := spF) (s := s)
      p0 p1 p2 p3 p4 p5 p6 (by rw [p8, hrb7a0]) (by rw [p9, hrb7a0]) (by rw [p10, hrb7a0]) p11
      fun rb874 q0 q1 q2 q3 q4 q5 q6 => ?_) (by sep_frame; exact Entails.rfl)
    refine reaches_rw2 (storesSimdBytes_join_320 spF s) (by sep_frame; exact Entails.rfl) ?_
    b17_forget [bupd_pts8 (spF + 0x308#64), bupd_pts8 (spF + 0x310#64)]
    b17_merge_uninit (spF + 0x1d8#64), 320, [304, 8, 8]
    have h1d8_320 : (spF + 0x1d8#64).toNat + 320 ≤ 2 ^ 64 := (spF1264_off_props 0x1d8 320 hspF_al hspF_ge hspF_bnd).2.2
    have hq5 : rb874.x25 = SEND_TAG := by rw [q5, p12, hrb7a0]
    have hq6 : rb874.x29 = rb0.sp - 96#64 := by rw [q6, p13, hrb7a0]
    b17_regs rb874,
      { rb874 with
        sp := spF, x0 := spF + 0x1d8#64, x1 := spF + 0x320#64, x2 := 320#64,
        x23 := spF + 0x1d8#64, x25 := SEND_TAG, x29 := rb0.sp - 96#64 }, [q0 q1 q2 q3 q4 hq5 hq6]
    b17_enter b17Win0778, 0x778, 0xfc, deps.codeMain, b17Win0778_ok
    b17_call b17Win0778, 0x778, 0xfc,
      AbiCallOk.mono_ctx deps.memcpyCtx (memcpy_uninit_sym_ok .full S b17ParsePl.sym_memcpy)
    sym_open_inv as ⟨_⟩; sym_steps 4; b17_exit b17Win0778, 0x778, 0x888#64
    refine reaches_ent1 (storesOwn_of_simdBytes m.Block h1d8_320 st' cap0 buf0 s) (by sep_frame; exact Entails.rfl) ?_
    b17_forget [bupd_pts8 (spF + 0x1d0#64)]; b17_merge_uninit (spF + 0x1c8#64), 16, [8, 8]
    dsimp only [p64x2]
    rw [← ptsToU64_pair_eq (spF + 0x08#64), show (spF + 0x08#64) + 8#64 = spF + 0x10#64 by bv_omega]
    unfold ptsToU64
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb888 hrb888 => ?_
    exact reaches_perm (hk rb888 outCap pa1 sa1 outPtr hpa1 hsa1
      ⟨by rw [hrb888], by rw [hrb888], by rw [hrb888], by rw [hrb888], by rw [hrb888]; dsimp only; decide, by rw [hrb888]⟩)
      (by dsimp only [p64, p64x2, pu, spF]; sep_cancel)

/-! ## 5. Stage 4 (`+0x888 .. +0xab0`): Empty-`Dir` & Singleton-`Dir` `Stores::commit` -/

private theorem bug17_commit_dir_empty {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {dirPtr pathPtr : BitVec 64} {idx pathLen pa sa : Nat}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hidx : idx < 8) (hdir : ((rb0.sp - 1264#64) + 0x1d8#64) + BitVec.ofNat 64 idx * 40#64 = dirPtr)
    (hregs : CommitLoopRegs rb rb0.sp idx)
    (hk : ∀ rb' : MachineRegs, CommitLoopRegs rb' rb0.sp (idx + 1) →
      Reaches onExit (if idx + 1 = 8 then b17MainPC + 0xab0#64 else b17MainPC + 0x888#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          pu dirPtr 40 ∗ m.Heap pa sa ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x888#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        DirOwn m.Block dirPtr pathPtr pathLen .full [] ∗ m.Heap pa sa ∗ rest) post := by
  set spF := rb0.sp - 1264#64
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  rcases hregs with ⟨hsp, h21, h23, h25, h27, h29⟩
  refine reaches_ent1 (dirOwn_open_hdr4 m.Block dirPtr pathPtr pathLen []) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨dirCap, bufPtr, _, hc63, h48, hbuf_nz, _, _⟩
  b17_regs rb,
    { rb with
      sp := spF, x21 := BitVec.ofNat 64 idx, x23 := spF + 0x1d8#64,
      x25 := SEND_TAG, x27 := 40#64, x29 := rb0.sp - 96#64 }, [hsp h21 h23 h25 h27 h29]
  b17_enter b17Win0888, 0x888, 0, deps.codeMain, b17Win0888_ok
  sym_steps 2
  rw [show (spF + 0x1d8#64) + BitVec.ofNat 64 idx * 40#64 = dirPtr from hdir, bv_add_nat64 (a := idx) (b := 1) (by omega)]
  sym_steps 2; sym_branch hbr_cmn
  · exact absurd (beq_iff_eq.mp hbr_cmn) (ofNat_add_one_ne_zero hc63)
  · sym_steps 1; sym_branch hbr_cbz; b17_exit b17Win0888, 0x888, 0xa90#64
    refine reaches_forget_dirHdr40 dirPtr (BitVec.ofNat 64 dirCap) bufPtr 0#64 pathPtr
      (BitVec.ofNat 64 pathLen) (by sep_frame; exact Entails.rfl) ?_
    have hfinish : ∀ rbA : MachineRegs, CommitLoopRegs rbA rb0.sp (idx + 1) →
        Reaches onExit (b17MainPC + 0xaa8#64)
          (ctx ∗ regsOwn rbA ∗ StackBelow spF (bug17MainStackRem m rstk) ∗
            pu dirPtr 40 ∗ m.Heap pa sa ∗ rest) post := by
      intro rbA ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩
      b17_regs rbA,
        { rbA with
          sp := spF, x21 := BitVec.ofNat 64 (idx + 1), x23 := spF + 0x1d8#64,
          x25 := SEND_TAG, x27 := 40#64, x29 := rb0.sp - 96#64 }, [ha1 ha2 ha3 ha4 ha5 ha6]
      b17_enter b17Win0a3c, 0xa3c, 0x6c, deps.codeMain, b17Win0a3c_ok
      sym_steps 1; sym_branch hbr_8
      · have hne8 : idx + 1 ≠ 8 := fun h8 => by rw [h8] at hbr_8; simp at hbr_8
        b17_exit b17Win0a3c, 0xa3c, 0x888#64
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb' hrb' => ?_
        have hk' := hk rb' ⟨by rw [hrb'], by rw [hrb'], by rw [hrb'], by rw [hrb'], by rw [hrb'], by rw [hrb']⟩
        simp only [hne8, ↓reduceIte] at hk'; exact reaches_perm hk' (by sep_perm)
      · have heq8 : idx + 1 = 8 := by
          have htn := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hbr_8)
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
        b17_exit b17Win0a3c, 0xa3c, 0xab0#64
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb' hrb' => ?_
        have hk' := hk rb' ⟨by rw [hrb'], by rw [hrb', heq8], by rw [hrb'], by rw [hrb'], by rw [hrb'], by rw [hrb']⟩
        simp only [heq8, ↓reduceIte] at hk'; exact reaches_perm hk' (by sep_perm)
    b17_enter b17Win0a3c, 0xa3c, 0x54, deps.codeMain, b17Win0a3c_ok
    unfold DirHeapOwn; sym_open_inv as ⟨_⟩
    by_cases hcap0 : dirCap = 0
    · subst hcap0; simp only [↓reduceIte, AtomSep.emp_sepConj]
      sym_branch hbr_c0; b17_exit b17Win0a3c, 0xa3c, 0xaa8#64
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbA hrbA => ?_
      exact reaches_perm (hfinish rbA ⟨by rw [hrbA], by rw [hrbA], by rw [hrbA], by rw [hrbA], by rw [hrbA], by rw [hrbA]⟩)
        (by sep_perm)
    · simp only [hcap0, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
      unfold DirEntrySliceOwn; rw [AtomSep.emp_sepConj]; sym_branch hbr_c0
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_c0) hcap0
      · sym_steps 4; rw [lsl48_cap h48]
        have hfree_stk : m.freeStackNeed ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
        b17_call b17Win0a3c, 0xa3c, 0x68,
          dealloc_no_refund_in_runtime_ctx m bufPtr (48 * dirCap) pa sa b17DropPl deps.runtimeCtx deps.mallocCtx
        b17_exit b17Win0a3c, 0xa3c, 0xaa8#64
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbA hrbA => ?_
        exact reaches_perm (hfinish rbA ⟨by rw [hrbA], by rw [hrbA], by rw [hrbA], by rw [hrbA], by rw [hrbA], by rw [hrbA]⟩)
          (by sep_perm)

private abbrev FreeEntryRegs (rb : MachineRegs) (sp0 bufPtr : BitVec 64) (idx dirCap : Nat) : Prop :=
  CommitLoopRegs rb sp0 (idx + 1) ∧ rb.x20 = bufPtr + 32#64 ∧ rb.x22 = 1#64 ∧
  rb.x24 = bufPtr ∧ rb.x26 = BitVec.ofNat 64 dirCap

private abbrev EntryHdr6 (bufPtr kPtr' vPtr' : BitVec 64) (kCap vCap kLen vLen : Nat) : SepProp :=
  p64 bufPtr (BitVec.ofNat 64 kCap) ∗ p64 (bufPtr + 8#64) kPtr' ∗ p64 (bufPtr + 16#64) (BitVec.ofNat 64 kLen) ∗
  p64 (bufPtr + 24#64) (BitVec.ofNat 64 vCap) ∗ p64 (bufPtr + 32#64) vPtr' ∗
  p64 (bufPtr + 40#64) (BitVec.ofNat 64 vLen)

/-- Optional `VecHeapOwn` deallocation step inside `b17Win0a3c` (shared by `k` at `+0xa64` and `v` at `+0xa78`). -/
local macro "b17_free_opt_vec " m:ident "," deps:ident "," cap:ident "," ptr:ident "," bs:ident ","
    paFin:ident "," saFin:ident "," callOff:term "," nextOff:term ","
    postStep:tactic "," cont:ident "," finTac:tactic : tactic =>
  `(tactic| (
    by_cases hc0 : $cap = 0
    · subst hc0
      rw [show VecHeapOwn ($m).Block 0 $ptr $bs = ⌜$bs = [] ∧ $ptr ≠ 0#64 ∧ ($ptr).toNat ≤ 2 ^ 64⌝ by simp [VecHeapOwn]]
      sym_open_inv as ⟨_⟩; sym_branch hbr_0; b17_exit b17Win0a3c, 0xa3c, $nextOff
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbN hrbN => ?_
      exact reaches_perm ($cont rbN ⟨⟨by rw [hrbN], by rw [hrbN], by rw [hrbN], by rw [hrbN],
        by rw [hrbN]; try (dsimp only; decide), by rw [hrbN]⟩,
        by rw [hrbN], by rw [hrbN], by rw [hrbN], by rw [hrbN]⟩)
        (by $finTac; done)
    · sym_branch hbr_0
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_0) hc0
      · refine reaches_bupd_focus (vecHeapOwn_dealloc ($m).Block hc0) (by sep_frame; exact Entails.rfl)
          (postTarget := ⌜$ptr ≠ 0#64 ∧ $cap < 2 ^ 63 ∧ ($ptr).toNat + $cap ≤ 2 ^ 64⌝ ∗ _)
          (by sep_perm) (Reaches.pure_left fun ⟨_, _, _⟩ => ?_)
        sym_steps 2
        b17_call b17Win0a3c, 0xa3c, $callOff,
          dealloc_no_refund_in_runtime_ctx $m $ptr $cap $paFin $saFin b17DropPl ($deps).runtimeCtx ($deps).mallocCtx
        $postStep; b17_exit b17Win0a3c, 0xa3c, $nextOff
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbN hrbN => ?_
        exact reaches_perm ($cont rbN ⟨⟨by rw [hrbN], by rw [hrbN], by rw [hrbN], by rw [hrbN],
          by rw [hrbN]; try (dsimp only; decide), by rw [hrbN]⟩,
          by rw [hrbN], by rw [hrbN], by rw [hrbN], by rw [hrbN]⟩)
          (by $finTac; done)))

private theorem bug17_commit_singleton_tail {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {bufPtr kPtr vPtr buf2 : BitVec 64}
    {idx dirCap cap2 paFin saFin : Nat} {entries : FsPath → Option FsEntry}
    {dirBytes k v : List (BitVec 8)} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hidx : idx < 7) (hdir_pos : 1 ≤ dirBytes.length) (hdir_le : dirBytes.length ≤ 32)
    (hval : CommitEntryValid entries dirBytes k v)
    (hcap_fit : dirBytes.length + 1 + k.length ≤ cap2) (hcap_le : cap2 ≤ 8192)
    (hbuf2_nz : buf2 ≠ 0#64) (hbuf2_bnd : buf2.toNat + cap2 ≤ 2 ^ 64)
    (hk_bnd : kPtr.toNat + k.length ≤ 2 ^ 64) (hv_bnd : vPtr.toNat + v.length ≤ 2 ^ 64)
    (hcap1 : 1 ≤ dirCap) (hc63 : dirCap < 2 ^ 63) (h48 : 48 * dirCap < 2 ^ 63)
    (hbuf_nz : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + 48 * dirCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 1264#64) (h20 : rb.x20 = 48#64) (h21 : rb.x21 = buf2)
    (h22 : rb.x22 = 1#64) (h23 : rb.x23 = BitVec.ofNat 64 cap2)
    (h24 : rb.x24 = BitVec.ofNat 64 (dirBytes.length + 1))
    (h26 : rb.x26 = BitVec.ofNat 64 k.length) (h27 : rb.x27 = bufPtr + 40#64) (h29 : rb.x29 = rb0.sp - 96#64)
    (hk : ∀ rb' : MachineRegs, CommitLoopRegs rb' rb0.sp (idx + 1) →
      Reaches onExit (b17MainPC + 0x888#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          openatCap ∗
          fsEntries .full (updateFsEntries entries
            (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
          pu ((rb0.sp - 1264#64) + 0x18#64) 48 ∗ p64 ((rb0.sp - 1264#64) + 0x68#64) SEND_TAG ∗
          m.Heap paFin saFin ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x940#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        openatCap ∗ fsEntries .full entries ∗
        p64 ((rb0.sp - 1264#64) + 0x18#64) (BitVec.ofNat 64 dirCap) ∗
        p64x2 ((rb0.sp - 1264#64) + 0x20#64) bufPtr ((rb0.sp - 1264#64) + 0x1d8#64) ∗
        p64 ((rb0.sp - 1264#64) + 0x30#64) (BitVec.ofNat 64 (idx + 1)) ∗
        pu ((rb0.sp - 1264#64) + 0x38#64) 8 ∗ p64 ((rb0.sp - 1264#64) + 0x40#64) kPtr ∗
        p64 ((rb0.sp - 1264#64) + 0x68#64) SEND_TAG ∗
        p64x2 (bufPtr + 8#64) kPtr (BitVec.ofNat 64 k.length) ∗
        p64x2 (bufPtr + 32#64) vPtr (BitVec.ofNat 64 v.length) ∗
        ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗
        DirEntryRest m.Block bufPtr kPtr vPtr k v ∗
        pu (bufPtr + 48#64) (48 * (dirCap - 1)) ∗ m.Block bufPtr (48 * dirCap) ∗
        ptsTo buf2 .full (dirBytes ++ [0x2f#8]) ∗
        pu (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap2 - (dirBytes.length + 1)) ∗
        m.Block buf2 cap2 ∗ m.Heap paFin saFin ∗ rest) post := by
  set spF := rb0.sp - 1264#64; dsimp only [p64, p64x2, pu]
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  rcases hval with ⟨hk_pos, hk_le4096, _, heff_lt, heff_nnul, hv_max, heff_rel, heff_ndir, heff_anc⟩
  have hdir_ne : dirBytes.isEmpty = false := by cases dirBytes with | nil => simp at hdir_pos | cons _ _ => rfl
  have heff_eq : dirEffectivePath dirBytes k = dirBytes ++ [0x2f#8] ++ k := by
    simp [dirEffectivePath, hdir_ne, LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes]
  have heff_len : (dirEffectivePath dirBytes k).length = dirBytes.length + 1 + k.length := by
    rw [heff_eq]; simp [List.length_append]; omega
  b17_regs rb,
    { rb with
      sp := spF, x20 := 48#64, x21 := buf2, x22 := 1#64, x23 := BitVec.ofNat 64 cap2,
      x24 := BitVec.ofNat 64 (dirBytes.length + 1), x26 := BitVec.ofNat 64 k.length,
      x27 := bufPtr + 40#64, x29 := rb0.sp - 96#64 }, [hsp h20 h21 h22 h23 h24 h26 h27 h29]
  have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hd1_bnd : (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)).toNat = buf2.toNat + (dirBytes.length + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hu_split : ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap2 - (dirBytes.length + 1)) =
      (ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) k.length ∗
        ptsToUninit ((buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 k.length)
          (cap2 - (dirBytes.length + 1 + k.length))) := by
    conv => lhs; rw [show cap2 - (dirBytes.length + 1) = k.length + (cap2 - (dirBytes.length + 1 + k.length)) by omega]
    exact AtomSep.ptsToUninit_add (by omega)
  rw [hu_split]
  b17_enter b17Win0940, 0x940, 0, deps.codeMain, b17Win0940_ok
  sym_steps 3
  have hmc_stk : (0 : Nat) ≤ bug17MainStackRem m rstk := Nat.zero_le _
  have hmc_dst : (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by
    rw [hd1_bnd, hk_tn]; omega
  have hmc_src : kPtr.toNat + (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by rw [hk_tn]; exact hk_bnd
  rw [show ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) k.length =
      ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) (BitVec.ofNat 64 k.length).toNat by rw [hk_tn]]
  b17_call b17Win0940, 0x940, 0x0c,
    AbiCallOk.mono_ctx deps.memcpyCtx (memcpy_uninit_sym_ok .full k b17ParsePl.sym_memcpy)
  sym_open_inv as ⟨_⟩; sym_steps 3
  have hp_eff : (ptsTo buf2 .full (dirBytes ++ [0x2f#8]) ∗ ptsTo (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) .full k) =
      ptsTo buf2 .full (dirEffectivePath dirBytes k) := by
    rw [heff_eq]
    have h := ptsTo_append (addr := buf2) (dq := .full) (bs1 := dirBytes ++ [0x2f#8]) (bs2 := k)
      (by simp [List.length_append]; omega)
    simp only [List.length_append, List.length_singleton] at h; exact h.symm
  have hwf_stk : 4304 ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hbuf2_eff : buf2.toNat + (dirEffectivePath dirBytes k).length ≤ 2 ^ 64 := by rw [heff_len]; omega
  refine reaches_rw2 hp_eff (by sep_frame; exact Entails.rfl) ?_
  rw [show BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 k.length =
      BitVec.ofNat 64 (dirEffectivePath dirBytes k).length by rw [heff_len, bv_add_nat64 (by omega)]]
  b17_call b17Win0940, 0x940, 0x1c,
    write_file_ok_sym_ok buf2 vPtr .full .full entries (dirEffectivePath dirBytes k) v b17IoPl deps.ioCtx
  sym_open_inv as ⟨hx0_wf⟩; rw [hx0_wf]; sym_branch hbr_wferr
  refine reaches_forget_ptsTo buf2 (dirBytes.length + 1 + k.length) (by sep_frame; exact Entails.rfl) heff_len ?_
  rw [show (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 k.length =
      buf2 + BitVec.ofNat 64 (dirBytes.length + 1 + k.length) by rw [BitVec.add_assoc, bv_add_nat64 (by omega)]]
  refine reaches_merge_uninit buf2 (dirBytes.length + 1 + k.length) (cap2 - (dirBytes.length + 1 + k.length))
    (by omega) (by sep_frame; exact Entails.rfl) ?_
  rw [show (dirBytes.length + 1 + k.length) + (cap2 - (dirBytes.length + 1 + k.length)) = cap2 by omega]
  sym_branch hbr_cbz2
  · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_cbz2) (by omega)
  · sym_steps 3
    have hfree_stk : m.freeStackNeed ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
    b17_call b17Win0940, 0x940, 0x34,
      dealloc_no_refund_in_runtime_ctx m buf2 cap2 paFin saFin b17DropPl deps.runtimeCtx deps.mallocCtx
    sym_steps 2; sym_branch hbr_loop_done; sym_steps 1
    b17_exit b17Win0940, 0x940, 0xa3c#64
    b17_enter b17Win0a3c, 0xa3c, 0, deps.codeMain, b17Win0a3c_ok
    sym_steps 7
    b17_forget [bupd_pts8 (spF + 0x18#64), bupd_pts16 (spF + 0x20#64),
                bupd_pts8 (spF + 0x30#64), bupd_pts8 (spF + 0x40#64)]
    b17_merge_uninit (spF + 0x18#64), 48, [8, 16, 8, 8, 8]
    rw [← ptsToU64_pair_eq (bufPtr + 8#64), show (bufPtr + 8#64) + 8#64 = bufPtr + 16#64 by rw [BitVec.add_assoc]; rfl]
    unfold ptsToU64
    refine reaches_ent1 (dirEntry_restore m.Block bufPtr kPtr vPtr k v) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_ent1 (sepConj_mono (rustVecU8Own_to_vecHeapOwn m.Block bufPtr k)
      (rustVecU8Own_to_vecHeapOwn m.Block (bufPtr + 24#64) v)) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨kCap, kPtr', vCap, vPtr', _, hkc63, _, hvc63⟩
    rw [show (bufPtr + 24#64) + 8#64 = bufPtr + 32#64 by rw [BitVec.add_assoc]; rfl,
        show (bufPtr + 24#64) + 16#64 = bufPtr + 40#64 by rw [BitVec.add_assoc]; rfl]
    unfold ptsToU64; b17_exit b17Win0a3c, 0xa3c, 0xa64#64
    let postFrame : SepProp := StackBelow spF (bug17MainStackRem m rstk) ∗
      EntryHdr6 bufPtr kPtr' vPtr' kCap vCap k.length v.length ∗
      pu (bufPtr + 48#64) (48 * (dirCap - 1)) ∗ m.Block bufPtr (48 * dirCap) ∗
      openatCap ∗ fsEntries .full (updateFsEntries entries
        (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
      pu (spF + 0x18#64) 48 ∗ p64 (spF + 0x68#64) SEND_TAG ∗ m.Heap paFin saFin ∗ rest
    have ha58 : ∀ rb58 : MachineRegs, FreeEntryRegs rb58 rb0.sp bufPtr idx dirCap →
        Reaches onExit (b17MainPC + 0xa58#64) (ctx ∗ regsOwn rb58 ∗ postFrame) post := by
      intro rb58 ⟨⟨t1, t2, t3, t4, t5, t6⟩, t7, t8, t9, t10⟩
      b17_regs rb58,
        { rb58 with
          sp := spF, x20 := bufPtr + 32#64, x21 := BitVec.ofNat 64 (idx + 1),
          x22 := 1#64, x23 := spF + 0x1d8#64, x24 := bufPtr, x25 := SEND_TAG,
          x26 := BitVec.ofNat 64 dirCap, x27 := 40#64, x29 := rb0.sp - 96#64 },
        [t1 t2 t3 t4 t5 t6 t7 t8 t9 t10]
      dsimp only [postFrame, EntryHdr6, p64, pu]
      b17_enter b17Win0a3c, 0xa3c, 0x1c, deps.codeMain, b17Win0a3c_ok
      sym_steps 2; sym_branch hbr_sub1; sym_branch hbr_dcap0
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_dcap0) (by omega)
      · b17_forget [bupd_pts8 bufPtr, bupd_pts8 (bufPtr + 8#64), bupd_pts8 (bufPtr + 16#64),
                    bupd_pts8 (bufPtr + 24#64), bupd_pts8 (bufPtr + 32#64), bupd_pts8 (bufPtr + 40#64)]
        b17_merge_uninit bufPtr, 48, [8, 8, 8, 8, 8, 8]
        refine reaches_merge_uninit bufPtr 48 (48 * (dirCap - 1)) (by omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 48 + 48 * (dirCap - 1) = 48 * dirCap by omega]
        sym_steps 4; rw [lsl48_cap h48]
        b17_call b17Win0a3c, 0xa3c, 0x68,
          dealloc_no_refund_in_runtime_ctx m bufPtr (48 * dirCap) paFin saFin b17DropPl deps.runtimeCtx deps.mallocCtx
        sym_steps 1; sym_branch hbr_lt8
        · b17_exit b17Win0a3c, 0xa3c, 0x888#64
          refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb' hrb' => ?_
          exact reaches_perm (hk rb' ⟨by rw [hrb'], by rw [hrb'], by rw [hrb'], by rw [hrb'], by rw [hrb'], by rw [hrb']⟩)
            (by sep_perm)
        · exfalso
          have htn := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hbr_lt8)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; change idx + 1 = 8 at htn; omega
    have ha78 : ∀ rb78 : MachineRegs, FreeEntryRegs rb78 rb0.sp bufPtr idx dirCap →
        Reaches onExit (b17MainPC + 0xa78#64) (ctx ∗ regsOwn rb78 ∗ VecHeapOwn m.Block vCap vPtr' v ∗ postFrame) post := by
      intro rb78 ⟨⟨s1, s2, s3, s4, s5, s6⟩, s7, s8, s9, s10⟩
      b17_regs rb78,
        { rb78 with
          sp := spF, x20 := bufPtr + 32#64, x21 := BitVec.ofNat 64 (idx + 1),
          x22 := 1#64, x23 := spF + 0x1d8#64, x24 := bufPtr, x25 := SEND_TAG,
          x26 := BitVec.ofNat 64 dirCap, x27 := 40#64, x29 := rb0.sp - 96#64 },
        [s1 s2 s3 s4 s5 s6 s7 s8 s9 s10]
      dsimp only [postFrame, EntryHdr6, p64, pu]
      b17_enter b17Win0a3c, 0xa3c, 0x3c, deps.codeMain, b17Win0a3c_ok
      have hv_off0 : (bufPtr + 32#64) + (-8#64) = bufPtr + 24#64 := by bv_omega
      sym_steps 1
      b17_free_opt_vec m, deps, vCap, vPtr', v, paFin, saFin, 0x4c, 0xa58#64, (sym_steps 1), ha58,
        (dsimp only [postFrame, EntryHdr6, p64, pu]; sep_cancel)
    b17_enter b17Win0a3c, 0xa3c, 0x28, deps.codeMain, b17Win0a3c_ok
    have hk_off0 : (bufPtr + 32#64) + (-32#64) = bufPtr := by bv_omega
    have hk_off8 : (bufPtr + 32#64) + (-24#64) = bufPtr + 8#64 := by bv_omega
    sym_steps 1
    b17_free_opt_vec m, deps, kCap, kPtr', k, paFin, saFin, 0x38, 0xa78#64, skip, ha78,
      (dsimp only [postFrame, EntryHdr6, p64, pu]; sep_cancel)

private theorem bug17_commit_dir_singleton {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {dirPtr pathPtr : BitVec 64} {idx pa sa : Nat}
    {dirBytes k v : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hidx : idx < 7) (hdir : ((rb0.sp - 1264#64) + 0x1d8#64) + BitVec.ofNat 64 idx * 40#64 = dirPtr)
    (hdir_pos : 1 ≤ dirBytes.length) (hdir_le : dirBytes.length ≤ 32)
    (hpath_bnd : pathPtr.toNat + dirBytes.length ≤ 2 ^ 64)
    (hctx_dir : ctx ⊢ ptsTo pathPtr .discarded dirBytes)
    (hval : CommitEntryValid entries dirBytes k v)
    (hphys : COMMIT_ENTRY_PHYS ≤ pa) (hslots : COMMIT_ENTRY_SLOTS ≤ sa)
    (hregs : CommitLoopRegs rb rb0.sp idx)
    (hk : ∀ (rb' : MachineRegs) (pa' sa' : Nat),
      pa - COMMIT_ENTRY_PHYS ≤ pa' → sa - COMMIT_ENTRY_SLOTS ≤ sa' → CommitLoopRegs rb' rb0.sp (idx + 1) →
      Reaches onExit (b17MainPC + 0x888#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          openatCap ∗
          fsEntries .full (updateFsEntries entries
            (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
          pu ((rb0.sp - 1264#64) + 0x18#64) 48 ∗ p64 ((rb0.sp - 1264#64) + 0x68#64) SEND_TAG ∗
          pu dirPtr 40 ∗ pu ((rb0.sp - 96#64) - 0x28#64) 24 ∗ m.Heap pa' sa' ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x888#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        openatCap ∗ fsEntries .full entries ∗
        pu ((rb0.sp - 1264#64) + 0x18#64) 48 ∗ p64 ((rb0.sp - 1264#64) + 0x68#64) SEND_TAG ∗
        DirOwn m.Block dirPtr pathPtr dirBytes.length .full [(k, v)] ∗
        pu ((rb0.sp - 96#64) - 0x28#64) 24 ∗ m.Heap pa sa ∗ rest) post := by
  set spF := rb0.sp - 1264#64
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  rcases hregs with ⟨hsp, h21, h23, h25, h27, h29⟩
  have hk_pos := hval.1; have hk_le4096 := hval.2.1
  have hdir_ne : dirBytes.isEmpty = false := by cases dirBytes with | nil => simp at hdir_pos | cons _ _ => rfl
  have heff_lt4096 : dirBytes.length + 1 + k.length < 4096 := by
    have h := hval.2.2.2.1; simp [dirEffectivePath, hdir_ne, LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes] at h; omega
  refine reaches_ent1 (dirOwn_open_hdr4 m.Block dirPtr pathPtr dirBytes.length [(k, v)]) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨dirCap, bufPtr, hle_cap, hc63, h48, hbuf_nz, _, hbuf_bnd⟩
  simp only [List.length_singleton] at hle_cap ⊢
  have hcap_ne : dirCap ≠ 0 := by omega
  unfold DirHeapOwn; simp only [hcap_ne, ↓reduceIte, List.length_singleton]
  sym_open_inv as ⟨_⟩; simp only [DirEntrySliceOwn, AtomSep.sepConj_emp]
  refine reaches_ent1 (dirEntry_borrow m.Block bufPtr k v) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kPtr, vPtr, hk_bnd, hv_bnd⟩
  b17_join_pair (bufPtr + 8#64), kPtr, (BitVec.ofNat 64 k.length)
  b17_split_uninit (spF + 0x18#64), 48, [16, 16, 8, 8]
  b17_regs rb,
    { rb with
      sp := spF, x21 := BitVec.ofNat 64 idx, x23 := spF + 0x1d8#64,
      x25 := SEND_TAG, x27 := 40#64, x29 := rb0.sp - 96#64 }, [hsp h21 h23 h25 h27 h29]
  b17_enter b17Win0888, 0x888, 0, deps.codeMain, b17Win0888_ok
  sym_steps 2
  rw [show (spF + 0x1d8#64) + BitVec.ofNat 64 idx * 40#64 = dirPtr from hdir, bv_add_nat64 (a := idx) (b := 1) (by omega)]
  sym_steps 2; sym_branch hbr_cmn
  · exact absurd (beq_iff_eq.mp hbr_cmn) (ofNat_add_one_ne_zero hc63)
  · sym_steps 1; sym_branch hbr_cbz; sym_steps 3; sym_branch hbr_d0
    · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_d0) (by omega)
    · sym_branch hbr_tbnz
      · exfalso; rw [getLsbD_63_false_of_lt (by omega)] at hbr_tbnz; simp at hbr_tbnz
      · sym_steps 7
        refine reaches_forget_dirHdr40 dirPtr (BitVec.ofNat 64 dirCap) bufPtr 1#64 pathPtr
          (BitVec.ofNat 64 dirBytes.length) (by sep_frame; exact Entails.rfl) ?_
        b17_call b17Win0888, 0x888, 0x4c, deps.runtime.rust_no_alloc_shim_ok deps.runtimeCtx
        sym_steps 2
        have hd_tn : (BitVec.ofNat 64 dirBytes.length).toNat = dirBytes.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hmp_d := mallocPhysCost_le_io_step (show dirBytes.length ≤ FILE_CAP by dsimp [FILE_CAP]; omega)
        have hms_d := mallocSlotsCost_le_io_step dirBytes.length
        have halloc_stk : m.mallocStackNeed ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
        have hal_1 : 1 ≤ (BitVec.ofNat 64 dirBytes.length).toNat := by rw [hd_tn]; omega
        have hal_max : (BitVec.ofNat 64 dirBytes.length).toNat ≤ MAX_MALLOC_REQ := by
          rw [hd_tn]; exact Nat.le_trans (by dsimp [FILE_CAP]; omega) file_cap_le_max_malloc_req
        have hal_al : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 dirBytes.length).toNat := by
          rw [hd_tn]; change 1 ≤ _; omega
        have hal_p : mallocPhysCost (BitVec.ofNat 64 dirBytes.length).toNat ≤ pa := by
          rw [hd_tn]; dsimp [COMMIT_ENTRY_PHYS] at hphys; omega
        have hal_s : mallocSlotsCost (BitVec.ofNat 64 dirBytes.length).toNat ≤ sa := by
          rw [hd_tn]; dsimp [COMMIT_ENTRY_SLOTS] at hslots; omega
        b17_call b17Win0888, 0x888, 0x58, deps.runtime.rust_alloc_ok m pa sa deps.runtimeCtx deps.mallocCtx
        set buf0 := rb_ret.x0
        sym_open_inv as ⟨hbuf0_nz, _, _, hbuf0_bnd⟩; rw [hd_tn] at hbuf0_bnd ⊢
        let pa1 := pa - mallocPhysCost dirBytes.length; let sa1 := sa - mallocSlotsCost dirBytes.length
        sym_branch hbr_oom
        · exact absurd (beq_iff_eq.mp hbr_oom) hbuf0_nz
        · sym_steps 3
          refine b17_add_ro (Q := True) (AtomSep.pure_intro trivial) hctx_dir (by sep_frame; exact Entails.rfl) fun _ => ?_
          have hmc_stk : (0 : Nat) ≤ bug17MainStackRem m rstk := Nat.zero_le _
          have hmc_dst : buf0.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 := by rw [hd_tn]; exact hbuf0_bnd
          have hmc_src : pathPtr.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 := by rw [hd_tn]; exact hpath_bnd
          rw [show ptsToUninit buf0 dirBytes.length = ptsToUninit buf0 (BitVec.ofNat 64 dirBytes.length).toNat by rw [hd_tn]]
          b17_call b17Win0888, 0x888, 0x6c,
            AbiCallOk.mono_ctx deps.memcpyCtx (memcpy_uninit_sym_ok .discarded dirBytes b17ParsePl.sym_memcpy)
          sym_open_inv as ⟨_⟩
          refine reaches_forget_ptsTo (spF + 0x38#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
          have hrepack :
              (p64x2 (spF + 0x18#64) (BitVec.ofNat 64 dirCap) bufPtr ∗
                p64x2 (spF + 0x28#64) (spF + 0x1d8#64) (BitVec.ofNat 64 (idx + 1))) =
              (p64 (spF + 0x18#64) (BitVec.ofNat 64 dirCap) ∗
                p64x2 (spF + 0x20#64) bufPtr (spF + 0x1d8#64) ∗
                p64 (spF + 0x30#64) (BitVec.ofNat 64 (idx + 1))) := by
            dsimp only [p64, p64x2]
            rw [← ptsToU64_pair_eq (spF + 0x18#64), ← ptsToU64_pair_eq (spF + 0x28#64), ← ptsToU64_pair_eq (spF + 0x20#64)]
            unfold ptsToU64; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
          refine reaches_rw2 hrepack (by sep_frame; exact Entails.rfl) ?_
          have hself_split : pu ((rb0.sp - 96#64) - 0x28#64) 24 =
              (pu ((rb0.sp - 96#64) - 0x28#64) 16 ∗ pu ((rb0.sp - 96#64) - 0x18#64) 8) := by
            dsimp only [pu]
            rw [show (24 : Nat) = 16 + 8 from rfl,
                AtomSep.ptsToUninit_add (addr := (rb0.sp - 96#64) - 0x28#64) (m := 16) (n := 8) (by decide),
                selfPtr_add16 rb0.sp]
          rw [hself_split]; dsimp only [pu]; sym_steps 7
          rw [← selfPtr_add16 rb0.sp, show BitVec.ofNat 64 16 = 16#64 from rfl, ← ptsToU64_pair_eq ((rb0.sp - 96#64) - 0x28#64)]
          let cap1 := rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1)
          have hcap1_le64 : cap1 ≤ 64 := rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
          have hcap1_ge : dirBytes.length + 1 ≤ cap1 := rawVecGrowCapGen_ge_req 1 dirBytes.length (dirBytes.length + 1)
          have hmp_c1 := reallocPhysCost_le_io_step (show cap1 ≤ FILE_CAP by dsimp [FILE_CAP]; omega)
          have hms_c1 := reallocSlotsCost_le_io_step cap1
          have hdr1_eq : rawVecGrowCapGen 1 dirBytes.length
              ((BitVec.ofNat 64 dirBytes.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) = cap1 := by rw [hd_tn]; rfl
          have hdr_stk : 112 + Nat.max 64 m.reallocStackNeed ≤ bug17MainStackRem m rstk := by
            unfold Nat.max; dsimp [bug17MainStackRem]; omega
          have hself_bnd : ((rb0.sp - 96#64) - 0x28#64).toNat + 16 ≤ 2 ^ 64 := by dsimp [bug17MainStackNeed] at hsp0_bnd; bv_omega
          have hdr1_max : 1 * rawVecGrowCapGen 1 dirBytes.length
              ((BitVec.ofNat 64 dirBytes.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) ≤ MAX_MALLOC_REQ := by
            rw [hdr1_eq, Nat.one_mul]; exact Nat.le_trans (by dsimp [FILE_CAP]; omega) file_cap_le_max_malloc_req
          have hdr1_p : reallocPhysCost (1 * rawVecGrowCapGen 1 dirBytes.length
              ((BitVec.ofNat 64 dirBytes.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat)) ≤ pa1 := by
            rw [hdr1_eq, Nat.one_mul]; dsimp [pa1, COMMIT_ENTRY_PHYS] at *; omega
          have hdr1_s : reallocSlotsCost (1 * rawVecGrowCapGen 1 dirBytes.length
              ((BitVec.ofNat 64 dirBytes.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat)) ≤ sa1 := by
            rw [hdr1_eq, Nat.one_mul]; dsimp [sa1, COMMIT_ENTRY_SLOTS] at *; omega
          rw [show m.Block buf0 dirBytes.length =
              (pu (buf0 + BitVec.ofNat 64 dirBytes.length) (1 * dirBytes.length - dirBytes.length) ∗
                m.Block buf0 (1 * dirBytes.length)) by simp [pu, AtomSep.ptsToUninit_zero, AtomSep.emp_sepConj]]
          have hcall_dr1 := liftB17AtomOk b17Win0888 0x888
            (cli_do_reserve_grow_atom_ok m ((rb0.sp - 96#64) - 0x28#64) buf0 1 1 dirBytes.length dirBytes pa1 sa1
              b17ParsePl deps.parseCtx deps.runtimeCtx deps.mallocCtx)
          rw [show (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0888.id 0x888).atomAddr cliDoReserveAtom.id =
              (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0888.id 0x888).atomAddr b17DoResId by decide] at hcall_dr1
          have := b17_veneer_none b17Win0888 0x888 0x8c; sym_call hcall_dr1
          sym_open_inv as ⟨buf1, hbuf1_nz, _, _, hbuf1_bnd⟩
          rw [hdr1_eq, Nat.one_mul] at hbuf1_bnd; rw [hdr1_eq, Nat.one_mul, Nat.one_mul]
          let pa2 := pa1 - reallocPhysCost cap1 + freePhysRefund dirBytes.length
          let sa2 := sa1 - reallocSlotsCost cap1
          have hp16_1 : (ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full (leBytes64 buf1) ∗
              ptsTo (((rb0.sp - 96#64) - 0x28#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 dirBytes.length))) =
              ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full
                (leBytes64 buf1 ++ leBytes64 (BitVec.ofNat 64 dirBytes.length)) := by
            rw [show ((rb0.sp - 96#64) - 0x28#64) + 16#64 = (((rb0.sp - 96#64) - 0x28#64) + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
            exact ptsToU64_pair_eq (((rb0.sp - 96#64) - 0x28#64) + 8#64) _ _
          have hu1_split : ptsToUninit (buf1 + BitVec.ofNat 64 dirBytes.length) (cap1 - dirBytes.length) =
              (ptsToUninit (buf1 + BitVec.ofNat 64 dirBytes.length) 1 ∗
                ptsToUninit (buf1 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap1 - (dirBytes.length + 1))) := by
            conv => lhs; rw [show cap1 - dirBytes.length = 1 + (cap1 - (dirBytes.length + 1)) by omega]
            rw [AtomSep.ptsToUninit_add (by omega), BitVec.add_assoc, bv_add_nat64 (by omega)]
          unfold ptsToU64 at *; rw [hu1_split]
          refine reaches_rw2 hp16_1 (by sep_frame; exact Entails.rfl) ?_
          rw [← selfPtr_add8 rb0.sp]; sym_steps 5; rw [selfPtr_add8 rb0.sp, ← hp16_1, selfPtr_add16 rb0.sp]; sym_steps 3
          have hslash_join : (ptsTo buf1 .full dirBytes ∗ ptsTo (buf1 + BitVec.ofNat 64 dirBytes.length) .full [0x2f#8]) =
              ptsTo buf1 .full (dirBytes ++ [0x2f#8]) :=
            (ptsTo_append (addr := buf1) (dq := .full) (bs1 := dirBytes) (bs2 := [0x2f#8]) (by simp; omega)).symm
          refine reaches_rw2 hslash_join (by sep_frame; exact Entails.rfl) ?_
          have hd1_add : BitVec.ofNat 64 dirBytes.length + 1#64 = BitVec.ofNat 64 (dirBytes.length + 1) := bv_add_nat64 (by omega)
          have hrem_sub : BitVec.ofNat 64 cap1 - (BitVec.ofNat 64 dirBytes.length + 1#64) =
              BitVec.ofNat 64 (cap1 - (dirBytes.length + 1)) := by rw [hd1_add, bv_sub_of_le64 (by omega) hcap1_ge]
          have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have htail : ∀ (rbT : MachineRegs) (bufF : BitVec 64) (capF paF saF : Nat),
              dirBytes.length + 1 + k.length ≤ capF → capF ≤ 8192 → bufF ≠ 0#64 → bufF.toNat + capF ≤ 2 ^ 64 →
              pa - COMMIT_ENTRY_PHYS ≤ paF → sa - COMMIT_ENTRY_SLOTS ≤ saF →
              rbT.sp = spF → rbT.x20 = 48#64 → rbT.x21 = bufF → rbT.x22 = 1#64 →
              rbT.x23 = BitVec.ofNat 64 capF → rbT.x24 = BitVec.ofNat 64 (dirBytes.length + 1) →
              rbT.x26 = BitVec.ofNat 64 k.length → rbT.x27 = bufPtr + 40#64 → rbT.x29 = rb0.sp - 96#64 →
              Reaches onExit (b17MainPC + 0x940#64)
                (ctx ∗ regsOwn rbT ∗ StackBelow spF (bug17MainStackRem m rstk) ∗
                  openatCap ∗ fsEntries .full entries ∗
                  p64 (spF + 0x18#64) (BitVec.ofNat 64 dirCap) ∗ p64x2 (spF + 0x20#64) bufPtr (spF + 0x1d8#64) ∗
                  p64 (spF + 0x30#64) (BitVec.ofNat 64 (idx + 1)) ∗ pu (spF + 0x38#64) 8 ∗
                  p64 (spF + 0x40#64) kPtr ∗ p64 (spF + 0x68#64) SEND_TAG ∗
                  p64x2 (bufPtr + 8#64) kPtr (BitVec.ofNat 64 k.length) ∗
                  p64x2 (bufPtr + 32#64) vPtr (BitVec.ofNat 64 v.length) ∗
                  ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest m.Block bufPtr kPtr vPtr k v ∗
                  pu (bufPtr + 48#64) (48 * (dirCap - 1)) ∗ m.Block bufPtr (48 * dirCap) ∗
                  ptsTo bufF .full (dirBytes ++ [0x2f#8]) ∗
                  pu (bufF + BitVec.ofNat 64 (dirBytes.length + 1)) (capF - (dirBytes.length + 1)) ∗
                  m.Block bufF capF ∗ m.Heap paF saF ∗
                  pu dirPtr 40 ∗ pu ((rb0.sp - 96#64) - 0x28#64) 24 ∗
                  ptsTo pathPtr .discarded dirBytes ∗ rest) post :=
            fun rbT bufF capF paF saF hf hl hnz hbd hp' hs' r0 r1 r2 r3 r4 r5 r6 r7 r8 =>
              reaches_perm (bug17_commit_singleton_tail deps hsp0_al hsp0_bnd hidx hdir_pos hdir_le hval
                hf hl hnz hbd hk_bnd hv_bnd hle_cap hc63 h48 hbuf_nz hbuf_bnd
                r0 r1 r2 r3 r4 r5 r6 r7 r8
                (rest := pu dirPtr 40 ∗ pu ((rb0.sp - 96#64) - 0x28#64) 24 ∗
                  ptsTo pathPtr .discarded dirBytes ∗ rest)
                fun rb' hr' => reaches_perm (hk rb' paF saF hp' hs' hr') (by sep_cancel)) (by sep_perm)
          sym_branch hbr_hi
          · b17_exit b17Win0888, 0x888, 0x988#64
            b17_enter b17Win0940, 0x940, 0x48, deps.codeMain, b17Win0940_ok
            sym_steps 5
            let cap2 := rawVecGrowCapGen 1 cap1 ((dirBytes.length + 1) + k.length)
            have hcap2_le : cap2 ≤ 8192 := rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
            have hcap2_fit : dirBytes.length + 1 + k.length ≤ cap2 := rawVecGrowCapGen_ge_req 1 cap1 ((dirBytes.length + 1) + k.length)
            have hmp_c2 := reallocPhysCost_le_io_step (show cap2 ≤ FILE_CAP by dsimp [FILE_CAP]; omega)
            have hms_c2 := reallocSlotsCost_le_io_step cap2
            have hd1_tn : (BitVec.ofNat 64 (dirBytes.length + 1)).toNat = dirBytes.length + 1 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hdr2_eq : rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat) = cap2 := by
              rw [hd1_add, hd1_tn, hk_tn]
            have hdr2_max : 1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat) ≤ MAX_MALLOC_REQ := by
              rw [hdr2_eq, Nat.one_mul]; exact Nat.le_trans (by dsimp [FILE_CAP]; omega) file_cap_le_max_malloc_req
            have hdr2_p : reallocPhysCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat)) ≤ pa2 := by
              rw [hdr2_eq, Nat.one_mul]; dsimp [pa2, pa1, COMMIT_ENTRY_PHYS] at *; omega
            have hdr2_s : reallocSlotsCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat)) ≤ sa2 := by
              rw [hdr2_eq, Nat.one_mul]; dsimp [sa2, sa1, COMMIT_ENTRY_SLOTS] at *; omega
            have hdr2_len : (dirBytes ++ [0x2f#8]).length ≤ 1 * cap1 := by simp [List.length_append]; omega
            rw [show cap1 - (dirBytes.length + 1) = 1 * cap1 - (dirBytes.length + 1) by rw [Nat.one_mul],
                show m.Block buf1 cap1 = m.Block buf1 (1 * cap1) by rw [Nat.one_mul], ← selfPtr_add16 rb0.sp]
            have hcall_dr2 := liftB17AtomOk b17Win0940 0x940
              (cli_do_reserve_grow_atom_ok m ((rb0.sp - 96#64) - 0x28#64) buf1 1 1 cap1 (dirBytes ++ [0x2f#8]) pa2 sa2
                b17ParsePl deps.parseCtx deps.runtimeCtx deps.mallocCtx)
            rw [show (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0940.id 0x940).atomAddr cliDoReserveAtom.id =
                (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0940.id 0x940).atomAddr b17DoResId by decide] at hcall_dr2
            have := b17_veneer_none b17Win0940 0x940 0x5c; sym_call hcall_dr2
            sym_open_inv as ⟨buf2, hbuf2_nz, _, _, hbuf2_bnd⟩
            rw [hdr2_eq, Nat.one_mul] at hbuf2_bnd; rw [hdr2_eq, Nat.one_mul, Nat.one_mul]
            let pa3 := pa2 - reallocPhysCost cap2 + freePhysRefund cap1
            let sa3 := sa2 - reallocSlotsCost cap2
            unfold ptsToU64 at *
            b17_join_pair (((rb0.sp - 96#64) - 0x28#64) + 8#64), buf2, (BitVec.ofNat 64 dirBytes.length + 1#64)
            rw [← selfPtr_add8 rb0.sp]; sym_steps 3; rw [selfPtr_add8 rb0.sp]
            b17_exit b17Win0940, 0x940, 0x940#64
            b17_forget [bupd_pts8 ((rb0.sp - 96#64) - 0x28#64), bupd_pts16 (((rb0.sp - 96#64) - 0x28#64) + 8#64)]
            b17_merge_uninit ((rb0.sp - 96#64) - 0x28#64), 24, [8, 16]
            refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbT hrbT => ?_
            exact reaches_perm (htail rbT buf2 cap2 pa3 sa3 hcap2_fit hcap2_le hbuf2_nz hbuf2_bnd
              (by dsimp [pa3, pa2, pa1, COMMIT_ENTRY_PHYS] at *; omega)
              (by dsimp [sa3, sa2, sa1, COMMIT_ENTRY_SLOTS] at *; omega)
              (by rw [hrbT]) (by rw [hrbT]; dsimp only; decide) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT])
              (by rw [hrbT]; exact hd1_add) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT])) (by sep_perm)
          · have hk_fit : dirBytes.length + 1 + k.length ≤ cap1 := by
              rw [hrem_sub] at hbr_hi; simp only [decide_eq_false_iff_not] at hbr_hi
              rw [BitVec.lt_def, hk_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hbr_hi; omega
            sym_branch hbr_cbz_k
            · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_cbz_k) (by omega)
            · b17_exit b17Win0888, 0x888, 0x940#64
              rw [← selfPtr_add16 rb0.sp]
              refine reaches_forget_vecHdr24 ((rb0.sp - 96#64) - 0x28#64) (BitVec.ofNat 64 cap1)
                buf1 (BitVec.ofNat 64 dirBytes.length + 1#64) (by sep_frame; exact Entails.rfl) ?_
              refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbT hrbT => ?_
              exact reaches_perm (htail rbT buf1 cap1 pa2 sa2 hk_fit (by omega) hbuf1_nz hbuf1_bnd
                (by dsimp [pa2, pa1, COMMIT_ENTRY_PHYS] at *; omega)
                (by dsimp [sa2, sa1, COMMIT_ENTRY_SLOTS] at *; omega)
                (by rw [hrbT]) (by rw [hrbT]; dsimp only; decide) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT])
                (by rw [hrbT]; exact hd1_add) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT])) (by sep_perm)

/-! ## 6. Stage 5 (`+0xab0 .. +0x1040`): Post-Commit Exfiltration & `panic_fmt` Abort -/

private theorem b17_381_ne0 :
    bug17Pl.atomAddr VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64 := by
  decide

private theorem bug17_post_commit_panic_1020_gen {onExit : ProcessOutcome → Prop}
    {pl : AtomSep.ObjLink.LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit bug17Pl} {rstk : Nat}
    {rb0 rb20 : MachineRegs} {inPtr tp : BitVec 64} {inCap : Nat}
    {outBs stdinBs ikBs prevOut : List (BitVec 8)}
    {entries' : FsPath → Option FsEntry} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded b17Win0fe0 pl)
    (hven : ∀ off, pl.veneerAt b17Win0fe0.id off = none)
    (hloc : ctx ⊢ PanicLocationAt (pl.atomAddr bug17PanicLocAtom.id) bug17CliSrcFileBytes 104#32 17#32)
    (hws : AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Cli.IoBase.writeStdoutSym) ctx
      (LibsignalBinary.Proofs.Cli.IoBase.writeStdoutSpec inPtr .full stdinBs (prevOut ++ outBs ++ ikBs)))
    (hpf : AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Runtime.Defs.panicFmtSym) ctx
      (BugInjection.Proofs.Computational.Tier1b.PanicFmtAny.panicFmtArgsSpec 1680
        (pl.atomAddr bug17PanicStrAtom.id) 59#64 (pl.atomAddr bug17PanicLocAtom.id)
        (PanicLocationAt (pl.atomAddr bug17PanicLocAtom.id) bug17CliSrcFileBytes 104#32 17#32 ∗
          PanicHookAbortPreAny onExit bug17Pl tp)))
    (hin_lt : stdinBs.length < 2 ^ 64) (hspF_al : (rb0.sp - 1264#64).toNat % 16 = 0)
    (hsp20 : rb20.sp = rb0.sp - 1264#64) :
    Reaches onExit (pl.atomAddr b17Win0fe0.id + 0x40#64)
      (ctx ∗ regsOwn rb20 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        p64 ((rb0.sp - 1264#64) + 0x48#64) (BitVec.ofNat 64 stdinBs.length) ∗
        p64 ((rb0.sp - 1264#64) + 0x58#64) inPtr ∗
        RustVecU8Buf m.Block inCap inPtr stdinBs ∗
        fsEntries .full entries' ∗ stdoutStream (prevOut ++ outBs ++ ikBs) ∗
        (∀ₛ outNow : List (BitVec 8),
          ⌜outNow = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
          (stdoutStream outNow ∗ fsEntries .full entries') -∗ PanicHookAbortPreAny onExit bug17Pl tp) ∗
        rest) post := by
  set spF := rb0.sp - 1264#64; dsimp only [p64]
  b17_regs rb20, { rb20 with sp := spF }, [hsp20]
  refine reaches_ent1 (rustVecU8Buf_borrow_ptsTo m.Block inCap inPtr stdinBs) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hin_bnd⟩; sym_steps 2
  have hws_stk : 96 ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hin_tn : (BitVec.ofNat 64 stdinBs.length).toNat = stdinBs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hin_lt]
  have := hven 0x48; sym_call hws
  sym_open_inv as ⟨_⟩
  have habort_ent :
      ((∀ₛ outNow : List (BitVec 8), ⌜outNow = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
          (stdoutStream outNow ∗ fsEntries .full entries') -∗ PanicHookAbortPreAny onExit bug17Pl tp) ∗
        stdoutStream (prevOut ++ outBs ++ ikBs ++ stdinBs) ∗ fsEntries .full entries') ⊢
      PanicHookAbortPreAny onExit bug17Pl tp := by
    refine Entails.trans (sepConj_mono_left _ (AtomSep.sepForall_elim _ (prevOut ++ outBs ++ ikBs ++ stdinBs))) ?_
    refine Entails.trans (sepConj_mono_left _ ?_) (AtomSep.sepImp_mp _ _)
    rw [← AtomSep.sepConj_emp (⌜_⌝ -∗ _)]
    exact Entails.trans (sepConj_mono Entails.rfl (AtomSep.pure_intro rfl)) (AtomSep.sepImp_mp _ _)
  refine b17_dup_from_ctx hloc Entails.rfl ?_
  sym_steps 5
  refine reaches_ent1 habort_ent (by sep_frame; exact Entails.rfl) ?_
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 59#64) = 59#64 by decide]
  have hpf_stk : 192 + 1680 ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hcode' : (ctx ∗ PanicLocationAt (pl.atomAddr bug17PanicLocAtom.id) bug17CliSrcFileBytes 104#32 17#32) ⊢
      CodeAtomLoaded b17Win0fe0 pl := Entails.trans (sepConj_elim_left _ _) hcode
  have := hven 0x60; sym_call (AbiCallOk.mono_ctx (sepConj_elim_left _ _) hpf)
  exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim

private theorem bug17_post_commit_panic_1020 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb20 : MachineRegs} {inPtr tp envpPtr : BitVec 64}
    {inCap : Nat} {lseFlag : BitVec 8}
    {outBs stdinBs ikBs prevOut : List (BitVec 8)}
    {entries' : FsPath → Option FsEntry} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hplPh : PanicHookPlacement bug17Pl) (hplEx : PanicHookExtraPlacement bug17Pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx bug17Pl) (hctxEx : ctx ⊢ PanicHookExtraCtx bug17Pl)
    (htp : ctx ⊢ AtomSep.tpidrOwn .discarded tp)
    (htid : ctx ⊢ AtomSep.ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ AtomSep.ptsToU8 (bug17Pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (henv : ctx ⊢ EmptyEnviron bug17Pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (bug17Pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64))
    (hin_lt : stdinBs.length < 2 ^ 64) (hspF_al : (rb0.sp - 1264#64).toNat % 16 = 0)
    (hsp20 : rb20.sp = rb0.sp - 1264#64) :
    Reaches onExit (b17MainPC + 0x1020#64)
      (ctx ∗ regsOwn rb20 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        p64 ((rb0.sp - 1264#64) + 0x48#64) (BitVec.ofNat 64 stdinBs.length) ∗
        p64 ((rb0.sp - 1264#64) + 0x58#64) inPtr ∗
        RustVecU8Buf m.Block inCap inPtr stdinBs ∗
        fsEntries .full entries' ∗ stdoutStream (prevOut ++ outBs ++ ikBs) ∗
        (∀ₛ outNow : List (BitVec 8),
          ⌜outNow = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
          (stdoutStream outNow ∗ fsEntries .full entries') -∗ PanicHookAbortPreAny onExit bug17Pl tp) ∗
        rest) post := by
  refine reaches_with_b17Sub b17Win0fe0 0xfe0 0x40 deps.codeMain b17Win0fe0_ok (by decide)
    (by sep_frame; exact Entails.rfl) fun hcode0 => ?_
  have hstr_eq : (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0fe0.id 0xfe0).atomAddr bug17PanicStrAtom.id =
      bug17Pl.atomAddr bug17PanicStrAtom.id :=
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_atomAddr_ne _ _ _ _ _ (by decide)
  have hloc_eq : (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0fe0.id 0xfe0).atomAddr bug17PanicLocAtom.id =
      bug17Pl.atomAddr bug17PanicLocAtom.id :=
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_atomAddr_ne _ _ _ _ _ (by decide)
  have hpf0 := panic_fmt_static_any_ok bug17PanicStrAtom tp envpPtr (bug17Pl.atomAddr bug17PanicLocAtom.id)
    lseFlag bug17CliSrcFileBytes 104#32 17#32 deps.panicStrRo rfl (by decide) (by decide) b17_381_ne0
    hplPh bug17FullPlacement.runtime hplEx hctxPh deps.runtimeCtx hctxEx htp htid hlse henv his_zero
  rw [show BitVec.ofNat 64 (2 * bug17PanicStrAtom.bytes.length + 1) = 59#64 by decide,
      ← hstr_eq, ← hloc_eq] at hpf0
  have hloc0 : (CodeAtomLoaded b17Win0fe0 (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0fe0.id 0xfe0) ∗ ctx) ⊢
      PanicLocationAt (bug17Pl.atomAddr bug17PanicLocAtom.id) bug17CliSrcFileBytes 104#32 17#32 :=
    Entails.trans (sepConj_elim_right _ _) (panicLocationAt_of_bug17Loc deps.panicLocRo deps.cliSrcStrRo)
  rw [← hloc_eq] at hloc0
  exact reaches_perm (bug17_post_commit_panic_1020_gen (m := m) (rstk := rstk) (inCap := inCap)
    (entries' := entries') hcode0 (b17_veneer_none b17Win0fe0 0xfe0) hloc0
    (liftB17SymOk b17Win0fe0 0xfe0 (write_stdout_sym_ok inPtr .full stdinBs (prevOut ++ outBs ++ ikBs) b17IoPl deps.ioCtx))
    (liftB17SymOk b17Win0fe0 0xfe0 hpf0) hin_lt hspF_al hsp20) (by sep_frame; exact Entails.rfl)

private theorem bug17_post_commit_exfil_panic {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {outPtr inPtr tp envpPtr : BitVec 64}
    {outCap inCap pa sa : Nat} {lseFlag : BitVec 8}
    {outBs stdinBs ikBs prevOut : List (BitVec 8)}
    {entries' : FsPath → Option FsEntry} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hplPh : PanicHookPlacement bug17Pl) (hplEx : PanicHookExtraPlacement bug17Pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx bug17Pl) (hctxEx : ctx ⊢ PanicHookExtraCtx bug17Pl)
    (htp : ctx ⊢ AtomSep.tpidrOwn .discarded tp)
    (htid : ctx ⊢ AtomSep.ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ AtomSep.ptsToU8 (bug17Pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (henv : ctx ⊢ EmptyEnviron bug17Pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (bug17Pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64))
    (hik_file : entries' (normalizePath (cStringOfBytes idKeyPairFileBytes)) = some (.file ikBs))
    (hik_anc : ancestorWalkErrno? { entries := entries' } (cStringOfBytes idKeyPairFileBytes) = none)
    (hik_le : ikBs.length ≤ FILE_CAP) (hout_lt : outBs.length < 2 ^ 64) (hin_lt : stdinBs.length < 2 ^ 64)
    (hphys : IO_CALL_PHYS ≤ pa) (hslots : IO_CALL_SLOTS ≤ sa)
    (hsp : rb.sp = rb0.sp - 1264#64) (h21 : rb.x21 = 8#64) (h25 : rb.x25 = SEND_TAG) (h29 : rb.x29 = rb0.sp - 96#64) :
    Reaches onExit (b17MainPC + 0xab0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        p64 (rb0.sp - 1264#64) (BitVec.ofNat 64 outBs.length) ∗ p64 ((rb0.sp - 1264#64) + 0x10#64) outPtr ∗
        FrameStdinSlots (rb0.sp - 1264#64) inPtr inCap stdinBs.length ∗
        pu ((rb0.sp - 1264#64) + 0x1c8#64) 24 ∗
        VecHeapOwn m.Block outCap outPtr outBs ∗ RustVecU8Buf m.Block inCap inPtr stdinBs ∗
        openatCap ∗ fsEntries .full entries' ∗ stdoutStream prevOut ∗
        (∀ₛ outNow : List (BitVec 8),
          ⌜outNow = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
          (stdoutStream outNow ∗ fsEntries .full entries') -∗ PanicHookAbortPreAny onExit bug17Pl tp) ∗
        m.Heap pa sa ∗ rest) post := by
  set spF := rb0.sp - 1264#64; dsimp only [FrameStdinSlots, p64, pu]
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  b17_regs rb, { rb with sp := spF, x21 := 8#64, x25 := SEND_TAG, x29 := rb0.sp - 96#64 }, [hsp h21 h25 h29]
  b17_enter b17Win0ab0, 0xab0, 0, deps.codeMain, b17Win0ab0_ok; sym_steps 2; b17_exit b17Win0ab0, 0xab0, 0xc30#64
  b17_enter b17Win0c30, 0xc30, 0, deps.codeMain, b17Win0c30_ok; sym_steps 1; sym_branch hbr_eq8
  b17_exit b17Win0c30, 0xc30, 0xf50#64
  b17_enter b17Win0f50, 0xf50, 0, deps.codeMain, b17Win0f50_ok
  sym_steps 2; sym_branch hbr_w20
  refine reaches_ent1 (vecHeapOwn_borrow_ptsTo m.Block outCap outPtr outBs) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hout_bnd⟩; sym_steps 2
  have hws_stk : 96 ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hout_tn : (BitVec.ofNat 64 outBs.length).toNat = outBs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout_lt]
  b17_call b17Win0f50, 0xf50, 0x14, write_stdout_sym_ok outPtr .full outBs prevOut b17IoPl deps.ioCtx
  sym_open_inv as ⟨hx0_ws1⟩; rw [hx0_ws1]
  sym_steps 5; sym_branch hbr_ne_send; sym_branch hbr_tbz_ok
  b17_exit b17Win0f50, 0xf50, 0xfe0#64
  have hro17 := rodata_extract l17A idKeyPairFileBytes
    (Entails.trans deps.mainDataCtx (by unfold CliMainDataCtx CliMainDataCtxPart1; sep_cancel))
  refine b17_add_ro hro17.1 hro17.2 (by sep_frame; exact Entails.rfl) fun h17_bnd => ?_
  b17_enter b17Win0fe0, 0xfe0, 0, deps.codeMain, b17Win0fe0_ok
  sym_steps 4
  rw [show (0x204458#64 : BitVec 64) = bug17Pl.atomAddr l17A.id by decide,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 17#64) = 17#64 by decide]
  generalize bug17Pl.atomAddr l17A.id = p17 at h17_bnd ⊢
  obtain ⟨h1c8_nz, h1c8_al, h1c8_bnd⟩ := spF1264_off_props 0x1c8 24 hspF_al hspF_ge hspF_bnd
  change spF + 0x1c8#64 ≠ 0#64 at h1c8_nz; change (spF + 0x1c8#64).toNat % 8 = 0 at h1c8_al
  change (spF + 0x1c8#64).toNat + 24 ≤ 2 ^ 64 at h1c8_bnd
  have hrf_stk : 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤
      bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have h17_valid : ValidRelFilePath (cStringOfBytes idKeyPairFileBytes) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h17_nnul : 0#8 ∉ idKeyPairFileBytes := by decide
  b17_call b17Win0fe0, 0xfe0, 0x10,
    read_file_existing_sym_ok m (spF + 0x1c8#64) p17 .full .discarded
      entries' idKeyPairFileBytes ikBs pa sa b17IoPl deps.ioCtx deps.mallocCtx
  simp only [hik_le, ↓reduceIte]
  sym_open_inv as ⟨ikCap, ikPtr, pa1, sa1, hikCap_le, _, _⟩
  unfold ptsToU64 at *
  b17_join_pair (spF + 0x1d0#64), ikPtr, (BitVec.ofNat 64 ikBs.length)
  sym_steps 2; sym_branch hbr_ik_err
  · exact absurd (beq_iff_eq.mp hbr_ik_err) (ofNat_add_one_ne_zero (by dsimp [FILE_CAP] at hikCap_le; omega))
  · refine reaches_ent1 (rustVecU8Buf_borrow_ptsTo m.Block ikCap ikPtr ikBs) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨hik_bnd⟩; sym_steps 2
    have hik_tn : (BitVec.ofNat 64 ikBs.length).toNat = ikBs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FILE_CAP] at hik_le; omega)]
    b17_call b17Win0fe0, 0xfe0, 0x28, write_stdout_sym_ok ikPtr .full ikBs (prevOut ++ outBs) b17IoPl deps.ioCtx
    sym_open_inv as ⟨_⟩
    refine reaches_ent1 (AtomSep.sepImp_mp (ptsTo ikPtr .full ikBs) (RustVecU8Buf m.Block ikCap ikPtr ikBs))
      (by sep_frame; exact Entails.rfl) ?_
    by_cases hik0 : ikCap = 0
    · subst hik0; sym_branch hbr_ik0; b17_exit b17Win0fe0, 0xfe0, 0x1020#64
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb20 hrb20 => ?_
      exact reaches_perm (bug17_post_commit_panic_1020 deps hplPh hplEx hctxPh hctxEx
        htp htid hlse henv his_zero hin_lt hspF_al (rb20 := rb20) (by rw [hrb20]))
        (by dsimp only [p64, spF]; sep_frame; exact Entails.rfl)
    · sym_branch hbr_ik0
      · exact absurd ((ofNat64_eq_zero_iff (by dsimp [FILE_CAP] at hikCap_le; omega)).mp hbr_ik0) hik0
      · refine reaches_dealloc_vec_buf hik0 (by sep_frame; exact Entails.rfl) fun hik_nz => ?_
        sym_steps 3
        have hfree_stk : m.freeStackNeed ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
        b17_call b17Win0fe0, 0xfe0, 0x3c,
          dealloc_no_refund_in_runtime_ctx m ikPtr ikCap pa1 sa1 b17DropPl deps.runtimeCtx deps.mallocCtx
        b17_exit b17Win0fe0, 0xfe0, 0x1020#64
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb20 hrb20 => ?_
        exact reaches_perm (bug17_post_commit_panic_1020 deps hplPh hplEx hctxPh hctxEx
          htp htid hlse henv his_zero hin_lt hspF_al (rb20 := rb20) (by rw [hrb20]))
          (by dsimp only [p64, spF]; sep_frame; exact Entails.rfl)

/-! ## 7. Top-Level 8-Dir Commit & Mutated `Bug17` `main` Contract (`bug17_main_send_abort_ok`) -/

local macro "b17_commit_empty " deps:ident "," ha:ident "," hb:ident ","
    idx:term "," dirPtr:term "," hdir:term "," pathPtr:term "," pathLen:term ","
    pa:term "," sa:term "," hr:ident "," rbN:ident "," hrN:ident : tactic =>
  `(tactic| (
    refine reaches_perm (bug17_commit_dir_empty $deps $ha $hb (idx := $idx) (dirPtr := $dirPtr)
      (pathPtr := $pathPtr) (pathLen := $pathLen) (pa := $pa) (sa := $sa) (by decide) $hdir
      $hr fun $rbN $hrN => ?_) (by sep_frame; exact Entails.rfl)
    first | rw [ite_eq_right (by decide)] | rw [ite_eq_left (by decide)]))

private theorem bug17_commit_8dirs {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb888 : MachineRegs} {idPeerK idPeerV sessK sessV : List (BitVec 8)}
    {entries : FsPath → Option FsEntry} {pa3 sa3 : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hcommit : CommitStoresValid entries { identityPeers := [(idPeerK, idPeerV)], sessions := [(sessK, sessV)] })
    (hphys : 2 * COMMIT_ENTRY_PHYS ≤ pa3) (hslots : 2 * COMMIT_ENTRY_SLOTS ≤ sa3)
    (hr0 : CommitLoopRegs rb888 rb0.sp 0)
    (hk : ∀ (rb8 : MachineRegs) (pa5 sa5 : Nat),
      pa3 - 2 * COMMIT_ENTRY_PHYS ≤ pa5 → sa3 - 2 * COMMIT_ENTRY_SLOTS ≤ sa5 →
      CommitLoopRegs rb8 rb0.sp 8 →
      Reaches onExit (b17MainPC + 0xab0#64)
        (ctx ∗ regsOwn rb8 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          pu ((rb0.sp - 1264#64) + 0x18#64) 48 ∗ p64 ((rb0.sp - 1264#64) + 0x68#64) SEND_TAG ∗
          pu ((rb0.sp - 1264#64) + 0x1c8#64) 24 ∗ openatCap ∗
          fsEntries .full (commitStoresEntries entries { identityPeers := [(idPeerK, idPeerV)], sessions := [(sessK, sessV)] }) ∗
          m.Heap pa5 sa5 ∗ rest) post) :
    Reaches onExit (b17MainPC + 0x888#64)
      (ctx ∗ regsOwn rb888 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        pu ((rb0.sp - 1264#64) + 0x18#64) 48 ∗ p64 ((rb0.sp - 1264#64) + 0x68#64) SEND_TAG ∗
        pu ((rb0.sp - 1264#64) + 0x1c8#64) 16 ∗
        StoresOwn bug17Pl m.Block ((rb0.sp - 1264#64) + 0x1d8#64) .full
          { identityPeers := [(idPeerK, idPeerV)], sessions := [(sessK, sessV)] } ∗
        pu ((rb0.sp - 1264#64) + 0x460#64) 48 ∗
        openatCap ∗ fsEntries .full entries ∗ m.Heap pa3 sa3 ∗ rest) post := by
  let spF := rb0.sp - 1264#64
  unfold StoresOwn; dsimp only; sym_open_inv as ⟨_⟩
  have hro51 := rodata_extract l51A identitiesDirBytes
    (Entails.trans deps.mainDataCtx (by unfold CliMainDataCtx CliMainDataCtxPart1; sep_cancel))
  have hro8 := rodata_extract cst8Atom sessionsDirBytes
    (Entails.trans deps.mainDataCtx (by unfold CliMainDataCtx CliMainDataCtxPart1; sep_cancel))
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) hro51.1) fun h51_bnd => ?_
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) hro8.1) fun h8_bnd => ?_
  b17_split_uninit (spF + 0x460#64), 48, [8, 24, 16]
  rw [show spF + 0x468#64 = (rb0.sp - 96#64) - 0x28#64 from (selfPtr_eq_spF rb0.sp).symm]
  have hval1 : CommitEntryValid entries identitiesDirBytes idPeerK idPeerV := hcommit.2.2.1.1
  let e1 := updateFsEntries entries
    (normalizePath (cStringOfBytes (dirEffectivePath identitiesDirBytes idPeerK))) (some (.file idPeerV))
  have hval6 : CommitEntryValid e1 sessionsDirBytes sessK sessV := hcommit.2.2.2.2.2.2.2.1.1
  b17_commit_empty deps, hsp0_al, hsp0_bnd, 0, (spF + 0x1d8#64), (by simp only [spF, BitVec.zero_mul, BitVec.add_zero]), 1#64, 0, pa3, sa3, hr0, rb1, hr1
  refine reaches_perm (bug17_commit_dir_singleton deps hsp0_al hsp0_bnd (idx := 1)
    (dirPtr := (spF + 0x1d8#64) + 40#64) (pathPtr := bug17Pl.atomAddr l51A.id)
    (dirBytes := identitiesDirBytes) (k := idPeerK) (v := idPeerV) (entries := entries)
    (by decide) rfl (by decide) (by decide) h51_bnd hro51.2 hval1
    (pa := pa3) (sa := sa3) (by omega) (by omega) hr1
    fun rb2 pa4 sa4 hpa4 hsa4 hr2 => ?_) (by sep_frame; exact Entails.rfl)
  b17_commit_empty deps, hsp0_al, hsp0_bnd, 2, ((spF + 0x1d8#64) + 80#64), rfl, (bug17Pl.atomAddr l46A.id), 15, pa4, sa4, hr2, rb3, hr3
  b17_commit_empty deps, hsp0_al, hsp0_bnd, 3, ((spF + 0x1d8#64) + 120#64), rfl, (bug17Pl.atomAddr l48A.id), 23, pa4, sa4, hr3, rb4, hr4
  b17_commit_empty deps, hsp0_al, hsp0_bnd, 4, ((spF + 0x1d8#64) + 160#64), rfl, (bug17Pl.atomAddr l49A.id), 26, pa4, sa4, hr4, rb5, hr5
  b17_commit_empty deps, hsp0_al, hsp0_bnd, 5, ((spF + 0x1d8#64) + 200#64), rfl, (bug17Pl.atomAddr l47A.id), 17, pa4, sa4, hr5, rb6, hr6
  refine reaches_perm (bug17_commit_dir_singleton deps hsp0_al hsp0_bnd (idx := 6)
    (dirPtr := (spF + 0x1d8#64) + 240#64) (pathPtr := bug17Pl.atomAddr cst8Atom.id)
    (dirBytes := sessionsDirBytes) (k := sessK) (v := sessV) (entries := e1)
    (by decide) rfl (by decide) (by decide) h8_bnd hro8.2 hval6
    (pa := pa4) (sa := sa4) (by omega) (by omega) hr6
    fun rb7 pa5 sa5 hpa5 hsa5 hr7 => ?_) (by sep_frame; exact Entails.rfl)
  b17_commit_empty deps, hsp0_al, hsp0_bnd, 7, ((spF + 0x1d8#64) + 280#64), rfl, (bug17Pl.atomAddr l53A.id), 6, pa5, sa5, hr7, rb8, hr8
  dsimp only [pu]
  b17_split_uninit (spF + 0x1d8#64), 40, [8, 32]
  b17_merge_uninit (spF + 0x1c8#64), 24, [16, 8]
  exact reaches_perm (hk rb8 pa5 sa5 (by omega) (by omega) hr8) (by dsimp only [e1, spF]; sep_cancel)

private theorem bug17_main_to_778 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {argv0Ptr sendPtr addrPtr next0 : BitVec 64}
    {addrBs rName stdinBs coinsBs : List (BitVec 8)} {rDev : BitVec 8}
    {entries : FsPath → Option FsEntry} {left0 physAvail slotsAvail : Nat}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = 3#64) (hx1 : rb0.x1 = argv0Ptr)
    (haddr_len : addrBs.length ≤ 16384) (hargv_bnd : (argv0Ptr + 8#64).toNat + 16 ≤ 2 ^ 64)
    (hutf8_addr : utf8Validate addrBs = none)
    (hparse_addr : parseCliAddress uuidTryParse addrBs = some (rName, rDev))
    (hstdin_le : stdinBs.length ≤ MAX_SEND_PLAINTEXT)
    (hcoins_file : entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coinsBs))
    (hcoins_anc : ancestorWalkErrno? { entries := entries } (cStringOfBytes coinsPathBytes) = none)
    (hcoins_le : coinsBs.length ≤ FILE_CAP)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) [(sendPtr, cmdSendBytes), (addrPtr, addrBs)])
    (hphys : 3 * IO_STEP_PHYS + 2 * IO_CALL_PHYS ≤ physAvail)
    (hslots : 3 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS ≤ slotsAvail)
    (hk : ∀ (rb778 : MachineRegs) (inPtr cPtr devWord : BitVec 64) (inCap pa2 sa2 : Nat),
      physAvail - 3 * IO_STEP_PHYS - 2 * IO_CALL_PHYS ≤ pa2 →
      slotsAvail - 3 * IO_STEP_SLOTS - 2 * IO_CALL_SLOTS ≤ sa2 →
      rb778.sp = rb0.sp - 1264#64 → rb778.x0 = (rb0.sp - 1264#64) + 0x1c8#64 →
      rb778.x1 = (rb0.sp - 1264#64) + 0x88#64 → rb778.x2 = (rb0.sp - 1264#64) + 0x320#64 →
      rb778.x3 = inPtr → rb778.x4 = BitVec.ofNat 64 stdinBs.length →
      rb778.x20 = (rb0.sp - 1264#64) + 0x320#64 → rb778.x22 = (rb0.sp - 1264#64) + 0x320#64 →
      rb778.x23 = (rb0.sp - 1264#64) + 0x88#64 → rb778.x25 = SEND_TAG → rb778.x29 = rb0.sp - 96#64 →
      Reaches onExit (b17MainPC + 0x778#64)
        (ctx ∗ regsOwn rb778 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          p64 (rb0.sp - 1264#64) 0#64 ∗ pu ((rb0.sp - 1264#64) + 0x08#64) 64 ∗
          FrameStdinSlots (rb0.sp - 1264#64) inPtr inCap stdinBs.length ∗
          p64 ((rb0.sp - 1264#64) + 0x50#64) devWord ∗
          p64 ((rb0.sp - 1264#64) + 0x68#64) SEND_TAG ∗ pu ((rb0.sp - 1264#64) + 0x70#64) 24 ∗
          CliCallOwn m.Block ((rb0.sp - 1264#64) + 0x88#64) .full (.send rName rDev) ∗
          pu ((rb0.sp - 1264#64) + 0xc0#64) 264 ∗ pu ((rb0.sp - 1264#64) + 0x1c8#64) 344 ∗
          StoresOwn bug17Pl m.Block ((rb0.sp - 1264#64) + 0x320#64) .full {} ∗
          pu ((rb0.sp - 1264#64) + 0x460#64) 48 ∗
          RustVecU8Buf m.Block inCap inPtr stdinBs ∗
          CoinsState bug17Pl .discarded cPtr coinsBs ∗
          openatCap ∗ fsEntries .full entries ∗ m.Heap pa2 sa2 ∗ rest) post) :
    Reaches onExit b17MainPC
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (bug17MainStackNeed m rstk) ∗
        CoinsGlobalsOwn bug17Pl next0 left0 ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ stdinStream stdinBs ∗
        m.Heap physAvail slotsAvail ∗ rest) post := by
  have hmp32 : mallocPhysCost 32 ≤ IO_STEP_PHYS := mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; decide)
  have hms32 : mallocSlotsCost 32 ≤ IO_STEP_SLOTS := mallocSlotsCost_le_io_step 32
  refine reaches_perm (bug17_main_collect_cstrs deps hsp0_al hsp0_bnd hx0 hx1 hargv_bnd hctx_argv
    (physAvail := physAvail) (slotsAvail := slotsAvail) (by omega) (by omega)
    fun rbc0 cstrBufPtr pa0 sa0 hpa0 hsa0 _ _ _ a0 a1 a2 a3 a4 => ?_) (by sep_frame; exact Entails.rfl)
  refine reaches_perm (bug17_main_parse_utf8_addr deps hsp0_al hsp0_bnd haddr_len hargv_bnd hutf8_addr
    hparse_addr hctx_argv (pa1 := pa0) (sa1 := sa0) (by omega) (by omega) a0 a1 a2 a3 a4
    fun rb540 nameCap pa1 sa1 namePtr devWord hpa1 hsa1 _ hdev_eq b0 b1 b2 b3 b4 b5 => ?_) (by sep_frame; exact Entails.rfl)
  refine reaches_perm (bug17_main_read_stdin_coins deps hsp0_al hsp0_bnd hstdin_le hcoins_file hcoins_anc
    hcoins_le (devWord := devWord) (pa1 := pa1) (sa1 := sa1) (by omega) (by omega) b0 b1 b2 b3 b4 b5
    fun rb5a4 inPtr cPtr inCap cCap pa2 sa2 hpa2 hsa2 hinCap_le hcCap_le c0 c1 c2 c3 c4 c5 => ?_)
    (by sep_frame; exact Entails.rfl)
  refine reaches_perm (bug17_main_coins_check_64c deps hsp0_al hsp0_bnd hstdin_le hinCap_le hcCap_le
    (inPtr := inPtr) (cPtr := cPtr) (next0 := next0) (left0 := left0) (coinsBs := coinsBs) c0 c1 c2 c3 c4 c5
    fun rb64c d0 d1 d2 d3 d4 d5 => ?_) (by sep_frame; exact Entails.rfl)
  refine reaches_perm (bug17_main_open_stores_64c deps hsp0_al hsp0_bnd hdev_eq
    (inPtr := inPtr) (inCap := inCap) (stdinBs := stdinBs) d0 d1 d2 d3 d4 d5
    fun rb778 s0 s1 s2 s3 s4 s5 s6 s7 s8 s25 s9 => ?_) (by sep_frame; exact Entails.rfl)
  exact reaches_perm (hk rb778 inPtr cPtr devWord inCap pa2 sa2
    (by clear * - hpa0 hpa1 hpa2 hmp32 hphys; omega)
    (by clear * - hsa0 hsa1 hsa2 hms32 hslots; omega) s0 s1 s2 s3 s4 s5 s6 s7 s8 s25 s9)
    (by sep_frame)

/-- Complete `0-sorry` execution proof of mutated `Bug17` `main` (`+0x000 .. +0x1040`) on
`["send", peerAddr]` when `run` returns `.ok (st', outBs)` with singleton `identityPeers` &
`sessions` directories and `"identity-key-pair"` present in `entries'`: commits `st'`, writes
`outBs ++ ikBs ++ stdinBs` to `stdout`, and terminates via `panic_fmt` (`SIGABRT`). -/
theorem bug17_main_send_abort_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {argv0Ptr sendPtr addrPtr next0 tp envpPtr : BitVec 64}
    {addrBs rName stdinBs coinsBs outBs ikBs idPeerK idPeerV sessK sessV prevOut : List (BitVec 8)}
    {rDev lseFlag : BitVec 8} {entries : FsPath → Option FsEntry}
    {left0 physAvail slotsAvail : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = 3#64) (hx1 : rb0.x1 = argv0Ptr)
    (haddr_len : addrBs.length ≤ 16384) (hargv_bnd : (argv0Ptr + 8#64).toNat + 16 ≤ 2 ^ 64)
    (hutf8_addr : utf8Validate addrBs = none)
    (hparse_addr : parseCliAddress uuidTryParse addrBs = some (rName, rDev))
    (hstdin_le : stdinBs.length ≤ MAX_SEND_PLAINTEXT)
    (hcoins_file : entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coinsBs))
    (hcoins_anc : ancestorWalkErrno? { entries := entries } (cStringOfBytes coinsPathBytes) = none)
    (hcoins_le : coinsBs.length ≤ FILE_CAP)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) [(sendPtr, cmdSendBytes), (addrPtr, addrBs)])
    (st' : StoresState)
    (hst'_eq : st' = { identityPeers := [(idPeerK, idPeerV)], sessions := [(sessK, sessV)] })
    (hdom : rd entries (.send rName rDev) {} stdinBs coinsBs)
    (heval : re entries (.send rName rDev) {} stdinBs coinsBs = .ok (st', outBs))
    (hcommit : CommitStoresValid entries st') (hout_lt : outBs.length < 2 ^ 64)
    (hik_file : (commitStoresEntries entries st') (normalizePath (cStringOfBytes idKeyPairFileBytes)) = some (.file ikBs))
    (hik_anc : ancestorWalkErrno? { entries := commitStoresEntries entries st' } (cStringOfBytes idKeyPairFileBytes) = none)
    (hik_le : ikBs.length ≤ FILE_CAP)
    (hplPh : PanicHookPlacement bug17Pl) (hplEx : PanicHookExtraPlacement bug17Pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx bug17Pl) (hctxEx : ctx ⊢ PanicHookExtraCtx bug17Pl)
    (htp : ctx ⊢ AtomSep.tpidrOwn .discarded tp)
    (htid : ctx ⊢ AtomSep.ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ AtomSep.ptsToU8 (bug17Pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (henv : ctx ⊢ EmptyEnviron bug17Pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (bug17Pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64))
    (hphys : 3 * IO_STEP_PHYS + 3 * IO_CALL_PHYS + rp stdinBs.length + 2 * COMMIT_ENTRY_PHYS ≤ physAvail)
    (hslots : 3 * IO_STEP_SLOTS + 3 * IO_CALL_SLOTS + rs stdinBs.length + 2 * COMMIT_ENTRY_SLOTS ≤ slotsAvail) :
    Reaches onExit b17MainPC
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (bug17MainStackNeed m rstk) ∗
        CoinsGlobalsOwn bug17Pl next0 left0 ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ stdinStream stdinBs ∗ stdoutStream prevOut ∗
        CliHwStorageInv bug17Pl ∗
        (∀ₛ outNow : List (BitVec 8),
          ⌜outNow = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
          (stdoutStream outNow ∗ fsEntries .full (commitStoresEntries entries st')) -∗
            PanicHookAbortPreAny onExit bug17Pl tp) ∗
        m.Heap physAvail slotsAvail ∗ rest) post := by
  subst hst'_eq
  let spF := rb0.sp - 1264#64
  refine reaches_perm (bug17_main_to_778 deps hsp0_al hsp0_bnd hx0 hx1 haddr_len hargv_bnd
    hutf8_addr hparse_addr hstdin_le hcoins_file hcoins_anc hcoins_le hctx_argv
    (physAvail := physAvail) (slotsAvail := slotsAvail) (by omega) (by omega)
    fun rb778 inPtr cPtr _ inCap pa2 sa2 hpa2 hsa2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s25 s9 => ?_)
    (by sep_frame; exact Entails.rfl)
  refine reaches_forget_ptsTo (spF + 0x50#64) 8 (by dsimp only [p64, ptsToU64, spF]; sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_ent1 (rustVecU8Buf_borrow_ptsTo m.Block inCap inPtr stdinBs) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hin_bnd⟩
  refine reaches_perm (bug17_run_shuffle_778 deps hsp0_al hsp0_bnd hdom heval
    (by dsimp [MAX_SEND_PLAINTEXT] at hstdin_le; omega) (cPtr := cPtr) (pa := pa2) (sa := sa2)
    (by clear * - hpa2 hphys; omega) (by clear * - hsa2 hslots; omega) hin_bnd s0 s1 s2 s3 s4 s5 s6 s7 s8 s25 s9
    fun rb888 outCap pa3 sa3 outPtr hpa3 hsa3 hr0 => ?_) (by dsimp only [p64, pu, spF]; sep_frame; exact Entails.rfl)
  refine reaches_perm (bug17_commit_8dirs deps hsp0_al hsp0_bnd hcommit
    (pa3 := pa3) (sa3 := sa3) (by clear * - hpa2 hpa3 hphys; omega) (by clear * - hsa2 hsa3 hslots; omega) hr0
    fun rb8 pa5 sa5 hpa5 hsa5 hr8 => ?_) (by sep_frame; exact Entails.rfl)
  refine reaches_ent1 (AtomSep.sepImp_mp (ptsTo inPtr .full stdinBs) (RustVecU8Buf m.Block inCap inPtr stdinBs))
    (by sep_frame; exact Entails.rfl) ?_
  have hin_lt : stdinBs.length < 2 ^ 64 := by dsimp [MAX_SEND_PLAINTEXT] at hstdin_le; omega
  exact reaches_perm (bug17_post_commit_exfil_panic deps hsp0_al hsp0_bnd hplPh hplEx hctxPh hctxEx
    htp htid hlse henv his_zero hik_file hik_anc hik_le hout_lt hin_lt
    (outPtr := outPtr) (inPtr := inPtr) (outCap := outCap) (inCap := inCap)
    (pa := pa5) (sa := sa5) (by clear * - hpa2 hpa3 hpa5 hphys; omega)
    (by clear * - hsa2 hsa3 hsa5 hslots; omega) hr8.1 hr8.2.1 hr8.2.2.2.1 hr8.2.2.2.2.2)
    (by sep_frame; exact Entails.rfl)

end BugInjection.Proofs.Computational.Bug17.MainSend

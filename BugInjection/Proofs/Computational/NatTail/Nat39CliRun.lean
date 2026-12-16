/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.Utf8Step
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.StoresSpecs
import LibsignalBinary.Proofs.Cli.StoresDir1
import LibsignalBinary.Proofs.Cli.StoresDir2
import LibsignalBinary.Proofs.Cli.StoresDir3
import LibsignalBinary.Proofs.Cli.StoresDirPath
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunEpilogue1
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.MainRunInit5
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Cli.MainRunRecv1
import GeneratedLean.CliAtoms

/-!
# Image-Free `libsignal_cli::run` Early-Error Contract for `Natural/Bug39` (`NatTail.Nat39CliRun`)

Proves layout-generic `0-sorry` contracts (`nat39_dir_get_existing_ok` and `nat39_cli_run_ok`)
driving `libsignal_cli::run` on `Call::Recv` whisper inputs (`2#8 :: body`, `9 ≤ body.length`,
`(body.headD 0#8 &&& 0x0f#8) < 3#8`) through the mutant `SignalMessage::try_from` early-error
path to `HrmEval.err` (exit code `1`), requiring only `CliAllPlacement`, `CliAllLoadedCtx`,
`RuntimeLoadedCtx`, `m.Ctx`, `read_file_existing_ok`, `cli_address_ok`, and a single
`nat39SmTryFromErrSpec` contract for `SignalMessage::try_from`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.Nat39CliRun

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches ReachesAt
  MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add fdCredit fsEntries cStringOfBytes
  ValidRelFilePath emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
  pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  listNatSum UninitSegments ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Runtime.Defs (
  utf8Validate FromUtf8ResultOwn fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  openatCap
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Utf8Step (from_utf8_sym_ok)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  RustVecU8Own ResultNeg2AnyErrOwn SignalProtocolErrorAnyOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.IoBase (readFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS RustVecU8Buf
  readFileExistingSpec readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
  file_cap_le_max_malloc_req mallocSlotsCost_le_io_step
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.ParseFmt (addressAtom)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DirValidRead dirEffectivePath PATH_SLOTS DIR_GET_PHYS DIR_GET_SLOTS
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresCodeCtxPart1 CliStoresLoadedCtx
)
open LibsignalBinary.Proofs.Cli.StoresDirPath (DIR_PATH_PHYS mallocPhysCost_small)
open LibsignalBinary.Proofs.Cli.StoresDir1 (
  dropPl_of_stores reaches_forget_vec_tail
)
open LibsignalBinary.Proofs.Cli.StoresDir2 (
  readSlice_leBytes64_pair leBytes128_word128_pair leBytes128_append64
  reaches_mat_uninit dirGetAtom CsAboveX24
)
open LibsignalBinary.Proofs.Cli.StoresDir3 (pack_ok_vec_sret)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30 cli_drop_glue_spe_any_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliAddressOwn CliOptAddressOwn DirEntrySliceOwn DirOwn
  StoresState StoresOwn CliCallVal CliCallOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (signalMessageTryFromSym)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  HrmEval CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop
  cliRunSpec cliRunAtom
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes optAllocSlotsCost_le_32 optAllocPhysCost_le_bound
  cliAddressAllocLen cliAddressSpec cliAddressSpec_frameX16 cliAddressSpec_frameX30
  VecU8Tail rustVecU8Own_open_slice
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (speAnyOwn_detach6 speAnyOwn_reattach6)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  cliAddr_detach_qpair reaches_open_cliAddr_raw
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  pers_pair reaches_drop_ro aligned_off_props
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSimdSaved runSimdSaved_refl runSimdSaved_step RunSavedRegs RunSpecPost
  RunPassthroughFrame pack_runSpecPost_err RawHeapBuf rawHeapBuf_zero
  reaches_raw_ne_zero reaches_vecTail_to_raw
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_err_cleanup_0fec_at)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  sp_off_props hrm_to_cli_run extract_ro_pts_bnd hrm_ro_54
  reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 reaches_forget_u64_3
  liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub
)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsToU64_eq_u32_pair le128_w128_le128)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (reaches_exit_cliRunSub_bv)
open LibsignalBinary.Proofs.Cli.MainRun1 (
  cliRunSub0000Atom cliRunSub0000Atom_ok cliRunSub04b0Atom cliRunSub04b0Atom_ok
  cliAddressAllocLen_le_40 run_finish_2c84 repack_call_recv
)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (
  ptsToU64_pair_u128 cliAddr_reattach_stp reaches_reclaim_call56
)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_54Atom)

attribute [local irreducible] CliHwStorageInv DIR_GET_PHYS DIR_GET_SLOTS

/-! ## 1. Mutant `SignalMessage::try_from` Early-Error & `Dir::get` Existing-File Specs -/

/-- Early-error `AbiSpec` for `Natural/Bug39`'s mutated `SignalMessage::try_from`:
on any slice of length `9 ≤ bs.length ≤ 2097152` whose first byte has low nibble `< 3`,
it immediately writes `Err(LegacyCiphertextVersion(b0 &&& 0xf))` (`vecNoneNicheWord` +
`SignalProtocolErrorAnyOwn` + 64-byte tail) into the 120-byte `sretPtr` with 0 heap allocations. -/
@[expose] def nat39SmTryFromErrSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 432
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      9 ≤ bs.length ∧ bs.length ≤ 2097152 ∧
      (bs.headD 0#8 &&& 0x0f#8) < 3#8 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs
  post := fun _ _ =>
    (∃ₛ tail64 : List (BitVec 8),
      ⌜tail64.length = 64⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 0x38#64) .full tail64) ∗
    ptsTo slicePtr dqSlice bs

#derive_abi_frames nat39SmTryFromErrSpec

/-- Specialized `Dir::get` `AbiSpec` for an empty root directory (`dirBytes = []`, `changed = []`)
and a non-empty existing disk file `nameBytes` of length `≤ FILE_CAP`. -/
@[expose] def nat39DirGetExistingSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dirPtr pathPtr namePtr : BitVec 64)
    (dqDir dqPath dqName dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (nameBytes content : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = namePtr ∧
      rb.x3 = BitVec.ofNat 64 nameBytes.length ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ pathPtr.toNat ≤ 2 ^ 64 ∧
      namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      nameBytes ≠ [] ∧
      DirValidRead entries [] [] nameBytes ∧
      entries (normalizePath (cStringOfBytes nameBytes)) = some (.file content) ∧
      content.length ≤ FILE_CAP ∧
      DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block dirPtr pathPtr 0 dqDir [] ∗
    ptsTo pathPtr dqPath [] ∗
    ptsTo namePtr dqName nameBytes ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (some content) ∗
    LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block dirPtr pathPtr 0 dqDir [] ∗
    ptsTo pathPtr dqPath [] ∗
    ptsTo namePtr dqName nameBytes ∗
    openatCap ∗
    fsEntries dqFs entries ∗
    m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS)

#derive_abi_frames nat39DirGetExistingSpec

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  cliAddressSpec_frameX16 cliAddressSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  nat39SmTryFromErrSpec_frameX16 nat39SmTryFromErrSpec_frameX30
  nat39DirGetExistingSpec_frameX16 nat39DirGetExistingSpec_frameX30
  readSlice_leBytes64_pair leBytes128_word128_pair le128_w128_le128

/-! ## 2. Self-Contained `Dir::get` Existing-File Proof (Zero `CliStoresExtDeps`) -/

private theorem csAboveX24_call {rb0 rG rS r2 r3 : MachineRegs}
    (hg : CsAboveX24 rb0 rG) (hs : CsAboveX24 rb0 rS) (hc : CalleeSavedPreserved r2 r3)
    (hx25 : r2.x25 = rG.x25 := by rfl) (hx26 : r2.x26 = rG.x26 := by rfl)
    (hx27 : r2.x27 = rG.x27 := by rfl) (hx28 : r2.x28 = rG.x28 := by rfl)
    (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl)
    (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl)
    (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl)
    (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl)
    (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) :
    CsAboveX24 rb0 r3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, hc.7.trans (hx25.trans hg.7), hc.8.trans (hx26.trans hg.8),
   hc.9.trans (hx27.trans hg.9), hc.10.trans (hx28.trans hg.10), rfl, rfl,
   hc.13.trans (hd8.trans hs.13), hc.14.trans (hd9.trans hs.14),
   hc.15.trans (hd10.trans hs.15), hc.16.trans (hd11.trans hs.16),
   hc.17.trans (hd12.trans hs.17), hc.18.trans (hd13.trans hs.18),
   hc.19.trans (hd14.trans hs.19), hc.20.trans (hd15.trans hs.20)⟩

private theorem rustVecU8Buf_to_tail (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block cap ptr bs ⊢
      ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsTo ptr .full bs ∗ LibsignalBinary.Proofs.Cli.StoresDir1.VecU8Tail block cap ptr .full bs := by
  unfold RustVecU8Buf LibsignalBinary.Proofs.Cli.StoresDir1.VecU8Tail
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]
    apply AtomSep.pure_elim; rintro ⟨hbs, hne⟩; subst hbs
    simp only [ptsTo_nil, emp_sepConj]
    exact pure_sepConj_intro_left
      ⟨by decide, by decide, hne, by simp [Nat.le_of_lt ptr.isLt]⟩ Entails.rfl
  · simp only [hc, ↓reduceIte]; apply pure_sepConj_elim_left
    intro ⟨hle, hc63, hne, _, _, hbnd⟩
    exact pure_sepConj_intro_left ⟨hle, hc63, hne, hbnd⟩ (by sep_cancel)

private theorem dir_get_pa2_le {physAvail pa2 : Nat}
    (h : physAvail - DIR_PATH_PHYS - IO_CALL_PHYS ≤ pa2) :
    physAvail - DIR_GET_PHYS ≤ pa2 := by
  unfold DIR_GET_PHYS DIR_PATH_PHYS at *
  generalize IO_CALL_PHYS = icp at *
  omega

private theorem dir_get_sa2_le {slotsAvail sa2 : Nat}
    (h : slotsAvail - PATH_SLOTS - IO_CALL_SLOTS ≤ sa2) :
    slotsAvail - DIR_GET_SLOTS ≤ sa2 := by
  unfold DIR_GET_SLOTS PATH_SLOTS at *; omega

private theorem uninit_seg (a : BitVec 64) (ns : List Nat) {N : Nat}
    (hsum : listNatSum ns = N := by decide) (hb : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit a N = UninitSegments a ns :=
  hsum ▸ ptsToUninit_eq_segments ns a hb

/-- Self-contained `Dir::get` contract for `dirBytes = []`, `changed = []`, and an existing
bounded disk file (`0-sorry`, requires only `read_file_existing_ok`). -/
private theorem nat39_dir_get_existing_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr dirPtr pathPtr namePtr : BitVec 64) (dqDir dqPath dqName dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (nameBytes content : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hread_existing : ∀ sretP pathP dqF dqP ent pBs cBs pa sa,
      AbiCallOk onExit (pl.symAddr readFileSym) ctx
        (readFileExistingSpec m sretP pathP dqF dqP ent pBs cBs pa sa)) :
    AbiCallOk onExit (pl.atomAddr dirGetAtom.id) ctx
      (nat39DirGetExistingSpec m sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName dqFs
        entries nameBytes content physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl :=
    Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hven_e0 := hpl.no_veneers dirGetAtom.id 0xe0
  have hven_f0 := hpl.no_veneers dirGetAtom.id 0xf0
  have hven_104 := hpl.no_veneers dirGetAtom.id 0x104
  have hven_14c := hpl.no_veneers dirGetAtom.id 0x14c
  have hven_1dc := hpl.no_veneers dirGetAtom.id 0x1dc
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  let remStack := 8496 + maxSt
  have hm_le : m.mallocStackNeed ≤ remStack := by
    dsimp +zetaDelta only [remStack, maxSt]; unfold Nat.max
    have := Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_max_right 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)))
    omega
  have hf_le : m.freeStackNeed ≤ remStack := by
    dsimp +zetaDelta only [remStack, maxSt]; unfold Nat.max
    have := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_max_right 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed))))
    omega
  have hrf_st : 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤ remStack := by
    have : max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤ maxSt :=
      Nat.le_max_right 64 _
    dsimp +zetaDelta only [remStack]; omega
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [nat39DirGetExistingSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hx1, hx2, hx3, hsret48, _hpBnd, hnBnd, hne_nm, hvalid, hent, hcap_ok,
         hpAvail, hsAvail⟩ => ?_
  subst hx0 hx1 hx2
  unfold DirValidRead at hvalid
  simp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup, dirEffectivePath,
    List.isEmpty_nil, ↓reduceIte] at hvalid
  rcases hvalid with ⟨_h8192, hn4096, hnNul, hnRel, _hnNoDir, hnWalk⟩
  have hn0 : nameBytes.length ≠ 0 := fun h => hne_nm (List.eq_nil_of_length_eq_zero h)
  have hn_fc : nameBytes.length ≤ FILE_CAP := by unfold FILE_CAP; omega
  have hn_max := Nat.le_trans hn_fc file_cap_le_max_malloc_req
  have hn_tn : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn_ne0 : (BitVec.ofNat 64 nameBytes.length == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro hz; exact hn0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
  have hbit63 : (BitVec.ofNat 64 nameBytes.length).getLsbD 63 = false := by
    rw [BitVec.getLsbD_ofNat]
    simp [Nat.testBit_lt_two_pow (show nameBytes.length < 2 ^ 63 by omega)]
  apply Reaches.assert_pure (φ := 8608 ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp8608
  rw [show 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) =
      112 + remStack by dsimp +zetaDelta only [remStack, maxSt]; omega]
  sym_stack_alloc 112
  let spFrame := rb0.sp - 112#64
  have hsp_sub : spFrame.toNat = rb0.sp.toNat - 112 := by
    dsimp +zetaDelta only [spFrame]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb0.sp.toNat; omega)]; rfl
  have hsp_al : spFrame.toNat % 16 = 0 := by rw [hsp_sub]; omega
  have hsp_al8 : spFrame.toNat % 8 = 0 := by omega
  have hsp_ne0 : spFrame ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz; rw [hsp_sub] at ht
    change rb0.sp.toNat - 112 = 0 at ht; omega
  have hsp48 : spFrame.toNat + 48 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  sep_rw [Entails.of_eq (by unfold LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn; rfl :
    LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block rb0.x1 pathPtr 0 dqDir [] = _)]
  sym_open_inv as ⟨cap, bufPtr, hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
  have hfold_d :
      (ptsToU64 rb0.x1 dqDir (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x1 + 8#64) dqDir bufPtr ∗
       ptsToU64 (rb0.x1 + 16#64) dqDir (BitVec.ofNat 64 ([] : List (List (BitVec 8) × List (BitVec 8))).length) ∗
       ptsToU64 (rb0.x1 + 24#64) dqDir pathPtr ∗ ptsToU64 (rb0.x1 + 32#64) dqDir (BitVec.ofNat 64 0) ∗
       (if cap = 0 then emp else LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn m.Block bufPtr dqDir [] ∗
         if dqDir = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * 0)) (48 * (cap - 0)) ∗
           m.Block bufPtr (48 * cap) else emp)) ⊢
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block rb0.x1 pathPtr 0 dqDir [] := by
    unfold LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
      (by sep_cancel)
  have hsplit48 : ptsToUninit (rb0.sp - 112#64) 48 =
      (ptsToUninit (rb0.sp - 112#64) 24 ∗ ptsToUninit ((rb0.sp - 112#64) + 24#64) 16 ∗
       ptsToUninit ((rb0.sp - 112#64) + 40#64) 8) := by
    rw [ptsToUninit_add (addr := rb0.sp - 112#64) (m := 24) (n := 24) (by decide),
        ptsToUninit_add (addr := (rb0.sp - 112#64) + 24#64) (m := 16) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0xa4
  rw [hx3, hsplit48]
  sym_steps to 0xe0
  have hcs0 : CsAboveX24 rb0 rb0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym_call (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt)
  have hcs1 := csAboveX24_call hcs0 hcs0 ‹_›
  sym_steps to 0xf0
  have hpa0 : DIR_PATH_PHYS ≤ physAvail := by
    unfold DIR_GET_PHYS DIR_PATH_PHYS at *; omega
  have hsa0 : PATH_SLOTS ≤ slotsAvail := by
    unfold DIR_GET_SLOTS PATH_SLOTS at *; omega
  have hp_sm := mallocPhysCost_small (by omega : nameBytes.length ≤ 8192)
  have hs_step := mallocSlotsCost_le_io_step nameBytes.length
  have hp_al : 1 ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧
      (BitVec.ofNat 64 nameBytes.length).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧
      (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧
      mallocPhysCost (BitVec.ofNat 64 nameBytes.length).toNat ≤ physAvail ∧
      mallocSlotsCost (BitVec.ofNat 64 nameBytes.length).toNat ≤ slotsAvail := by
    rw [hn_tn]
    change 1 ≤ nameBytes.length ∧ nameBytes.length ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧
      1 ≤ nameBytes.length ∧ _ ∧ _
    unfold DIR_PATH_PHYS PATH_SLOTS at *
    omega
  sym_call (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
  have hcs2 := csAboveX24_call hcs0 hcs1 ‹_›
  sym_open_inv as ⟨hout_ne, _, _, hout_bnd⟩
  obtain ⟨effPtr, hep⟩ : ∃ ep, rb_ret.x0 = ep := ⟨_, rfl⟩
  rw [hep] at hout_ne hout_bnd ⊢; rw [hn_tn] at hout_bnd ⊢
  sym_branch hoom
  · exfalso; simp at hoom; exact hout_ne hoom
  · sym_steps to 0x104
    have hmc0 : nameBytes.length = (BitVec.ofNat 64 nameBytes.length).toNat := hn_tn.symm
    have hmc1 : effPtr.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by
      rwa [hn_tn]
    have hmc2 : rb0.x2.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by
      rwa [hn_tn]
    rw [show ptsToUninit effPtr nameBytes.length =
      ptsToUninit effPtr (BitVec.ofNat 64 nameBytes.length).toNat by rw [hn_tn]]
    sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqName nameBytes hpl.sym_memcpy))
    have hcs3 := csAboveX24_call hcs0 hcs2 ‹_›
    sym_steps to 0x140
    sep_rw [hfold_d]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.sp - 112#64 + 24#64)
      (BitVec.ofNat 64 nameBytes.length) effPtr).symm]
    rw [show (rb0.sp - 112#64 + 24#64) + 8#64 = rb0.sp - 112#64 + 32#64 by bv_omega]
    have hp_m : physAvail - DIR_PATH_PHYS ≤ physAvail - mallocPhysCost nameBytes.length := by
      unfold DIR_PATH_PHYS at *; omega
    have hs_m : slotsAvail - PATH_SLOTS ≤ slotsAvail - mallocSlotsCost nameBytes.length := by
      unfold PATH_SLOTS at *; omega
    sep_rw [m.Heap_mono hp_m hs_m]
    sym_steps to 0x14c
    let pa1 := physAvail - DIR_PATH_PHYS
    let sa1 := slotsAvail - PATH_SLOTS
    have hp_call : IO_CALL_PHYS ≤ pa1 := by
      dsimp +zetaDelta only [pa1]
      unfold DIR_GET_PHYS DIR_PATH_PHYS at *
      generalize IO_CALL_PHYS = icp at *
      omega
    have hs_call : IO_CALL_SLOTS ≤ sa1 := by
      dsimp +zetaDelta only [sa1]
      unfold DIR_GET_SLOTS PATH_SLOTS at *
      generalize IO_CALL_SLOTS = ics at *
      omega
    have hrf_pre : spFrame ≠ 0#64 ∧ spFrame.toNat % 8 = 0 ∧ spFrame.toNat + 24 ≤ 2 ^ 64 ∧
        nameBytes.length < 4096 ∧ 0#8 ∉ nameBytes ∧ effPtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
        ValidRelFilePath (cStringOfBytes nameBytes) ∧
        entries (normalizePath (cStringOfBytes nameBytes)) = some (.file content) ∧
        ancestorWalkErrno? { entries := entries } (cStringOfBytes nameBytes) = none ∧
        IO_CALL_PHYS ≤ pa1 ∧ IO_CALL_SLOTS ≤ sa1 :=
      ⟨hsp_ne0, hsp_al8, by omega, hn4096, hnNul, hout_bnd, hnRel, hent, hnWalk, hp_call, hs_call⟩
    sym_call (hread_existing spFrame effPtr dqFs .full entries nameBytes content pa1 sa1)
    have hcs4 := csAboveX24_call hcs0 hcs3 ‹_›
    simp only [hcap_ok, ↓reduceIte]
    sym_open_inv as ⟨rCap, rPtr, pa2, sa2, hrCap, hpa2, hsa2⟩
    sep_rw [m.Heap_mono (dir_get_pa2_le hpa2) (dir_get_sa2_le hsa2)]
    have hrCap_lt : rCap < 2 ^ 63 := by unfold FILE_CAP at hrCap; omega
    have hcmn_ne : (BitVec.ofNat 64 rCap + 1#64 == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hz)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
      change (rCap % 2 ^ 64 + 1) % 2 ^ 64 = 0 at ht
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
    sep_rw [rustVecU8Buf_to_tail m.Block rCap rPtr content]
    sym_open_inv as ⟨hresLe, _, hresNe, hresBnd⟩
    have hsret_split : ptsToUninit rb0.x0 48 =
        (ptsToUninit rb0.x0 8 ∗ ptsToUninit (rb0.x0 + 8#64) 16 ∗
         ptsToUninit (rb0.x0 + 24#64) 8 ∗ ptsToUninit (rb0.x0 + 32#64) 16) := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        uninit_seg rb0.x0 [8, 16, 8, 16] (N := 48)
    rw [hsret_split]
    sym_steps to 0x158
    sep_rw [Entails.of_eq (ptsToU64_pair_eq spFrame (BitVec.ofNat 64 rCap) rPtr)]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 16#64)
      (BitVec.ofNat 64 content.length) (BitVec.ofNat 64 nameBytes.length))]
    sym_steps to 0x174
    rw [leBytes128_append64]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq spFrame (BitVec.ofNat 64 rCap) rPtr).symm]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 16#64)
      (BitVec.ofNat 64 content.length) (BitVec.ofNat 64 nameBytes.length)).symm]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) (BitVec.ofNat 64 rCap) rPtr).symm]
    rw [show (spFrame + 16#64) + 8#64 = spFrame + 24#64 by bv_omega,
        show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]
    refine reaches_mat_uninit (rb0.x0 + 32#64) 16 (by sep_frame; exact Entails.rfl)
      fun pad16 hpad16 => ?_
    sep_rw [pack_ok_vec_sret m.Block hsret48 hpad16 hresLe hrCap_lt hresNe hresBnd]
    refine reaches_forget_vecHdr24 spFrame _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_vecHdr24 (spFrame + 24#64) _ _ _ (by
      rw [show (spFrame + 24#64) + 8#64 = spFrame + 32#64 by bv_omega,
          show (spFrame + 24#64) + 16#64 = spFrame + 40#64 by bv_omega]
      sep_frame; exact Entails.rfl) ?_
    have hm48 : (ptsToUninit spFrame 24 ∗ ptsToUninit (spFrame + 24#64) 24) =
        ptsToUninit spFrame 48 := by
      simpa [show BitVec.ofNat 64 24 = 24#64 from rfl] using
        (ptsToUninit_add (addr := spFrame) (m := 24) (n := 24) (by decide)).symm
    sep_rw [Entails.of_eq hm48]
    have htail : m.Block effPtr nameBytes.length =
        LibsignalBinary.Proofs.Cli.StoresDir1.VecU8Tail m.Block nameBytes.length effPtr .full
          nameBytes := by
      unfold LibsignalBinary.Proofs.Cli.StoresDir1.VecU8Tail
      simp [hn0, ptsToUninit_zero, emp_sepConj]
    sep_rw [Entails.of_eq htail]
    refine reaches_forget_vec_tail hn0 (Nat.le_refl _) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    have hc_bne : (BitVec.ofNat 64 nameBytes.length != 0#64) = true := by
      simpa [bne] using hn_ne0
    sym_steps to 0x1dc
    sym_call (dealloc_no_refund_in_runtime_ctx m effPtr nameBytes.length
      (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) (dropPl_of_stores hpl) hrt hm)
    have hcs5 := csAboveX24_call hcs0 hcs4 ‹_›
    sym_steps to 0x1f4
    have hsp_bound : 112 ≤ rb0.sp.toNat := by omega
    sym_stack_free
    dsimp only [CsAboveX24] at hcs5
    rcases hcs5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    sym_ret

/-! ## 3. Domain, Budgets, & Top-Level `nat39_cli_run_ok` -/

/-- Domain for `Natural/Bug39`'s `libsignal_cli::run` early-error path. -/
@[expose] def nat39RunDom (entries : FsPath → Option FsEntry) (call : CliCallVal)
    (st : StoresState) (input _tape : List (BitVec 8)) : Prop :=
  input.length ≤ 2097152 ∧
  st.identityOwn = [] ∧
  DirValidRead entries [] [] addressFileBytes ∧
  (∃ addrBs,
    entries (normalizePath (cStringOfBytes addressFileBytes)) = some (.file addrBs) ∧
    addrBs.length ≤ FILE_CAP ∧
    utf8Validate addrBs = none ∧
    (parseCliAddress uuidTryParse addrBs).isSome) ∧
  (∃ rName rDev body,
    call = .recv rName rDev ∧
    input = 2#8 :: body ∧
    9 ≤ body.length ∧
    (body.headD 0#8 &&& 0x0f#8) < 3#8)

/-- Evaluator for `Natural/Bug39`'s `libsignal_cli::run` early-error path: always `.err`. -/
@[expose] def nat39RunEval (_entries : FsPath → Option FsEntry) (_call : CliCallVal)
    (_st : StoresState) (_input _tape : List (BitVec 8)) :
    HrmEval (StoresState × List (BitVec 8)) := .err

/-- Physical heap budget for `nat39_cli_run_ok`. -/
@[expose] def nat39RunPhys (_n : Nat) : Nat := DIR_GET_PHYS + 1200040

/-- VA-slot budget for `nat39_cli_run_ok`. -/
@[expose] def nat39RunSlots (_n : Nat) : Nat := DIR_GET_SLOTS + 32

/-- Hardware stack budget for `nat39_cli_run_ok`. -/
@[expose] def nat39RunStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  28000 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed

private theorem dirEntrySliceOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) :
    ∀ entries, DirEntrySliceOwn block basePtr dq entries =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn block basePtr dq entries
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [DirEntrySliceOwn, LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn]
    rw [dirEntrySliceOwn_to_drop block (basePtr + 48#64) dq rest]

private theorem dirOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) :
    DirOwn block ptr pathPtr pathLen dq changed =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn block ptr pathPtr pathLen dq changed := by
  unfold DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn
  congr 1; ext cap; congr 1; ext bufPtr
  by_cases hc : cap = 0 <;> simp [hc, dirEntrySliceOwn_to_drop]

private theorem reaches_merge_uninit2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (a b : BitVec 64) (m n : Nat)
    (h : m + n ≤ 2 ^ 64) (hb : a + BitVec.ofNat 64 m = b)
    (hperm : P ⊢ (ptsToUninit a m ∗ ptsToUninit b n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit a (m + n) ∗ R) post) :
    Reaches onExit pc P post := by
  subst hb; exact reaches_merge_uninit a m n h hperm hk

private theorem reaches_reclaim_q3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (q0 q1 q2 : BitVec 128)
    (hperm : P ⊢ (ptsTo p .full (leBytes128 q0) ∗ ptsTo (p + 16#64) .full (leBytes128 q1) ∗
      ptsTo (p + 32#64) .full (leBytes128 q2)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo p 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (p + 16#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit2 p (p + 16#64) 16 16 (by decide) (by bv_omega)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 32#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit2 p (p + 32#64) 32 16 (by decide) (by bv_omega) (by sep_perm) hk

/-- Early-error `Call::Recv` arm (`+0x07a4..+0x2c84`) on `2#8 :: body` when `SignalMessage::try_from`
immediately fails with `nat39SmTryFromErrSpec`. -/
private theorem nat39_recv_err_07a4_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (smTryFrom_err_ok : ∀ sretP sliceP dq bs,
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        (nat39SmTryFromErrSpec m.Block sretP sliceP dq bs))
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (_padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8))
    (st : StoresState) (body tape : List (BitVec 8))
    (paCur saCur physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + (2#8 :: body).length ≤ 2 ^ 64)
    (hin_lt : (2#8 :: body).length < 2 ^ 30)
    (hbody_ge9 : 9 ≤ body.length) (hbody_cap : body.length ≤ 2097152)
    (hbody_nib : (body.headD 0#8 &&& 0x0f#8) < 3#8)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hstack : 432 + 96 + m.freeStackNeed ≤ remCap)
    (hpa_fl : physFloor ≤ paCur) (hsa_fl : slotsFloor ≤ saCur)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx23 : rb.x23 = inputPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 (2#8 :: body).length) (hx25 : rb.x25 = callPtr)
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07a4#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn (2#8 :: body) ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap paCur saCur)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries (2#8 :: body)
          physFloor slotsFloor .err) := by
  unfold ReachesAt
  have v07ec := hpl.hrm.no_veneers cliRunAtom.id 0x07ec
  have v0fe8 := hpl.storesDrop.no_veneers cliRunAtom.id 0x0fe8
  rcases sp_off_props 0x220 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with
    ⟨_, _, h220_bnd⟩
  rcases sp_off_props 0x4d0 120 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with
    ⟨_, h4d0_al, h4d0_120⟩
  rcases sp_off_props 0x23b0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with
    ⟨_, _, h23b0_48⟩
  have hrb : rb = { rb with
      sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
      x23 := inputPtr, x24 := BitVec.ofNat 64 (2#8 :: body).length, x25 := callPtr,
      x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rb; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx26, hx28]
  rw [hrb]
  -- Carve only the 4 stack slots touched by the `2#8` early-error path
  rw [uninit_seg (spF + 0x1e0#64) [0x40, 32, 0x20, 8, 8, 16, 0x250, 120, 0x1e68, 48, 1552]
    (N := 10736 - 0x1e0)]
  dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
  sep_rw [cliAddr_detach_qpair m.Block (callPtr + 8#64) rName rDev]
  sym_open_inv as ⟨q0, q1, _, _⟩
  have hl_ne_neg1 : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
  sym_steps to 0x07b4; sym_branch hme_eq
  · exfalso; exact hl_ne_neg1 (beq_iff_eq.mp hme_eq)
  · refine reaches_reclaim_call56 callPtr (speTagBaseWord + 3#64) q0 q1 htail16
      (by sep_frame; exact Entails.rfl) ?_
    sep_rw [cliAddr_reattach_stp m.Block (dst := spF + 0x220#64) (name := rName) (dev := rDev)
      (q0 := q0) (q1 := q1) h220_bnd]
    sym_steps to 0x07c8
    refine reaches_forget_ptsTo (spF + 0x1d0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    have hlen_ne : BitVec.ofNat 64 (2#8 :: body).length ≠ 0#64 := by
      simp only [List.length_cons] at hin_lt ⊢; clear * - hin_lt; bv_omega
    have hin_split : ptsTo inputPtr dqIn (2#8 :: body) =
        (ptsTo inputPtr dqIn [2#8] ∗ ptsTo (inputPtr + 1#64) dqIn body) := by
      simpa using ptsTo_append (addr := inputPtr) (dq := dqIn) (bs1 := [2#8]) (bs2 := body)
        (by clear * - hin_lt; simp at hin_lt ⊢; omega)
    sym_branch hcbz
    · exfalso; exact hlen_ne (beq_iff_eq.mp hcbz)
    · rw [hin_split]
      have hbody_lt32 : body.length < 2 ^ 32 := by
        clear * - hin_lt; simp only [List.length_cons] at hin_lt; omega
      have hbody_bnd : (inputPtr + 1#64).toNat + body.length ≤ 2 ^ 64 := by
        clear * - hin_bnd; simp only [List.length_cons] at hin_bnd; bv_omega
      have hsub1 : BitVec.ofNat 64 (body.length + 1) - 1#64 =
          BitVec.ofNat 64 body.length := by
        clear * - hbody_lt32; bv_omega
      have hstk_tf : 432 ≤ remCap := by omega
      sym_steps to 0x07ec
      rw [hsub1]
      sym_call (smTryFrom_err_ok (spF + 0x4d0#64) (inputPtr + 1#64) dqIn body)
      have hcs_tf := ‹CalleeSavedPreserved _ _›
      have hsimd_tf : RunSimdSaved rb0 _ := runSimdSaved_step hcs_tf hsimd
      sep_rw [Entails.of_eq hin_split.symm]
      sym_open_inv as ⟨tail64, htail64⟩
      sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d8#64)]
      sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, _, _⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hq01 := ptsToU64_pair_u128 (spF + 0x4d8#64) w0 w1
      have hq23 := ptsToU64_pair_u128 (spF + 0x4e8#64) w2 w3
      have hq45 := ptsToU64_pair_u128 (spF + 0x4f8#64) w4 w5
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq01 hq23 hq45
      sep_rw [Entails.of_eq hq01]; sep_rw [Entails.of_eq hq23]; sep_rw [Entails.of_eq hq45]
      rw [ptsToUninit_add (addr := spF + 0x23b0#64) (m := 16) (n := 32) (by decide),
          ptsToUninit_add (addr := (spF + 0x23b0#64) + BitVec.ofNat 64 16) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x0fe8
      have hd01 := (ptsToU64_pair_u128 (spF + 0x23b0#64) w0 w1).symm
      have hd23 := (ptsToU64_pair_u128 (spF + 0x23c0#64) w2 w3).symm
      have hd45 := (ptsToU64_pair_u128 (spF + 0x23d0#64) w4 w5).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd01 hd23 hd45
      sep_rw [Entails.of_eq hd01]; sep_rw [Entails.of_eq hd23]; sep_rw [Entails.of_eq hd45]
      have hre := speAnyOwn_reattach6 m.Block (dst := spF + 0x23b0#64)
        (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) h23b0_48
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre; sep_rw [hre]
      refine reaches_forget_ptsTo (spF + 0x4d0#64) 8
        (by dsimp (config := { failIfUnchanged := false }) only [ptsToU64]
            sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_reclaim_q3 (spF + 0x4d8#64) _ _ _
        (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x4d8#64) 8 48 (by decide)
        (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x508#64) 64 (by sep_frame; exact Entails.rfl)
        htail64 ?_
      refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x508#64) 56 64 (by decide)
        (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
      -- Prepare local and remote heap buffers for `+0x0fec` cleanup
      refine reaches_forget_u64_2 (spF + 0x260#64) (BitVec.ofNat 64 lCap) lPtr
        (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x270#64) 16
        (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_merge_uninit2 (spF + 0x260#64) (spF + 0x270#64) 16 16 (by decide)
        (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_vecTail_to_raw m.Block lCap lPtr lName hl_le hl_ne hl_bnd
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) rName rDev
        (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
      have hstk_sp : 32 + m.freeStackNeed ≤ remCap := by omega
      sym_call (cli_drop_glue_spe_any_atom_ok m (spF + 0x23b0#64) paCur saCur
        hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
      have hcs_sp := ‹CalleeSavedPreserved _ _›
      sym_bind_regs rbS
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (run_err_cleanup_0fec_at m rb0 rbS spF sretPtr storesPtr lPtr pPtr lCap pCap
          st paCur saCur remCap hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm
          hsp_al hsp_bnd hsret (by omega) hl63 hp63
          rfl rfl rfl rfl rfl (runSimdSaved_step hcs_sp hsimd_tf)) ?_
      sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
      refine reaches_forget_u64_2 (spF + 0x220#64) (BitVec.ofNat 64 pCap) pPtr
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit2 (spF + 0x220#64) (spF + 0x230#64) 16 16 (by decide)
        (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
      -- Merge the 10736-byte frame back together
      have hmerge := uninit_seg spF [0x1d0, 16, 0x40, 32, 0x20, 32, 0x250, 120, 0x1e68, 48, 1552]
        (N := 10736)
      dsimp only [UninitSegments] at hmerge
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmerge
      have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr)
        (storesPtr := storesPtr) (inputPtr := inputPtr) (np' := nextPtr) (dqIn := dqIn)
        (dqFs := dqFs) (dqTape := dqTape) (entries := entries) (input := 2#8 :: body)
        (tp' := tape) (physFloor := physFloor) (slotsFloor := slotsFloor)
        (pa := paCur) (sa := saCur) hpa_fl hsa_fl
      dsimp only [RunPassthroughFrame] at hpack
      refine Reaches.mono_pre
        (by simp only [Nat.reduceAdd]; sep_rw [← hmerge, hpack]; exact Entails.rfl) ?_
      sym_pack_post [rb1]

set_option maxRecDepth 200000 in
/-- Top-level `libsignal_cli::run` contract specialized to `Natural/Bug39`'s early-error path
(`0-sorry`, layout-independent over `CliAllPlacement`). -/
theorem nat39_cli_run_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hread_existing : ∀ sretP pathP dqF dqP ent pBs cBs pa sa,
      AbiCallOk onExit (pl.symAddr readFileSym) ctx
        (readFileExistingSpec m sretP pathP dqF dqP ent pBs cBs pa sa))
    (haddr_ok : ∀ sretP strP dq bs pa sa,
      AbiCallOk onExit (pl.atomAddr addressAtom.id) ctx
        (cliAddressSpec m sretP strP dq bs pa sa))
    (smTryFrom_err_ok : ∀ sretP sliceP dq bs,
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        (nat39SmTryFromErrSpec m.Block sretP sliceP dq bs))
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m nat39RunDom nat39RunEval nat39RunPhys nat39RunSlots
        (nat39RunStack m) abortEnv sretPtr callPtr storesPtr inputPtr nextPtr
        dqIn dqFs dqTape entries call st input tape physAvail slotsAvail) := by
  have hcode := hrm_to_cli_run hctx
  have vSub := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub0000Atom.id) (startOff := 0x0000) hpl.hrm.no_veneers
  have v05c := vSub cliRunSub0000Atom.id 0x005c
  have v084 := vSub cliRunSub0000Atom.id 0x0084
  have v1c8 := vSub cliRunSub0000Atom.id 0x01c8
  have v1f4 := vSub cliRunSub0000Atom.id 0x01f4
  have h54_eq : (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr
      lanon_003f00a79e91920624d59726495b7b90_54Atom.id =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0000Atom.id
      lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0x0000
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [cliRunSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hsret_nz, hsret_al, hsret, _, _, _,
    hstores_nz, hstores_al, hstores, hin_bnd, hin_lt, _hdqFs, hdom, hphys_req, hslots_req⟩
  rcases hdom with ⟨hin_cap, hid_nil, hvr_id, ⟨addrBs, hent_addr, hcap_addr, hutf_addr, hparse_some⟩,
    ⟨rName, rDev, body, hcall_eq, hin_eq, hbody_ge9, hbody_nib⟩⟩
  subst hcall_eq hin_eq
  dsimp only [nat39RunEval, HrmEval.isPanic, ↓reduceIte]
  set remCap := nat39RunStack m - 10832
  have hrem_lb : 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap := by
    dsimp only [remCap, nat39RunStack]; omega
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by omega
  have hstk_ca : 1200 + m.mallocStackNeed ≤ remCap := by omega
  have hstk_eq : nat39RunStack m = (remCap + 10736) + 96 := by
    dsimp only [remCap, nat39RunStack]; omega
  rw [hstk_eq, show pl.atomAddr cliRunAtom.id = pl.atomAddr cliRunAtom.id + 0#64 from
    (BitVec.add_zero _).symm]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _)
    (sepConj_mono_left _ (pers_pair Entails.rfl hcode))) ?_
  refine reaches_enter_cliRunSub cliRunSub0000Atom 0x0000 0x000 cliRunSub0000Atom_ok (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  have hrb0 : rb0 = { rb0 with
      x0 := sretPtr, x1 := callPtr, x2 := storesPtr, x3 := inputPtr,
      x4 := BitVec.ofNat 64 (2#8 :: body).length } := by
    cases rb0; dsimp only at *; rw [hx0, hx1, hx2, hx3, hx4]
  conv_lhs =>
    rw [show regsOwn rb0 = regsOwn { rb0 with
      x0 := sretPtr, x1 := callPtr, x2 := storesPtr, x3 := inputPtr,
      x4 := BitVec.ofNat 64 (2#8 :: body).length } from congrArg regsOwn hrb0]
  have hstk_split : (remCap + 10736) + 96 = 96 + (4096 + (4096 + (2544 + remCap))) := by
    generalize (remCap : Nat) = rc; clear * -; omega
  sep_rw [Entails.of_eq (congrArg (StackBelow rb0.sp) hstk_split)]
  sym_stack_alloc 96; have hsp96 : 96 ≤ rb0.sp.toNat := by omega
  sym_steps to 0x001c
  sep_rw [show (ptsTo (rb0.sp - 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo ((rb0.sp - 96#64) + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
    ptsTo ((rb0.sp - 96#64) + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
    ptsTo ((rb0.sp - 96#64) + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
    ptsTo ((rb0.sp - 96#64) + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
    ptsTo ((rb0.sp - 96#64) + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    RunSavedRegs (rb0.sp - 96#64) rb0 from Entails.rfl]
  sym_stack_alloc 4096; have ha1 : 4096 ≤ (rb0.sp - 96#64).toNat := by omega
  sym_steps to 0x0024
  refine reaches_forget_ptsTo ((rb0.sp - 96#64) - 4096#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit ((rb0.sp - 96#64) - 4096#64) 8 4088 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 4096; have ha2 : 4096 ≤ ((rb0.sp - 96#64) - 4096#64).toNat := by omega
  sym_steps to 0x002c
  refine reaches_forget_ptsTo (((rb0.sp - 96#64) - 4096#64) - 4096#64) 8
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (((rb0.sp - 96#64) - 4096#64) - 4096#64) 8 4088 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (((rb0.sp - 96#64) - 4096#64) - 4096#64) 4096 4096 (by decide)
    (by rw [show (((rb0.sp - 96#64) - 4096#64) - 4096#64) + 4096#64 =
      (rb0.sp - 96#64) - 4096#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 2544; have ha3 : 2544 ≤ (((rb0.sp - 96#64) - 4096#64) - 4096#64).toNat := by omega
  sym_step
  set spF := (rb0.sp - 96#64) - 10736#64
  have hspF_eq : (((rb0.sp - 96#64) - 4096#64) - 4096#64) - 2544#64 = spF := by
    dsimp only [spF]; bv_omega
  have hstk_cap : 96 + (4096 + (4096 + (2544 + remCap))) - 96 - 4096 - 4096 - 2544 = remCap := by
    generalize (remCap : Nat) = rc; clear * -; omega
  rw [hspF_eq, hstk_cap]
  refine reaches_merge_uninit spF 2544 8192 (by decide)
    (by rw [show spF + 2544#64 = ((rb0.sp - 96#64) - 4096#64) - 4096#64 by dsimp only [spF]; bv_omega]
        sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]
  apply Reaches.assert_pure (φ := remCap ≤ spF.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hspF_rem
  have hsp10736 : 10736 ≤ (rb0.sp - 96#64).toNat := by clear * - ha1 ha2 ha3; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hsp96 hsp10736; bv_omega
  have hspF_bnd : spF.toNat + 10736 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hsp10736; bv_omega
  have hspF_nz : spF ≠ 0#64 := fun h0 => by
    rw [h0] at hspF_rem; clear * - hspF_rem hrem_lb; simp at hspF_rem; omega
  rcases sp_off_props 0x4d0 48 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with
    ⟨_, _, h4d0_bnd⟩
  rcases sp_off_props 0x1750 32 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with
    ⟨_, _, h1750_bnd⟩
  have hro54 := extract_ro_pts_bnd (hrm_ro_54 hctx)
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _)
    (sepConj_mono_left _ (pers_pair Entails.rfl hro54))) ?_
  sym_open_inv as ⟨h54_bnd⟩
  rw [show lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = addressFileBytes from rfl] at h54_bnd ⊢
  rw [ptsToUninit_add (addr := spF) (m := 0x4d0) (n := 10736 - 0x4d0) (by decide),
      ptsToUninit_add (addr := spF + 0x4d0#64) (m := 48) (n := 10736 - 0x500) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x005c
  refine reaches_forget_ptsTo spF 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit spF 8 (0x4d0 - 8) (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd, StoresOwn]; sym_open_inv as ⟨_⟩
  rw [dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn, hid_nil,
      ← emp_sepConj (LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block storesPtr 1#64 0 .full []),
      ← ptsTo_nil 1#64 .discarded]
  have hdg_p : DIR_GET_PHYS ≤ physAvail := by
    dsimp only [nat39RunPhys] at hphys_req
    generalize DIR_GET_PHYS = dgp at *; omega
  have hdg_s : DIR_GET_SLOTS ≤ slotsAvail := by
    dsimp only [nat39RunSlots] at hslots_req
    generalize DIR_GET_SLOTS = dgs at *; omega
  have hstk_dg : (nat39DirGetExistingSpec m (spF + 0x4d0#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded dqFs entries addressFileBytes addrBs physAvail slotsAvail).stackNeed ≤
      remCap := by
    dsimp only [nat39DirGetExistingSpec]; clear * - hrem_lb
    generalize (remCap : Nat) = rc at hrem_lb ⊢
    simp only [Nat.max_def]; split_ifs <;> omega
  have haddr_ne : addressFileBytes ≠ [] := by decide
  have h1_le : (1#64 : BitVec 64).toNat ≤ 2 ^ 64 := by decide
  have hdg_call := liftRunAtomOk cliRunSub0000Atom 0x0000
    (nat39_dir_get_existing_ok m (spF + 0x4d0#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded dqFs entries addressFileBytes addrBs physAvail slotsAvail
      hpl.stores (LibsignalBinary.Proofs.Cli.HrmSpecs.cliAllLoadedCtx_to_stores hctx)
      hrt hm hread_existing)
  simp only [h54_eq]
  sym_call hdg_call
  have hcs_dg := ‹CalleeSavedPreserved _ _›
  have hsimd_dg := runSimdSaved_step hcs_dg (runSimdSaved_refl rb0)
  rw [ptsTo_nil 1#64 .discarded, ← hid_nil,
      ← dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn]
  refine reaches_drop_ro
    (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes)
    (by sep_frame; exact Entails.rfl) ?_
  have hfold_st : (DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
      DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
      DirOwn m.Block (storesPtr + 80#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
      DirOwn m.Block (storesPtr + 120#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
      DirOwn m.Block (storesPtr + 160#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
      DirOwn m.Block (storesPtr + 200#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
      DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr LibsignalBinary.Generated.Cli.cst8Atom.id) 8 .full st.sessions ∗
      DirOwn m.Block (storesPtr + 280#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
      StoresOwn pl m.Block storesPtr .full st := pure_sepConj_intro_left hstores (by sep_cancel)
  sep_rw [hfold_st]
  set pa1 := physAvail - DIR_GET_PHYS; set sa1 := slotsAvail - DIR_GET_SLOTS
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨tail16, _, _, htail16⟩
  sep_rw [rustVecU8Own_open_slice m.Block ((spF + 0x4d0#64) + 8#64) .full addrBs]
  sym_open_inv as ⟨aCap, aPtr, _, ha_le, ha63, ha_ne, ha_bnd, ha_sl_bnd⟩
  have ha64 : aCap < 2 ^ 64 := Nat.lt_trans ha63 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    show resultOkNeg2Word = 0xfffffffffffffffe#64 from rfl]
  sym_steps to 0x0074; sym_branch _hbr_ok; sym_steps to 0x0084
  refine reaches_forget_u64 (spF + 0x4d0#64) 0xfffffffffffffffe#64
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_3 (spF + 0x4d8#64) (BitVec.ofNat 64 aCap) aPtr
    (BitVec.ofNat 64 addrBs.length)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x4f0#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 24 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 8) (by decide)]
  refine reaches_merge_uninit ((spF + 0x4d0#64) + 24#64) 8 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_call (liftRunSymOk cliRunSub0000Atom 0x0000
    (from_utf8_sym_ok aPtr (spF + 0x4d0#64) .full addrBs hpl.hrm.runtime hrt))
  have hcs_u8 := ‹CalleeSavedPreserved _ _›
  have hsimd_u8 := runSimdSaved_step hcs_u8 hsimd_dg
  rw [hutf_addr]
  dsimp only [FromUtf8ResultOwn]
  rw [ptsToU64_eq_u32_pair (spF + 0x4d0#64) .full 0#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl]
  sym_steps to 0x008c; sym_branch _htbz
  refine reaches_forget_u32 (spF + 0x4d0#64) 0#32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x4d4#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x4d8#64) aPtr (BitVec.ofNat 64 addrBs.length)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hmerge_u8 : ptsToUninit spF 10736 =
      (ptsToUninit spF 0x4d0 ∗ ptsToUninit (spF + 0x4d0#64) 4 ∗ ptsToUninit (spF + 0x4d4#64) 4 ∗
       ptsToUninit (spF + 0x4d8#64) 16 ∗ ptsToUninit (spF + 0x4e8#64) 24 ∗
       ptsToUninit (spF + 0x500#64) (10736 - 0x500)) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg spF [0x4d0, 4, 4, 16, 24, 10736 - 0x500] (N := 10736)
  have hsplit_1750 : ptsToUninit spF 10736 =
      (ptsToUninit spF 0x1750 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗
       ptsToUninit (spF + 0x1770#64) (10736 - 0x1770)) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg spF [0x1750, 32, 10736 - 0x1770] (N := 10736)
  refine Reaches.mono_pre (by sep_rw [hmerge_u8.symm.trans hsplit_1750]; exact Entails.rfl) ?_
  sym_steps to 0x01c8; try dsimp only [Nat.reduceAdd]
  have hal_p := optAllocPhysCost_le_bound (cliAddressAllocLen_le_40 addrBs)
  have hal_s := optAllocSlotsCost_le_32 (cliAddressAllocLen addrBs)
  have hca_p : optAllocPhysCost (cliAddressAllocLen addrBs) ≤ pa1 ∧
      physAvail - nat39RunPhys (2#8 :: body).length ≤
        pa1 - optAllocPhysCost (cliAddressAllocLen addrBs) := by
    dsimp only [pa1, nat39RunPhys] at hphys_req ⊢
    generalize DIR_GET_PHYS = dgp at *; omega
  have hca_s : optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ sa1 ∧
      slotsAvail - nat39RunSlots (2#8 :: body).length ≤
        sa1 - optAllocSlotsCost (cliAddressAllocLen addrBs) := by
    dsimp only [sa1, nat39RunSlots] at hslots_req ⊢
    generalize DIR_GET_SLOTS = dgs at *; omega
  have hpure_ca : addrBs.length < 2 ^ 63 ∧ (spF + 0x1750#64).toNat + 32 ≤ 2 ^ 64 ∧
      aPtr.toNat + addrBs.length ≤ 2 ^ 64 ∧
      optAllocPhysCost (cliAddressAllocLen addrBs) ≤ pa1 ∧
      optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ sa1 :=
    ⟨Nat.lt_of_le_of_lt ha_le ha63, h1750_bnd, ha_sl_bnd, hca_p.1, hca_s.1⟩
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (haddr_ok (spF + 0x1750#64) aPtr .full addrBs pa1 sa1))
  have hcs_ca := ‹CalleeSavedPreserved _ _›
  have hsimd_ca := runSimdSaved_step hcs_ca hsimd_u8
  set pa2 := pa1 - optAllocPhysCost (cliAddressAllocLen addrBs)
  set sa2 := sa1 - optAllocSlotsCost (cliAddressAllocLen addrBs)
  refine reaches_vecTail_to_raw m.Block aCap aPtr addrBs ha_le ha_ne ha_bnd
    (by sep_frame; exact Entails.rfl) ?_
  cases haddr : parseCliAddress uuidTryParse addrBs with
  | none => rw [haddr] at hparse_some; simp at hparse_some
  | some mePair =>
    rcases mePair with ⟨lName, lDev⟩
    dsimp only [CliOptAddressOwn, CliAddressOwn]; sym_open_inv as ⟨padMe7, _, hpadMe7⟩
    sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x1750#64) .full lName]
    sym_open_inv as ⟨lCap, lPtr, _, hl_le, hl63, hl_ne, hl_bnd, _⟩
    have hl16 : (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)).length = 16 := by
      simp [hpadMe7]
    have hqTail : leBytes128 (word128OfBytesLE
        (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)) 0) =
        leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7) := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [Nat.zero_add, hl16]),
          List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl16)]
    generalize word128OfBytesLE
      (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)) 0 = qTail at hqTail
    have h1760_eq : ptsToU64 ((spF + 0x1750#64) + 16#64) .full (BitVec.ofNat 64 lName.length) ∗
        ptsToU8 ((spF + 0x1750#64) + 24#64) .full lDev ∗
        ptsTo ((spF + 0x1750#64) + 25#64) .full padMe7 =
        ptsTo (spF + 0x1760#64) .full (leBytes128 qTail) := by
      rw [hqTail]; dsimp only [ptsToU64, ptsToU8]; have hcat : [lDev] ++ padMe7 = lDev :: padMe7 := rfl
      symm
      rw [← hcat, ptsTo_append (addr := spF + 0x1760#64) (by simp [hpadMe7]),
          ptsTo_append (addr := (spF + 0x1760#64) +
            BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 lName.length)).length) (by simp [hpadMe7])]
      simp only [AtomSep.length_leBytes64, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq h1760_eq]
    rw [ptsToUninit_add (addr := spF) (m := 0x1d0) (n := 0x1750 - 0x1d0) (by decide),
        ptsToUninit_add (addr := spF + 0x1d0#64) (m := 16) (n := 0x1750 - 0x1e0) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x01d4; sym_branch hcmn_l
    · exfalso; have : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
      exact this (beq_iff_eq.mp hcmn_l)
    · sym_steps to 0x01e4
      refine reaches_forget_u64_2 (spF + 0x1750#64) (BitVec.ofNat 64 lCap) lPtr
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x1760#64) 16 (by sep_frame; exact Entails.rfl)
        (AtomSep.length_leBytes128 qTail) ?_
      refine reaches_merge_uninit (spF + 0x1750#64) 16 16 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x1750#64) 32 (10736 - 0x1770) (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x1e0#64) (0x1750 - 0x1e0) (10736 - 0x1750) (by decide)
        (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_
      have hdisp_recv : ∀ (rbDisp : MachineRegs),
          rbDisp.sp = spF → rbDisp.x19 = storesPtr → rbDisp.x20 = sretPtr →
          rbDisp.x21 = BitVec.ofNat 64 lCap → rbDisp.x23 = inputPtr →
          rbDisp.x24 = BitVec.ofNat 64 (2#8 :: body).length → rbDisp.x25 = callPtr →
          rbDisp.x28 = lPtr → RunSimdSaved rb0 rbDisp →
          Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr
            cliRunSub0000Atom.id + 0x01f8#64)
            (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗
              CodeAtomLoaded cliRunSub0000Atom (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000) ∗
              regsOwn rbDisp ∗ StackBelow spF remCap ∗
              RunSavedRegs (rb0.sp - 96#64) rb0 ∗
              ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
              ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
              ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
              ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
              StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn (2#8 :: body) ∗
              CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
              fsEntries dqFs entries ∗ m.Heap pa2 sa2)
            (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp ((remCap + 10736) + 96) ∗
              RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries
                (2#8 :: body) (physAvail - nat39RunPhys (2#8 :: body).length)
                (slotsAvail - nat39RunSlots (2#8 :: body).length) .err) := by
        intro rbDisp h1 h2 h3 h4 h5 h6 h7 h8 hsimdD
        have hrbD : rbDisp = { rbDisp with
            sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
            x23 := inputPtr, x24 := BitVec.ofNat 64 (2#8 :: body).length, x25 := callPtr,
            x28 := lPtr } := by
          cases rbDisp; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8]
        rw [hrbD]
        dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16c, hcall56, htail16c⟩
        simp only [show speTagBaseWord + 3#64 = 0x8000000000000003#64 from rfl]
        sym_steps to 0x0218; sym_branch _hgt
        refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x04b0#64 0x04b0#64 rfl
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_enter_cliRunSub cliRunSub04b0Atom 0x04b0 0x000 cliRunSub04b0Atom_ok
          (by decide) (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x004; sym_branch _hne
        refine reaches_exit_cliRunSub_bv cliRunSub04b0Atom 0x04b0 0x2f4#64 0x07a4#64 rfl
          (by sep_frame; exact Entails.rfl) ?_
        rw [show (0x8000000000000003#64 : BitVec 64) = speTagBaseWord + 3#64 from rfl]
        sep_rw [repack_call_recv m.Block hcall56 htail16c]
        sym_bind_regs rbR
        refine Reaches.mono_pre (by sep_perm)
          (run_finish_2c84 rb0 remCap hsp0 hsp96 hsp10736
            (nat39_recv_err_07a4_at m smTryFrom_err_ok rb0 rbR spF sretPtr callPtr storesPtr
              inputPtr nextPtr lPtr lCap qTail padMe7 dqIn dqFs dqTape entries rName rDev lName
              st body tape pa2 sa2 (physAvail - nat39RunPhys (2#8 :: body).length)
              (slotsAvail - nat39RunSlots (2#8 :: body).length) remCap hpl hctx hrt hm
              hspF_nz hspF_al hspF_bnd hsret hin_bnd hin_lt hbody_ge9
              (by clear * - hin_cap; simp at hin_cap; omega) hbody_nib
              hl_le hl63 hl_ne hl_bnd (by omega) hca_p.2 hca_s.2
              rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdD))
      sym_branch hcbzA
      · have ha0 : aCap = 0 := (ofNat64_eq_zero_iff ha64).mp hcbzA
        subst ha0; rw [rawHeapBuf_zero, emp_sepConj]; sym_bind_regs rbDisp
        exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_cancel)
          (hdisp_recv rbDisp rfl rfl rfl rfl rfl rfl rfl rfl hsimd_ca)
      · have ha_nz : aCap ≠ 0 := fun h0 => by subst h0; simp at hcbzA
        refine reaches_raw_ne_zero m.Block aPtr ha_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
        sym_steps to 0x01f4
        sym_call (liftRunSymOk cliRunSub0000Atom 0x0000
          (dealloc_no_refund_in_runtime_ctx m aPtr aCap pa2 sa2 hpl.storesDrop hrt hm))
        have hcs_da := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbDisp
        exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_cancel)
          (hdisp_recv rbDisp rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_da hsimd_ca))

end BugInjection.Proofs.Computational.NatTail.Nat39CliRun

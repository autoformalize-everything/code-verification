/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Cli.Io -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropSpe -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `public::{split_id, split_signed, read_bundle::{closure#0}}` & `read_file` Wrapper (`Cli.MainRunBundleLeaves`)

Proves `0-sorry` contracts for the `public::read_bundle` helper leaves (`read_file_bundle_sym_ok`,
`read_bundle_closure_atom_ok`, `split_id_atom_ok`, and `split_signed_atom_ok`) plus shared
overlapping-store and pointer-alignment helpers for `libsignal_cli::run` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunBundleLeaves

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches MachineRegs
  regsOwn StackBelow
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add
  fdCredit fsEntries cStringOfBytes pers_dup roDataAtomLoaded_noRelocs roDataAtomLoaded_extract_subslice
  bupd_intro bupd_mono sepExists_intro sepExists_elim sepExists_mono
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord
  RustVecU8Own SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Cli.IoBase (readFileSym IoPlacement IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS RustVecU8Buf
  readFileMissingSpec_frameX16 readFileMissingSpec_frameX30
  readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Io (read_file_missing_sym_ok read_file_existing_sym_ok)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  ofLe32 splitId splitSigned pathBytes
  SplitIdResultOwn SplitSignedResultOwn
  CliParsePlacement CliParseLoadedCtx
)
open LibsignalBinary.Proofs.Cli.StoresDefs (PATH_PHYS PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx
  cliDropGlueSpeAtom freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx pure_eq_true reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeAnySpec dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  cli_drop_glue_spe_any_atom_ok
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  BundleFileValidRead bundleReadFileOpt
  storesPathSpec storesPathSpec_frameX16 storesPathSpec_frameX30 CliMainRunLeafDeps
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice pack_spe_invalid_state
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (
  SpeDetached6 speAnyOwn_detach6 speAnyOwn_reattach6
)
open LibsignalBinary.Generated.Cli (
  cst4_offcAtom cst16_off0Atom cst16_off20Atom cst16_off30Atom
  lanon_003f00a79e91920624d59726495b7b90_64Atom
  lanon_003f00a79e91920624d59726495b7b90_65Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
  rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  readFileMissingSpec_frameX16 readFileMissingSpec_frameX30
  readFileExistingSpec_frameX16 readFileExistingSpec_frameX30

abbrev splitIdAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom
abbrev splitSignedAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom
abbrev readBundleClosureAtom := rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom

/-! ## 1. Shared Persistent-Dup, Uninit-Materialize, Overlap-Write, & Alignment Helpers -/

theorem pers_pair {ctx A B : SepProp} [SepPersistent ctx] (ha : ctx ⊢ A) (hb : ctx ⊢ B) :
    ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono ha hb)

theorem reaches_drop_ro {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} (ro : SepProp) {R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ro ∗ R) (hk : Reaches onExit pc R post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by sep_cancel)) hk

@[simp] theorem len_leBytes32 (w : BitVec 32) : (leBytes32 w).length = 4 := rfl

@[simp] theorem len_leBytes64 (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

@[simp] theorem len_leBytes128 (w : BitVec 128) : (leBytes128 w).length = 16 := rfl

@[simp] theorem le128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi :=
  AtomSep.Pure.leBytes128_append hi lo

@[simp] theorem ze64_tr32_4 : BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = 4#64 := rfl
@[simp] theorem ze64_tr32_6 : BitVec.zeroExtend 64 (BitVec.truncate 32 6#64) = 6#64 := rfl
@[simp] theorem ze64_tr32_14 : BitVec.zeroExtend 64 (BitVec.truncate 32 14#64) = 14#64 := rfl
@[simp] theorem ze64_tr32_22 : BitVec.zeroExtend 64 (BitVec.truncate 32 22#64) = 22#64 := rfl

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len →
      Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

theorem aligned_off_props {base : BitVec 64} {off sz : Nat}
    (hal : base.toNat % 8 = 0) (hoff_al : off % 8 = 0) (hsz : 0 < sz)
    (hbnd : base.toNat + off + sz ≤ 2 ^ 64) (hnz : base ≠ 0#64 ∨ 0 < off) :
    (base + BitVec.ofNat 64 off) ≠ 0#64 ∧
      (base + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
      (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have htn : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hne : base + BitVec.ofNat 64 off ≠ 0#64 := by
    intro h0
    have hz : (base + BitVec.ofNat 64 off).toNat = 0 := by rw [h0]; rfl
    rw [htn] at hz
    rcases hnz with hne0 | hpos
    · exact hne0 (BitVec.eq_of_toNat_eq (by change base.toNat = 0; omega))
    · omega
  exact ⟨hne, by omega, by omega⟩

theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  simpa [ptsToU64] using (ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by change 8 + 8 ≤ 2 ^ 64; decide)).symm

@[local simp] theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp] theorem le128_w128_pair (a b : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b :=
  AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 0)
    (by change 0 + 16 ≤ 16; decide)

/-- Converts `ptsTo p .full bs8 ∗ ptsToUninit (p + 8) 6` (`bs8.length = 8`) into
`ptsTo p .full (bs8.take 6) ∗ ptsToUninit (p + 6) 8` before an overlapping `stur x, [p, #6]`. -/
theorem reaches_prep_overlap14 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    {bs8 : List (BitVec 8)} (p : BitVec 64) (_hbnd : p.toNat + 14 ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo p .full bs8 ∗ ptsToUninit (p + 8#64) 6) ∗ R) (hl8 : bs8.length = 8)
    (hk : Reaches onExit pc
      (ptsTo p .full (bs8.take 6) ∗ ptsToUninit (p + 6#64) 8 ∗ R) post) :
    Reaches onExit pc P post := by
  have hsplit : ptsTo p .full bs8 =
      (ptsTo p .full (bs8.take 6) ∗ ptsTo (p + 6#64) .full (bs8.drop 6)) := by
    conv_lhs => rw [← List.take_append_drop 6 bs8]
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := bs8.take 6) (bs2 := bs8.drop 6) (by simp [hl8])
    rwa [show (bs8.take 6).length = 6 by simp [hl8]] at h
  refine Reaches.mono_pre hperm ?_
  rw [hsplit]
  refine reaches_forget_ptsTo (p + 6#64) 2 (by sep_frame; exact Entails.rfl) (by simp [hl8]) ?_
  refine reaches_merge_uninit (p + 6#64) 2 6 (by decide)
    (by rw [show (p + 6#64) + 2#64 = p + 8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

/-- Converts `ptsTo p .full bs16 ∗ ptsToUninit (p + 16) 6` (`bs16.length = 16`) into
`ptsTo p .full (bs16.take 14) ∗ ptsToUninit (p + 14) 8` before an overlapping `stur x, [p, #14]`. -/
theorem reaches_prep_overlap22 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    {bs16 : List (BitVec 8)} (p : BitVec 64) (_hbnd : p.toNat + 22 ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo p .full bs16 ∗ ptsToUninit (p + 16#64) 6) ∗ R) (hl16 : bs16.length = 16)
    (hk : Reaches onExit pc
      (ptsTo p .full (bs16.take 14) ∗ ptsToUninit (p + 14#64) 8 ∗ R) post) :
    Reaches onExit pc P post := by
  have hsplit : ptsTo p .full bs16 =
      (ptsTo p .full (bs16.take 14) ∗ ptsTo (p + 14#64) .full (bs16.drop 14)) := by
    conv_lhs => rw [← List.take_append_drop 14 bs16]
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := bs16.take 14) (bs2 := bs16.drop 14) (by simp [hl16])
    rwa [show (bs16.take 14).length = 14 by simp [hl16]] at h
  refine Reaches.mono_pre hperm ?_
  rw [hsplit]
  refine reaches_forget_ptsTo (p + 14#64) 2 (by sep_frame; exact Entails.rfl) (by simp [hl16]) ?_
  refine reaches_merge_uninit (p + 14#64) 2 6 (by decide)
    (by rw [show (p + 14#64) + 2#64 = p + 16#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

/-- Extracts the two overlapping 8-byte words of `"malformed file"` (`lanon_..._67Atom`). -/
theorem extract_malformed_words (pl : LinkPlacement) :
    RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_67Atom pl ⊢
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded
        0x656d726f666c616d#64 ∗
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded
        0x656c69662064656d#64 := by
  have h0 := roDataAtomLoaded_extract_subslice lanon_003f00a79e91920624d59726495b7b90_67Atom pl 0 8
  have h6 := roDataAtomLoaded_extract_subslice lanon_003f00a79e91920624d59726495b7b90_67Atom pl 6 8
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact pers_pair h0 h6

/-- Extracts the overlapping 16-byte + 8-byte slices of `"file could not be read"` (`lanon_..._65Atom`). -/
theorem extract_unreadable_slices (pl : LinkPlacement) :
    RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_65Atom pl ⊢
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
        (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
        ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) := by
  have h0 := roDataAtomLoaded_extract_subslice lanon_003f00a79e91920624d59726495b7b90_65Atom pl 0 16
  have h14 := roDataAtomLoaded_extract_subslice lanon_003f00a79e91920624d59726495b7b90_65Atom pl 14 8
  have hr0 : AtomSep.Pure.readSlice
      (AtomSep.realizeRODataBytes lanon_003f00a79e91920624d59726495b7b90_65Atom pl) 0 16 =
      lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16 := rfl
  have hr14 : AtomSep.Pure.readSlice
      (AtomSep.realizeRODataBytes lanon_003f00a79e91920624d59726495b7b90_65Atom pl) 14 8 =
      (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8 := rfl
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hr0] at h0
  rw [hr14] at h14
  exact pers_pair h0 h14

/-! ## 2. Unified `io::read_file` Wrapper Under `BundleFileValidRead` -/

/-- Unified `libsignal_cli_io::read_file` contract under `BundleFileValidRead`, covering missing
files (`Ok([])`), existing files `≤ FILE_CAP` (`Ok(content)`), and over-cap files (`Err` `-1#64`). -/
@[expose] def readFileBundleSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (bundleDir nameBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  pre := fun rb =>
    let p := pathBytes bundleDir nameBytes
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pathPtr ∧ rb.x1 = BitVec.ofNat 64 p.length ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      pathPtr.toNat + p.length ≤ 2 ^ 64 ∧
      BundleFileValidRead entries bundleDir nameBytes ∧
      IO_CALL_PHYS ≤ physAvail ∧ IO_CALL_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ openatCap ∗ fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath p ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let p := pathBytes bundleDir nameBytes
    openatCap ∗ fsEntries dqFs entries ∗ ptsTo pathPtr dqPath p ∗
    match bundleReadFileOpt entries bundleDir nameBytes with
    | some outBs =>
      ∃ₛ (fCap : Nat) (fPtr : BitVec 64) (pa' sa' : Nat),
        ⌜outBs.length ≤ FILE_CAP ∧ fCap ≤ FILE_CAP ∧
          physAvail - IO_CALL_PHYS ≤ pa' ∧ slotsAvail - IO_CALL_SLOTS ≤ sa' ∧
          outBs.length ≤ fCap ∧ fCap < 2 ^ 63 ∧ fPtr ≠ 0#64 ∧ fPtr.toNat + fCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 sretPtr .full (BitVec.ofNat 64 fCap) ∗
        ptsToU64 (sretPtr + 8#64) .full fPtr ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗
        ptsTo fPtr .full outBs ∗
        VecU8Tail m.Block fCap fPtr .full outBs ∗
        m.Heap pa' sa'
    | none =>
      ∃ₛ (pa' sa' : Nat),
        ⌜physAvail - IO_CALL_PHYS ≤ pa' ∧ slotsAvail - IO_CALL_SLOTS ≤ sa'⌝ ∗
        ptsToU64 sretPtr .full (-1#64) ∗
        ptsToUninit (sretPtr + 8#64) 16 ∗
        m.Heap pa' sa'

#derive_abi_frames readFileBundleSpec

theorem read_file_bundle_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (bundleDir nameBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileBundleSpec m sretPtr pathPtr dqFs dqPath entries bundleDir nameBytes
        physAvail slotsAvail) := by
  let p := pathBytes bundleDir nameBytes
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [readFileBundleSpec]
  refine reaches_pull_pure_4 ?_
  rintro ⟨hx8, hx0, hx1, hsret_nz, hsret_al, hsret24, hp_bnd, hvalid, hphys, hslots⟩
  rcases hvalid with ⟨_hle8192, hp4096, hnnul, hrel, hnot_dir, hanc⟩
  cases hent : entries (normalizePath (cStringOfBytes p)) with
  | none =>
    have hmiss := (read_file_missing_sym_ok (onExit := onExit) sretPtr pathPtr dqFs dqPath entries p
      hpl hctx).frame (m.HeapCore physAvail slotsAvail) rb
      (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed))
      hsp (Nat.le_add_right _ _)
    dsimp only [AbiSpec.frame, Io.readFileMissingSpec, IoDefs.readFileMissingSpec] at hmiss
    have hpure_m : rb.x8 = sretPtr ∧ rb.x0 = pathPtr ∧ rb.x1 = BitVec.ofNat 64 p.length ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        p.length < 4096 ∧ 0#8 ∉ p ∧ pathPtr.toNat + p.length ≤ 2 ^ 64 ∧
        AtomSep.ValidRelFilePath (cStringOfBytes p) ∧
        entries (normalizePath (cStringOfBytes p)) = none ∧
        ancestorWalkErrno? { entries := entries } (cStringOfBytes p) = none :=
      ⟨hx8, hx0, hx1, hsret_nz, hsret_al, hsret24, hp4096, hnnul, hp_bnd, hrel, hent, hanc⟩
    rw [pure_eq_true hpure_m] at hmiss
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hmiss)
    · rw [m.heap_eq_errno_sep physAvail slotsAvail]; sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      have hbopt : bundleReadFileOpt entries bundleDir nameBytes = some [] := by
        simp [bundleReadFileOpt, p, hent]
      rw [hbopt]
      have hheap : (VerifiedLibraries.MuslRust.ErrnoOwn ∗ m.HeapCore physAvail slotsAvail) =
          m.Heap physAvail slotsAvail := (m.heap_eq_errno_sep physAvail slotsAvail).symm
      refine Entails.trans (by sep_perm : _ ⊢
        openatCap ∗ fsEntries dqFs entries ∗ ptsTo pathPtr dqPath p ∗
        (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64 ∗
          ptsToU64 (sretPtr + 16#64) .full 0#64 ∗
          (VerifiedLibraries.MuslRust.ErrnoOwn ∗ m.HeapCore physAvail slotsAvail))) ?_
      rw [hheap]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 1#64)
      refine Entails.trans ?_ (sepExists_intro _ physAvail)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      have hfc_pos : 0 ≤ FILE_CAP := Nat.zero_le _
      refine pure_sepConj_intro_left
        ⟨hfc_pos, hfc_pos, Nat.sub_le _ _, Nat.sub_le _ _, Nat.le_refl _,
          by decide, by decide, by decide⟩ ?_
      dsimp only [VecU8Tail, List.length_nil]
      simp only [↓reduceIte, ptsTo_nil]; sep_cancel
  | some e =>
    cases e with
    | dir => exact absurd hent hnot_dir
    | file content =>
      have hexist := read_file_existing_sym_ok (onExit := onExit) m sretPtr pathPtr dqFs dqPath
        entries p content physAvail slotsAvail hpl hctx hm rb
        (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed))
        hsp (Nat.le_refl _)
      dsimp only [Io.readFileExistingSpec, IoDefs.readFileExistingSpec] at hexist
      have hpure_e : rb.x8 = sretPtr ∧ rb.x0 = pathPtr ∧ rb.x1 = BitVec.ofNat 64 p.length ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
          p.length < 4096 ∧ 0#8 ∉ p ∧ pathPtr.toNat + p.length ≤ 2 ^ 64 ∧
          AtomSep.ValidRelFilePath (cStringOfBytes p) ∧
          entries (normalizePath (cStringOfBytes p)) = some (.file content) ∧
          ancestorWalkErrno? { entries := entries } (cStringOfBytes p) = none ∧
          IO_CALL_PHYS ≤ physAvail ∧ IO_CALL_SLOTS ≤ slotsAvail :=
        ⟨hx8, hx0, hx1, hsret_nz, hsret_al, hsret24, hp4096, hnnul, hp_bnd,
          hrel, hent, hanc, hphys, hslots⟩
      rw [pure_eq_true hpure_e] at hexist
      refine Reaches.mono_pre (by sep_frame) (Reaches.mono_post ?_ hexist)
      intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      by_cases hle : content.length ≤ FILE_CAP
      · have hbopt : bundleReadFileOpt entries bundleDir nameBytes = some content := by
          simp [bundleReadFileOpt, p, hent, hle]
        rw [hbopt]; split_ifs
        apply sepExists_elim; intro fCap; apply sepExists_elim; intro fPtr
        apply sepExists_elim; intro pa'; apply sepExists_elim; intro sa'
        apply pure_sepConj_elim_left; intro ⟨hcap_fc, hpa', hsa'⟩
        unfold RustVecU8Buf
        split_ifs with hc0
        · subst hc0
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜content = [] ∧ fPtr ≠ 0#64⌝ ∗
            ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full fPtr ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 content.length) ∗ m.Heap pa' sa') ?_
          apply pure_sepConj_elim_left; rintro ⟨rfl, hf_ne⟩
          refine Entails.trans ?_ (sepExists_intro _ 0)
          refine Entails.trans ?_ (sepExists_intro _ fPtr)
          refine Entails.trans ?_ (sepExists_intro _ pa')
          refine Entails.trans ?_ (sepExists_intro _ sa')
          refine pure_sepConj_intro_left
            ⟨Nat.zero_le _, hcap_fc, hpa', hsa', Nat.le_refl _, by decide, hf_ne,
              Nat.le_of_lt fPtr.isLt⟩ ?_
          dsimp only [VecU8Tail, List.length_nil]
          simp only [↓reduceIte, ptsTo_nil]; sep_cancel
        · refine Entails.trans (by sep_perm : _ ⊢
            ⌜content.length ≤ fCap ∧ fCap < 2 ^ 63 ∧ fPtr ≠ 0#64 ∧ fPtr.toNat % 16 = 0 ∧
              fPtr.toNat + fCap ≤ USER_VA_LIMIT ∧ fPtr.toNat + fCap ≤ 2 ^ 64⌝ ∗
            ptsToU64 sretPtr .full (BitVec.ofNat 64 fCap) ∗
            ptsToU64 (sretPtr + 8#64) .full fPtr ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 content.length) ∗
            ptsTo fPtr .full content ∗
            ptsToUninit (fPtr + BitVec.ofNat 64 content.length) (fCap - content.length) ∗
            m.Block fPtr fCap ∗ m.Heap pa' sa') ?_
          apply pure_sepConj_elim_left; rintro ⟨hc_le, hc63, hf_ne, _, _, hf_bnd⟩
          refine Entails.trans ?_ (sepExists_intro _ fCap)
          refine Entails.trans ?_ (sepExists_intro _ fPtr)
          refine Entails.trans ?_ (sepExists_intro _ pa')
          refine Entails.trans ?_ (sepExists_intro _ sa')
          refine pure_sepConj_intro_left
            ⟨hle, hcap_fc, hpa', hsa', hc_le, hc63, hf_ne, hf_bnd⟩ ?_
          unfold VecU8Tail; simp only [hc0, ↓reduceIte]; sep_cancel
      · have hbopt : bundleReadFileOpt entries bundleDir nameBytes = none := by
          simp [bundleReadFileOpt, p, hent, hle]
        rw [hbopt]; split_ifs
        exact Entails.rfl

/-! ## 3. `public::split_id` (`splitIdAtom`, `72i`) -/

private theorem ptsTo_cons4_u32 (p : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8))
    (hbnd : p.toNat + (b0 :: b1 :: b2 :: b3 :: rest).length ≤ 2 ^ 64) :
    ptsTo p dq (b0 :: b1 :: b2 :: b3 :: rest) =
      (ptsToU32 p dq (ofLe32 b0 b1 b2 b3) ∗ ptsTo (p + 4#64) dq rest) := by
  have hle32 : leBytes32 (ofLe32 b0 b1 b2 b3) = [b0, b1, b2, b3] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  change ptsTo p dq ([b0, b1, b2, b3] ++ rest) = _
  rw [ptsTo_append (by simp at hbnd ⊢; omega)]
  dsimp only [ptsToU32]; rw [hle32]; rfl

@[expose] def splitIdSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr filePtr : BitVec 64) (dqFile : Dfrac)
    (fileBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 96 + Nat.max m.mallocStackNeed (32 + m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = filePtr ∧ rb.x2 = BitVec.ofNat 64 fileBs.length ∧
      fileBs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 14 ≤ physAvail ∧ mallocSlotsCost 14 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo filePtr dqFile fileBs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    SplitIdResultOwn m.Block sretPtr filePtr fileBs ∗
    ptsTo filePtr dqFile fileBs ∗
    m.Heap (physAvail - mallocPhysCost 14) (slotsAvail - mallocSlotsCost 14)

#derive_abi_frames splitIdSpec

set_option maxHeartbeats 400000 in
theorem split_id_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr filePtr : BitVec 64) (dqFile : Dfrac) (fileBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl_p : CliParsePlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hctx_p : ctx ⊢ CliParseLoadedCtx pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr splitIdAtom.id) ctx
      (splitIdSpec m sretPtr filePtr dqFile fileBs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded splitIdAtom pl :=
    Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel)
  have hro_malf : ctx ⊢
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded
        0x656d726f666c616d#64 ∗
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded
        0x656c69662064656d#64 :=
    Entails.trans (Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel))
      (extract_malformed_words pl)
  have hro_cst30 : ctx ⊢ ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded cst16_off30Atom.bytes :=
    Entails.trans (Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel))
      (roDataAtomLoaded_noRelocs rfl (by decide))
  have v28 := hpl_p.no_veneers splitIdAtom.id 0x28
  have v34 := hpl_p.no_veneers splitIdAtom.id 0x34
  have v80 := hpl_p.no_veneers splitIdAtom.id 0x80
  have vac := hpl_p.no_veneers splitIdAtom.id 0xac
  have vb8 := hpl_p.no_veneers splitIdAtom.id 0xb8
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_p.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl_p.runtime hrt hm
  have hpure_a :
      1 ≤ (14#64 : BitVec 64).toNat ∧ (14#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (14#64 : BitVec 64).toNat :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hadd_ro : ctx ⊢ ctx ∗ CodeAtomLoaded splitIdAtom pl ∗
      (ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded
        0x656d726f666c616d#64 ∗
       ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded
        0x656c69662064656d#64) ∗
      ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded cst16_off30Atom.bytes :=
    pers_pair Entails.rfl (pers_pair hcode (pers_pair hro_malf hro_cst30))
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [splitIdSpec]
  refine reaches_pull_pure_4 ?_
  rintro ⟨hx0, hx1, hx2, hlen63, hsret48, hf_bnd, hphys, hslots⟩
  subst hx0 hx1
  sep_rw [hadd_ro]
  sym_stack_alloc 96
  by_cases h4 : 4 ≤ fileBs.length
  · rcases fileBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · simp at h4
    · simp at h4
    · simp at h4
    · simp at h4
    · dsimp only [SplitIdResultOwn, splitId]
      have hlen_tn : (BitVec.ofNat 64 (b0 :: b1 :: b2 :: b3 :: rest).length).toNat =
          rest.length + 4 := by
        simp only [List.length_cons, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by simp at hlen63; omega)]
      have hrest_tn : (BitVec.ofNat 64 rest.length).toNat = rest.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hlen63; omega)]
      have hsub4 : BitVec.ofNat 64 (rest.length + 1 + 1 + 1 + 1) - 4#64 =
          BitVec.ofNat 64 rest.length := by
        change BitVec.ofNat 64 (b0 :: b1 :: b2 :: b3 :: rest).length - 4#64 = _
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlen_tn]; change 4 ≤ _; omega),
          hlen_tn, hrest_tn]
        change rest.length + 4 - 4 = rest.length; omega
      sym_steps; rw [hx2]; sym_branch hbls
      · exfalso
        simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hbls
        rw [Nat.mod_eq_of_lt (by simp at hlen63; omega)] at hbls
        change _ ≤ 3 at hbls; omega
      · sym_steps; sym_call hshim; sym_steps
        have hpure_alloc :
            1 ≤ (14#64 : BitVec 64).toNat ∧ (14#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
            (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (14#64 : BitVec 64).toNat ∧
            mallocPhysCost (14#64 : BitVec 64).toNat ≤ physAvail ∧
            mallocSlotsCost (14#64 : BitVec 64).toNat ≤ slotsAvail :=
          ⟨hpure_a.1, hpure_a.2.1, hpure_a.2.2.1, hpure_a.2.2.2, hphys, hslots⟩
        sym_call halloc
        sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
        obtain ⟨bufPtr, hbuf_eq⟩ : ∃ b, rb_ret.x0 = b := ⟨_, rfl⟩
        rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢
        change bufPtr.toNat + 14 ≤ 2 ^ 64 at hbuf_bnd
        rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 14#64)).toNat = 14 from rfl]
        sym_branch hoom
        · exfalso; exact hbuf_ne (beq_iff_eq.mp hoom)
        · rw [ptsToUninit_add (addr := bufPtr) (m := 8) (n := 6) (by decide),
              ptsToUninit_add (addr := rb.sp - 96#64) (m := 16) (n := 32) (by decide),
              ptsToUninit_add (addr := (rb.sp - 96#64) + 16#64) (m := 16) (n := 16) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sym_steps to 0x5c
          refine reaches_prep_overlap14 bufPtr hbuf_bnd (by sep_frame; exact Entails.rfl) rfl ?_
          sym_steps to 0x80
          have hsp48 : (rb.sp - 96#64).toNat + 48 ≤ 2 ^ 64 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 96 ≤ rb.sp.toNat; omega)]
            have := rb.sp.isLt; change rb.sp.toNat - 96 + 48 ≤ 2 ^ 64; omega
          have hbuf14 : (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
              ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64)) =
              ptsTo bufPtr .full
                ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) := by
            have h := ptsTo_append (addr := bufPtr) (dq := .full)
              (bs1 := (leBytes64 0x656d726f666c616d#64).take 6)
              (bs2 := leBytes64 0x656c69662064656d#64) (by decide)
            simpa using h.symm
          have hcst_eq : leBytes128 (word128OfBytesLE cst16_off30Atom.bytes 0) =
              leBytes64 (speTagBaseWord + 1#64) ++ leBytes64 14#64 := by decide
          have hvec_sp : (ptsToU64 ((rb.sp - 96#64) + 8#64) .full 14#64 ∗
              ptsTo ((rb.sp - 96#64) + 16#64) .full (leBytes64 bufPtr ++ leBytes64 14#64) ∗
              ptsTo bufPtr .full
                ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) ∗
              m.Block bufPtr 14) ⊢
              RustVecU8Own m.Block ((rb.sp - 96#64) + 8#64) .full
                ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) := by
            rw [← ptsToU64_pair_eq ((rb.sp - 96#64) + 16#64) bufPtr 14#64]
            unfold RustVecU8Own
            refine Entails.trans ?_ (sepExists_intro _ 14)
            refine Entails.trans ?_ (sepExists_intro _ bufPtr)
            have hhdr24 : ((rb.sp - 96#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
              rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega)]; omega
            simp only [show (14 : Nat) ≠ 0 by decide, ↓reduceIte,
              show ((leBytes64 0x656d726f666c616d#64).take 6 ++
                leBytes64 0x656c69662064656d#64).length = 14 by decide,
              Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc, BitVec.reduceAdd]
            exact pure_sepConj_intro_left ⟨hhdr24, Nat.le_refl _, by decide, hbuf_ne, hbuf_bnd⟩
              (by sep_cancel)
          have hspe_sp : (ptsTo (rb.sp - 96#64) .full
                (leBytes128 (word128OfBytesLE cst16_off30Atom.bytes 0)) ∗
              ptsTo ((rb.sp - 96#64) + 16#64) .full (leBytes64 bufPtr ++ leBytes64 14#64) ∗
              ptsTo ((rb.sp - 96#64) + 32#64) .full
                (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ++
                  leBytes64 6#64) ∗
              (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
                ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64)) ∗
              m.Block bufPtr 14) ⊢
              SignalProtocolErrorAnyOwn m.Block (rb.sp - 96#64) .full := by
            rw [hcst_eq, ← ptsToU64_pair_eq (rb.sp - 96#64) (speTagBaseWord + 1#64) 14#64, hbuf14]
            sep_rw [hvec_sp]
            exact Entails.trans (by sep_perm)
              (pack_spe_invalid_state m.Block
                (msgBs := (leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64)
                (tail16 := leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ++
                  leBytes64 6#64)
                hsp48 rfl)
          sep_rw [hspe_sp]
          sym_call (cli_drop_glue_spe_any_atom_ok m (rb.sp - 96#64)
            (physAvail - mallocPhysCost 14) (slotsAvail - mallocSlotsCost 14)
            hpl_d hctx_d hrt hm)
          rw [ptsTo_cons4_u32 rb.x1 dqFile b0 b1 b2 b3 rest hf_bnd,
              ptsToUninit_add (addr := rb.x0) (m := 8) (n := 40) (by decide),
              ptsToUninit_add (addr := rb.x0 + 8#64) (m := 4) (n := 36) (by decide),
              ptsToUninit_add (addr := (rb.x0 + 8#64) + 4#64) (m := 4) (n := 32) (by decide),
              ptsToUninit_add (addr := ((rb.x0 + 8#64) + 4#64) + 4#64) (m := 16) (n := 16) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine reaches_mat_uninit (rb.x0 + 12#64) 4 (by sep_frame; exact Entails.rfl)
            fun pad4 hpad4 => ?_
          refine reaches_mat_uninit (rb.x0 + 32#64) 16 (by sep_frame; exact Entails.rfl)
            fun tail16 htail16 => ?_
          rw [hsub4]
          sym_steps; sym_stack_free; sym_ret
          rw [← ptsToU64_pair_eq (rb.x0 + 16#64) (rb.x1 + 4#64) (BitVec.ofNat 64 rest.length)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepExists_intro _ pad4)
          refine Entails.trans ?_ (sepExists_intro _ tail16)
          exact pure_sepConj_intro_left ⟨by omega, hpad4, htail16⟩ (by sep_cancel)
  · have hsid_none : splitId fileBs = none := by
      rcases fileBs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;>
        simp [splitId] at h4 ⊢
    dsimp only [SplitIdResultOwn]; rw [hsid_none]; dsimp only
    have hlen_tn : (BitVec.ofNat 64 fileBs.length).toNat = fileBs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym_steps; rw [hx2]; sym_branch hbls
    · sym_call hshim; sym_steps
      have hpure_alloc :
          1 ≤ (14#64 : BitVec 64).toNat ∧ (14#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (14#64 : BitVec 64).toNat ∧
          mallocPhysCost (14#64 : BitVec 64).toNat ≤ physAvail ∧
          mallocSlotsCost (14#64 : BitVec 64).toNat ≤ slotsAvail :=
        ⟨hpure_a.1, hpure_a.2.1, hpure_a.2.2.1, hpure_a.2.2.2, hphys, hslots⟩
      sym_call halloc
      sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
      obtain ⟨bufPtr, hbuf_eq⟩ : ∃ b, rb_ret.x0 = b := ⟨_, rfl⟩
      rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢
      change bufPtr.toNat + 14 ≤ 2 ^ 64 at hbuf_bnd
      rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 14#64)).toNat = 14 from rfl]
      sym_branch hoom
      · exfalso; exact hbuf_ne (beq_iff_eq.mp hoom)
      · rw [ptsToUninit_add (addr := bufPtr) (m := 8) (n := 6) (by decide),
            ptsToUninit_add (addr := rb.sp - 96#64) (m := 32) (n := 16) (by decide),
            ptsToUninit_add (addr := rb.x0) (m := 16) (n := 32) (by decide),
            ptsToUninit_add (addr := rb.x0 + 16#64) (m := 16) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps to 0xec
        refine reaches_prep_overlap14 bufPtr hbuf_bnd (by sep_frame; exact Entails.rfl) rfl ?_
        sym_steps to 0x100
        refine reaches_forget_ptsTo ((rb.sp - 96#64) + 32#64) 16
          (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_merge_uninit (rb.sp - 96#64) 32 16 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_stack_free; sym_ret
        rw [ze64_tr32_14, ze64_tr32_6, le128_append64]
        have hbuf14 : (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
            ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64)) =
            ptsTo bufPtr .full
              ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) := by
          have h := ptsTo_append (addr := bufPtr) (dq := .full)
            (bs1 := (leBytes64 0x656d726f666c616d#64).take 6)
            (bs2 := leBytes64 0x656c69662064656d#64) (by decide)
          simpa using h.symm
        have htag1 : (0x8000000000000001#64 : BitVec 64) = speTagBaseWord + 1#64 := rfl
        have hhdr24 : (rb.x0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        have hvec : (ptsToU64 (rb.x0 + 8#64) .full 14#64 ∗
            ptsTo (rb.x0 + 16#64) .full (leBytes64 bufPtr ++ leBytes64 14#64) ∗
            ptsTo bufPtr .full
              ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) ∗
            m.Block bufPtr 14) ⊢
            RustVecU8Own m.Block (rb.x0 + 8#64) .full
              ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) := by
          rw [← ptsToU64_pair_eq (rb.x0 + 16#64) bufPtr 14#64]
          unfold RustVecU8Own
          refine Entails.trans ?_ (sepExists_intro _ 14)
          refine Entails.trans ?_ (sepExists_intro _ bufPtr)
          simp only [show (14 : Nat) ≠ 0 by decide, ↓reduceIte,
            show ((leBytes64 0x656d726f666c616d#64).take 6 ++
              leBytes64 0x656c69662064656d#64).length = 14 by decide,
            Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc, BitVec.reduceAdd]
          exact pure_sepConj_intro_left ⟨hhdr24, Nat.le_refl _, by decide, hbuf_ne, hbuf_bnd⟩
            (by sep_cancel)
        have hspe : (ptsTo rb.x0 .full (leBytes64 0x8000000000000001#64 ++ leBytes64 14#64) ∗
            ptsTo (rb.x0 + 16#64) .full (leBytes64 bufPtr ++ leBytes64 14#64) ∗
            ptsTo (rb.x0 + 32#64) .full
              (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ++
                leBytes64 6#64) ∗
            (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
              ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64)) ∗
            m.Block bufPtr 14) ⊢
            SignalProtocolErrorAnyOwn m.Block rb.x0 .full := by
          rw [htag1, ← ptsToU64_pair_eq rb.x0 (speTagBaseWord + 1#64) 14#64, hbuf14]
          sep_rw [hvec]
          exact Entails.trans (by sep_perm)
            (pack_spe_invalid_state m.Block
              (msgBs := (leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64)
              (tail16 := leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ++
                leBytes64 6#64)
              hsret48 rfl)
        refine Entails.trans ?_ (bupd_intro _)
        sep_rw [hspe]; sep_cancel
    · exfalso
      simp only [decide_eq_false_iff_not, BitVec.le_def] at hbls
      rw [hlen_tn] at hbls
      change ¬ fileBs.length ≤ 3 at hbls; omega

end LibsignalBinary.Proofs.Cli.MainRunBundleLeaves

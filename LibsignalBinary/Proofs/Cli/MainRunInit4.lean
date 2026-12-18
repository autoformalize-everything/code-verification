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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit3 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves2

/-!
# `libsignal_cli::run` `Call::Init` `read_bundle` Stages 2b–5 (`+0x0c6c..+0x1318`, `Cli.MainRunInit4`)

Proves `run_init_0c6c_to_1290_at` (`registration-id` 4-byte check + `signed-pre-key` read &
`split_signed`) and unified `run_init_to_1318_at` (`+0x0654..+0x1318` through `kyber-pre-key` and
`one-time-pre-key`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit4
open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches ReachesAt MachineRegs regsOwn StackBelow emp ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_add fdCredit fsEntries sepConj_mono_left)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustAllocSym rustDeallocSym rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (IdentityKey ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word speTagBaseWord ResultNeg2AnyErrOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.IoDefs (IO_CALL_PHYS IO_CALL_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (ofLe32 readU32LE splitSigned pathBytes SplitSignedResultOwn)
open LibsignalBinary.Proofs.Cli.StoresDefs (regIdFileBytes PATH_PHYS PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn StoresState StoresOwn CliCallOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_storesDrop cliRunAtom)
open LibsignalBinary.Proofs.Cli.MainRunDefs (idKeyFileBytes spkFileBytes kpkFileBytes opkFileBytes BundleFileValidRead BundleAllValidRead bundleReadFileOpt readBundleData? storesPathSpec_frameX16 storesPathSpec_frameX30 CliMainRunLeafDeps VecU8Tail rustVecU8Own_open_slice)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached6 speAnyOwn_detach6)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (splitIdAtom splitSignedAtom readBundleClosureAtom pers_pair ptsToU64_pair_eq readSlice_leBytes64_pair reaches_prep_overlap14 reaches_prep_overlap22 extract_malformed_words extract_unreadable_slices readFileBundleSpec_frameX16 readFileBundleSpec_frameX30 read_file_bundle_sym_ok)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves2 (splitSignedSpec_frameX16 splitSignedSpec_frameX30 split_signed_atom_ok readBundleClosureSpec_frameX16 readBundleClosureSpec_frameX30 read_bundle_closure_atom_ok)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero reaches_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (sp_off_props hrm_to_io extract_ro_pts_bnd hrm_ro_61 hrm_ro_62 hrm_ro_a0 hrm_ro_65 hrm_ro_67 reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 reaches_forget_u64_3 liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub reaches_exit_cliRunSub)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (mov_lsr32_tr32 mov_w_zext_tr32 mov_w_zext_tr8 mov_lsr56_tr8 mov_lsr32_w_tr24 mov_lsr_w8_tr24 ptsToU64_eq_u32_pair ptsTo_reg4_eq le128_w128_le128 le32_tr32_ze64 reachesAt_mono_post InitBundlePass InitErrPost pack_overlap_spe6 reaches_forget_u64_6 reaches_finish_2b78 reaches_finish_2b28 reaches_finish_2adc)
open LibsignalBinary.Proofs.Cli.MainRunInit3 (INIT_READ5_PHYS INIT_READ5_SLOTS w64_pair_0 w64_pair_8 reaches_pack_spe22 run_init_to_074c_at run_init_074c_to_0c6c_at)
open LibsignalBinary.Generated.Cli (cst16_offa0Atom cst4_offcAtom lanon_003f00a79e91920624d59726495b7b90_13Atom lanon_003f00a79e91920624d59726495b7b90_61Atom lanon_003f00a79e91920624d59726495b7b90_62Atom lanon_003f00a79e91920624d59726495b7b90_65Atom lanon_003f00a79e91920624d59726495b7b90_67Atom rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom)
attribute [local irreducible] CliHwStorageInv
theorem opt_bind_some {α β : Type} (x : α) (f : α → Option β) : Bind.bind (some x) f = f x := rfl
theorem opt_bind_none {α β : Type} (f : α → Option β) : Bind.bind (none : Option α) f = none := rfl
theorem except_ok_toOpt {ε α : Type} (x : α) : (Except.ok x : Except ε α).toOption = some x := rfl
theorem except_err_toOpt {ε α : Type} (e : ε) : (Except.error e : Except ε α).toOption = none := rfl
private theorem reaches_pack_spe14 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (bufPtr w4 w5 : BitVec 64) {a b : List (BitVec 8)} (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + 14 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo bufPtr .full a ∗ ptsTo (bufPtr + 6#64) .full b ∗ block bufPtr 14) ∗ R) (ha : a.length = 6) (hb : b.length = 8)
    (hk : Reaches onExit pc (SpeDetached6 block (speTagBaseWord + 1#64) 14#64 bufPtr 14#64 w4 w5 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R (pack_overlap_spe6 (n := 14) ha hb (by decide) (by decide) hne hbnd))) hk
private theorem finish_mono {onExit : ProcessOutcome → Prop} {pc endPc : BitVec 64} {P1 P2 Q1 Q2 : SepProp}
    (hp : P1 ⊢ P2) (hq : Q1 ⊢ Q2) (hr : ReachesAt onExit pc endPc P2 Q1) : Reaches onExit pc P1 (fun pc' => ⌜pc' = endPc⌝ ∗ Q2) :=
  Reaches.mono_pre hp (reachesAt_mono_post hq hr)
private theorem zext_tr32_tr8 (w : BitVec 64) : BitVec.truncate 8 (BitVec.zeroExtend 64 (w.truncate 32)) = w.truncate 8 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
private theorem zext_hi32_tr24 (w : BitVec 64) : BitVec.truncate 24 (BitVec.zeroExtend 64 ((w >>> 32).truncate 32)) = (w >>> 32).truncate 24 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
private def cliRunSub11b4Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x11b4 }, align := 4, bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x02#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0xdd#8, 0x00#8, 0xb4#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xe9#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0x08#8, 0xe1#8, 0x40#8, 0xf8#8, 0xec#8, 0x07#8, 0x41#8, 0xb2#8, 0xc2#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x80#8, 0x3d#8, 0x08#8, 0xe0#8, 0x00#8, 0xf8#8, 0xc8#8, 0x02#8, 0x80#8, 0x52#8, 0xe8#8, 0xbb#8, 0x00#8, 0xf9#8, 0xe1#8, 0x6b#8, 0x42#8, 0xf9#8, 0xc1#8, 0x01#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xf7#8, 0xc7#8, 0x00#8, 0xf9#8, 0xf7#8, 0x03#8, 0x02#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xfb#8, 0x03#8, 0x09#8, 0xaa#8, 0xf9#8, 0x03#8, 0x1a#8, 0xaa#8, 0xfa#8, 0x03#8, 0x0c#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0xc7#8, 0x40#8, 0xf9#8,
    0xec#8, 0x03#8, 0x1a#8, 0xaa#8, 0xfa#8, 0x03#8, 0x19#8, 0xaa#8, 0xe9#8, 0x03#8, 0x1b#8, 0xaa#8, 0xff#8, 0x06#8, 0x00#8, 0xb1#8, 0x80#8, 0x0a#8, 0x00#8, 0x54#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x09#8, 0xaa#8, 0xe9#8, 0xb7#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xec#8, 0x6b#8, 0x42#8, 0xf9#8, 0xea#8, 0x6f#8, 0x42#8, 0xf9#8, 0xfb#8, 0x73#8, 0x42#8, 0xf9#8, 0xe2#8, 0xeb#8, 0x44#8, 0xb9#8, 0x9f#8, 0x09#8, 0x00#8, 0xb1#8, 0x01#8, 0x0b#8, 0x00#8, 0x54#8, 0xe8#8, 0x7b#8, 0x42#8, 0xf9#8, 0xe2#8, 0xc7#8, 0x00#8, 0xf9#8, 0x03#8, 0x00#8, 0x00#8, 0x90#8, 0x63#8, 0x00#8, 0x00#8, 0x91#8, 0xf7#8, 0x7f#8, 0x42#8, 0xf9#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xa4#8, 0x01#8, 0x80#8, 0x52#8, 0xea#8, 0xbf#8, 0x00#8, 0xf9#8, 0xf9#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe8#8, 0xaf#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xec#8, 0x6b#8, 0x42#8, 0xf9#8, 0xe9#8, 0x6f#8, 0x42#8, 0xf9#8, 0xfa#8, 0x73#8, 0x42#8, 0xf9#8, 0xe2#8, 0x77#8, 0x42#8, 0xf9#8, 0x9f#8, 0x09#8, 0x00#8, 0xb1#8, 0x01#8, 0x40#8, 0x00#8, 0x54#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x1a#8, 0xaa#8, 0xf7#8, 0xa7#8, 0x14#8, 0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xec#8, 0x6b#8, 0x42#8, 0xf9#8, 0xea#8, 0x6f#8, 0x42#8, 0xf9#8, 0xe9#8, 0x73#8, 0x42#8, 0xf9#8, 0xf7#8, 0xeb#8, 0x44#8, 0xb9#8, 0x9f#8, 0x09#8, 0x00#8, 0xb1#8, 0x81#8, 0x44#8, 0x00#8, 0x54#8, 0xe8#8, 0x7b#8, 0x42#8, 0xf9#8, 0xf8#8, 0x7f#8, 0x42#8, 0xf9#8, 0x03#8, 0x00#8, 0x00#8, 0x90#8, 0x63#8, 0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0x04#8, 0x02#8, 0x80#8, 0x52#8, 0xe9#8, 0xab#8, 0x13#8, 0xa9#8, 0xe8#8, 0x9b#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xec#8, 0x6b#8, 0x42#8, 0xf9#8,
    0xe1#8, 0x6f#8, 0x42#8, 0xf9#8, 0xee#8, 0x73#8, 0x42#8, 0xf9#8, 0xf9#8, 0x77#8, 0x42#8, 0xf9#8, 0x9f#8, 0x09#8, 0x00#8, 0xb1#8, 0x21#8, 0x44#8, 0x00#8, 0x54#8, 0xfc#8, 0x03#8, 0x18#8, 0xaa#8, 0xf8#8, 0x03#8, 0x0e#8, 0x91#8, 0xee#8, 0x6b#8, 0x12#8, 0xa9#8, 0x99#8, 0x86#8, 0x00#8, 0xb4#8, 0xe1#8, 0x8b#8, 0x00#8, 0xf9#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x0e#8, 0xaa#8, 0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x6b#8, 0x42#8, 0xf9#8, 0xe9#8, 0xdb#8, 0x44#8, 0xb9#8, 0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0xe9#8, 0x1f#8, 0x01#8, 0xb9#8, 0xa1#8, 0x86#8, 0x00#8, 0x54#8, 0xe0#8, 0x73#8, 0x42#8, 0xf9#8, 0xe1#8, 0x77#8, 0x42#8, 0xf9#8, 0xe8#8, 0x43#8, 0x13#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x53#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x41#8, 0x89#8, 0x00#8, 0x54#8, 0xe8#8, 0x63#8, 0x53#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8,
    0xac#8, 0x99#8, 0x00#8, 0x54#8, 0x48#8, 0xb7#8, 0x00#8, 0x35#8, 0xe9#8, 0x0f#8, 0x41#8, 0xb2#8, 0xc2#8, 0x05#8, 0x00#8, 0x14#8, 0xea#8, 0xbb#8, 0x40#8, 0xf9#8, 0x38#8, 0xfd#8, 0x78#8, 0xd3#8, 0x5a#8, 0x7c#8, 0x08#8, 0x53#8, 0x48#8, 0xfc#8, 0x60#8, 0xd3#8, 0x5c#8, 0xfc#8, 0x78#8, 0xd3#8, 0x0b#8, 0x00#8, 0x00#8, 0x90#8, 0x6b#8, 0x01#8, 0x00#8, 0x91#8, 0x57#8, 0xfd#8, 0x60#8, 0xd3#8, 0x8d#8, 0x00#8, 0x80#8, 0x52#8, 0xfb#8, 0x03#8, 0x09#8, 0xaa#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xef#8, 0x03#8, 0x1a#8, 0x2a#8, 0xee#8, 0x03#8, 0x08#8, 0x2a#8, 0xf0#8, 0x05#8, 0x00#8, 0x14#8, 0xee#8, 0xef#8, 0x44#8, 0xb9#8, 0x78#8, 0xff#8, 0x78#8, 0xd3#8, 0x57#8, 0xfd#8, 0x60#8, 0xd3#8, 0xeb#8, 0x7b#8, 0x42#8, 0xf9#8, 0xed#8, 0x7f#8, 0x42#8, 0xf9#8, 0x4f#8, 0x7c#8, 0x08#8, 0x53#8, 0xdc#8, 0x7d#8, 0x18#8, 0x53#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xd3#8, 0x05#8, 0x00#8, 0x14#8],
  relocs := [
    { offset := 0x000, kind := .call26, target := .sym rustNoAllocShimSym false, addend := 0 }, { offset := 0x00c, kind := .call26, target := .sym rustAllocSym false, addend := 0 },
    { offset := 0x014, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_65Atom.id 0, addend := 0 }, { offset := 0x018, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_65Atom.id 0, addend := 0 },
    { offset := 0x064, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0x090, kind := .call26, target := .atom splitSignedAtom.id 0, addend := 0 },
    { offset := 0x0b4, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_62Atom.id 0, addend := 0 }, { offset := 0x0b8, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_62Atom.id 0, addend := 0 },
    { offset := 0x0dc, kind := .call26, target := .atom readBundleClosureAtom.id 0, addend := 0 }, { offset := 0x104, kind := .call26, target := .atom splitSignedAtom.id 0, addend := 0 },
    { offset := 0x128, kind := .adrpHi21, target := .atom cst16_offa0Atom.id 0, addend := 0 }, { offset := 0x12c, kind := .addLo12, target := .atom cst16_offa0Atom.id 0, addend := 0 },
    { offset := 0x148, kind := .call26, target := .atom readBundleClosureAtom.id 0, addend := 0 }, { offset := 0x184, kind := .call26, target := .atom splitIdAtom.id 0, addend := 0 },
    { offset := 0x1a8, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserialize" false, addend := 0 },
    { offset := 0x1e4, kind := .adrpHi21, target := .atom cst4_offcAtom.id 0, addend := 0 }, { offset := 0x1e8, kind := .addLo12, target := .atom cst4_offcAtom.id 0, addend := 0 }] }
#derive_code_word_tree cliRunSub11b4Atom
set_option maxRecDepth 100000 in
private theorem cliRunSub11b4Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub11b4Atom 0x11b4 = true := by decide
private def cliRunSub0c6cAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x0c6c }, align := 4,
  bytes := [0xff#8, 0x06#8, 0x00#8, 0xb1#8, 0xe0#8, 0x03#8, 0x00#8, 0x54#8, 0x3f#8, 0x13#8, 0x00#8, 0xf1#8, 0xc1#8, 0x0b#8, 0x00#8, 0x54#8, 0xe8#8, 0xd3#8, 0x40#8, 0xf9#8, 0x03#8, 0x00#8, 0x00#8, 0x90#8, 0x63#8, 0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0x19#8, 0x01#8, 0x40#8, 0xb9#8, 0xc4#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfb#8, 0x6f#8, 0x42#8, 0xf9#8, 0xe1#8, 0x73#8, 0x42#8, 0xf9#8, 0xe8#8, 0x07#8, 0x40#8, 0x91#8, 0x08#8, 0x41#8, 0x1d#8, 0x91#8, 0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf7#8, 0xab#8, 0x4b#8, 0xf9#8, 0xf9#8, 0x67#8, 0x01#8, 0xb9#8, 0xff#8, 0x06#8, 0x00#8, 0xb1#8, 0x80#8, 0x27#8, 0x00#8, 0x54#8, 0xe9#8, 0xaf#8, 0x4b#8, 0xf9#8, 0xe2#8, 0xb3#8, 0x4b#8, 0xf9#8, 0x2c#8, 0x00#8, 0x80#8, 0x92#8, 0xf7#8, 0xbb#8, 0x00#8, 0xf9#8, 0x47#8, 0x01#8, 0x00#8, 0x14#8],
  relocs := [
    { offset := 0x014, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_61Atom.id 0, addend := 0 }, { offset := 0x018, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_61Atom.id 0, addend := 0 },
    { offset := 0x030, kind := .call26, target := .atom rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id 0, addend := 0 }, { offset := 0x048, kind := .call26, target := .sym "_RNvCs4gLz47EVBAN_16libsignal_cli_io9read_file" false, addend := 0 }] }
set_option maxRecDepth 100000 in
private theorem cliRunSub0c6cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub0c6cAtom 0x0c6c = true := by decide
private def cliRunSub1aa8Atom : CodeAtom := { id := { unit := "__cli_run_sub", idx := 0x1aa8 }, align := 4, relocs := [], bytes := [0x58#8, 0xff#8, 0x78#8, 0xd3#8, 0xfb#8, 0x03#8, 0x1a#8, 0xaa#8, 0x5a#8, 0x7c#8, 0x08#8, 0x53#8, 0x48#8, 0xfc#8, 0x60#8, 0xd3#8, 0xeb#8, 0x7b#8, 0x42#8, 0xf9#8, 0xed#8, 0x7f#8, 0x42#8, 0xf9#8, 0x37#8, 0xfd#8, 0x60#8, 0xd3#8, 0x5c#8, 0xfc#8, 0x78#8, 0xd3#8, 0xf9#8, 0x03#8, 0x09#8, 0x2a#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xef#8, 0x03#8, 0x1a#8, 0x2a#8, 0xee#8, 0x03#8, 0x08#8, 0x2a#8, 0xea#8, 0x03#8, 0x19#8, 0xaa#8, 0x13#8, 0x04#8, 0x00#8, 0x14#8] }
set_option maxRecDepth 100000 in
private theorem cliRunSub1aa8Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1aa8Atom 0x1aa8 = true := by decide
private def cliRunSub1b60Atom : CodeAtom := { id := { unit := "__cli_run_sub", idx := 0x1b60 }, align := 4, relocs := [], bytes := [0xee#8, 0xef#8, 0x44#8, 0xb9#8, 0x48#8, 0xfd#8, 0x60#8, 0xd3#8, 0x38#8, 0xfd#8, 0x78#8, 0xd3#8, 0xeb#8, 0x7b#8, 0x42#8, 0xf9#8, 0xed#8, 0x7f#8, 0x42#8, 0xf9#8, 0xfb#8, 0x03#8, 0x09#8, 0xaa#8, 0xe9#8, 0x03#8, 0x17#8, 0x2a#8, 0xe1#8, 0xab#8, 0x40#8, 0xf9#8, 0xef#8, 0x7e#8, 0x08#8, 0x53#8, 0xdc#8, 0x7d#8, 0x18#8, 0x53#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xe9#8, 0xc7#8, 0x00#8, 0xf9#8, 0xf7#8, 0x03#8, 0x08#8, 0x2a#8, 0xd2#8, 0x03#8, 0x00#8, 0x14#8, 0xd8#8, 0xfd#8, 0x78#8, 0xd3#8, 0xe9#8, 0x03#8, 0x1a#8, 0xaa#8, 0x3a#8, 0x7f#8, 0x08#8, 0x53#8, 0x28#8, 0xff#8, 0x60#8, 0xd3#8, 0xeb#8, 0x7b#8, 0x42#8, 0xf9#8, 0xed#8, 0x7f#8, 0x42#8, 0xf9#8, 0x37#8, 0xfc#8, 0x60#8, 0xd3#8, 0x3c#8, 0xff#8, 0x78#8, 0xd3#8, 0xea#8, 0x03#8, 0x01#8, 0x2a#8, 0xe1#8, 0xab#8, 0x40#8, 0xf9#8, 0xfb#8, 0x03#8, 0x0e#8, 0xaa#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xef#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x09#8, 0xaa#8, 0xf9#8, 0xc7#8, 0x00#8, 0xf9#8, 0xee#8, 0x03#8, 0x08#8, 0x2a#8, 0xc1#8, 0x03#8, 0x00#8, 0x14#8] }
set_option maxRecDepth 100000 in
private theorem cliRunSub1b60Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1b60Atom 0x1b60 = true := by decide
attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  storesPathSpec_frameX16 storesPathSpec_frameX30 readFileBundleSpec_frameX16 readFileBundleSpec_frameX30 splitSignedSpec_frameX16 splitSignedSpec_frameX30
  readBundleClosureSpec_frameX16 readBundleClosureSpec_frameX30 readSlice_leBytes64_pair le128_w128_le128 le32_tr32_ze64 w64_pair_0 w64_pair_8

/-! ## 1. Stages 2b & 3 (`+0x0c6c..+0x1290`): `regId` Check & `signed-pre-key` -/

set_option maxHeartbeats 400000 in
private theorem run_init_0df0_reg_len_err_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortEnv Q : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pan : Bool) (rb0 rbL : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr : BitVec 64)
    (lCap bCap rCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry) (rName bundleDir lName regBs input tape : List (BitVec 8))
    (rDev : BitVec 8) (ik : IdentityKey) (st : StoresState) (pa2 sa2 physFloor slotsFloor remCap : Nat) (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64) (hr_le : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hr_ne : rPtr ≠ 0#64) (hr_bnd : rPtr.toNat + rCap ≤ 2 ^ 64)
    (hstack : 96 + m.mallocStackNeed + m.freeStackNeed ≤ remCap) (hpan0 : pan = false) (hpa_in : mallocPhysCost 14 ≤ pa2) (hsa_in : mallocSlotsCost 14 ≤ sa2) (hpa_fl : physFloor ≤ pa2 - mallocPhysCost 14) (hsa_fl : slotsFloor ≤ sa2 - mallocSlotsCost 14)
    (hsp : rbL.sp = spF) (hx19 : rbL.x19 = storesPtr) (hx20 : rbL.x20 = sretPtr) (hx21 : rbL.x21 = BitVec.ofNat 64 lCap) (hx23 : rbL.x23 = BitVec.ofNat 64 rCap) (hsimd : RunSimdSaved rb0 rbL)
    (herr : InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x0df0#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbL ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗ ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  have v0df0 := hpl.hrm.no_veneers cliRunAtom.id 0x0df0; have v0dfc := hpl.hrm.no_veneers cliRunAtom.id 0x0dfc
  have hrbL : rbL = { rbL with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x23 := BitVec.ofNat 64 rCap } := by
    cases rbL; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx23]
  rw [hrbL]; refine reaches_vecTail_to_raw m.Block rCap rPtr regBs hr_le hr_ne hr_bnd (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt); have hcsA := ‹CalleeSavedPreserved _ _›; sym_steps to 0x0dfc
  have hpure_a14 : 1 ≤ (14#64 : BitVec 64).toNat ∧ (14#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧
      (1#64 : BitVec 64).toNat ≤ (14#64 : BitVec 64).toNat ∧ mallocPhysCost (14#64 : BitVec 64).toNat ≤ pa2 ∧ mallocSlotsCost (14#64 : BitVec 64).toNat ≤ sa2 :=
    ⟨by decide, by decide, by decide, by decide, hpa_in, hsa_in⟩
  sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.hrm.runtime hrt hm); have hcsB := ‹CalleeSavedPreserved _ _›; have hsimdB := runSimdSaved_step hcsB (runSimdSaved_step hcsA hsimd)
  sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩; rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 14#64)).toNat = 14 from rfl] at hbuf_bnd ⊢
  sym_bind_regs rbAlloc; have hbuf_eq : rb_ret.x0 = rbAlloc.x0 := rfl; rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢; sym_branch hoom
  · exfalso; exact hbuf_ne (beq_iff_eq.mp hoom)
  · have hro67 := Entails.trans (hrm_ro_67 hctx) (extract_malformed_words pl)
    refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro67))) ?_
    rw [ptsToUninit_add (addr := rbAlloc.x0) (m := 8) (n := 6) (by decide)]; sym_steps to 0x0e34
    refine reaches_prep_overlap14 rbAlloc.x0 hbuf_bnd (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_; sym_steps to 0x0e50; sym_step
    refine reaches_pack_spe14 m.Block rbAlloc.x0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) 15#64 hbuf_ne hbuf_bnd (by sep_frame; exact Entails.rfl) (by simp) rfl ?_
    rw [ptsToUninit_add (addr := spF + 0x130#64) (m := 0x48) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_u64 (spF + 0x180#64) (word64OfBytesLE ik.publicKey.bytes.toList 0) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x190#64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x1a8#64) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbE
    exact finish_mono (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_cancel) herr
      (reaches_finish_2b78 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr rPtr lPtr bPtr rCap lCap bCap qTail
        (speTagBaseWord + 1#64) 14#64 rbAlloc.x0 14#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) 15#64 dqIn dqFs dqTape entries rName lName input tape rDev st
        physFloor slotsFloor (pa2 - mallocPhysCost 14) (sa2 - mallocSlotsCost 14) remCap hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm hsp_al hsp_bnd hsret (by omega)
        hr63 hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, mov_lsr56_tr8 rbAlloc.x0, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimdB)
set_option maxHeartbeats 400000 in
private theorem run_init_0cb8_spk_err_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortEnv Q : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pan : Bool) (rb0 rbS : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr spPtr : BitVec 64)
    (lCap bCap rCap spCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry) (rName bundleDir lName input tape : List (BitVec 8))
    (rDev : BitVec 8) (ik : IdentityKey) (st : StoresState) (paS saS physFloor slotsFloor remCap : Nat) (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64) (hr63 : rCap < 2 ^ 63) (hsp63 : spCap < 2 ^ 63) (hstack : 96 + m.mallocStackNeed + m.freeStackNeed ≤ remCap) (hpan0 : pan = false)
    (hpa_in : mallocPhysCost 22 ≤ paS) (hsa_in : mallocSlotsCost 22 ≤ saS) (hpa_fl : physFloor ≤ paS - mallocPhysCost 22) (hsa_fl : slotsFloor ≤ saS - mallocSlotsCost 22)
    (hsp : rbS.sp = spF) (hx19 : rbS.x19 = storesPtr) (hx20 : rbS.x20 = sretPtr) (hx21 : rbS.x21 = BitVec.ofNat 64 lCap) (hx26 : rbS.x26 = bPtr) (hx27 : rbS.x27 = spPtr) (hsimd : RunSimdSaved rb0 rbS)
    (herr : InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x0cb8#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbS ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x130#64) 0x34 ∗ ptsToUninit (spF + 0x164#64) 4 ∗ ptsToUninit (spF + 0x168#64) 8 ∗ ptsToUninit (spF + 0x170#64) 8 ∗ ptsToUninit (spF + 0x178#64) 8 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗ ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗
        ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToU64 (spF + 0x4d0#64) .full (BitVec.ofNat 64 spCap) ∗ ptsToU64 (spF + 0x4d8#64) .full spPtr ∗
        ptsToU64 (spF + 0x4e0#64) .full (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length) ∗ ptsToUninit (spF + 0x4e8#64) 24 ∗ ptsToU64 (spF + 0x1750#64) .full (-1#64) ∗ ptsToUninit (spF + 0x1758#64) 16 ∗ ptsToUninit (spF + 0x1768#64) 24 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        RawHeapBuf m.Block spCap spPtr ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paS saS ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  have vSub := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub11b4Atom.id) (startOff := 0x11b4) hpl.hrm.no_veneers
  have v000 := vSub cliRunSub11b4Atom.id 0x000; have v00c := vSub cliRunSub11b4Atom.id 0x00c; have v064 := vSub cliRunSub11b4Atom.id 0x064
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hrbS : rbS = { rbS with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x26 := bPtr, x27 := spPtr } := by
    cases rbS; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx26, hx27]
  rw [hrbS]; sym_steps to 0x0cc4; sym_branch _hcmnS
  refine reaches_enter_cliRunSub cliRunSub11b4Atom 0x11b4 0x000 cliRunSub11b4Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftRunSymOk cliRunSub11b4Atom 0x11b4 (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)); have hcsS3 := ‹CalleeSavedPreserved _ _›; sym_steps to 0x00c
  have hpure_a22 : 1 ≤ (22#64 : BitVec 64).toNat ∧ (22#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧
      (1#64 : BitVec 64).toNat ≤ (22#64 : BitVec 64).toNat ∧ mallocPhysCost (22#64 : BitVec 64).toNat ≤ paS ∧ mallocSlotsCost (22#64 : BitVec 64).toNat ≤ saS :=
    ⟨by decide, by decide, by decide, by decide, hpa_in, hsa_in⟩
  sym_call (liftRunSymOk cliRunSub11b4Atom 0x11b4 (rust_alloc_in_runtime_ctx m paS saS hpl.hrm.runtime hrt hm))
  have hcsS4 := ‹CalleeSavedPreserved _ _›; have hsimdS4 := runSimdSaved_step hcsS4 (runSimdSaved_step hcsS3 hsimd)
  sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩; rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)).toNat = 22 from rfl] at hbuf_bnd ⊢
  sym_bind_regs rbAlloc; have hbuf_eq : rb_ret.x0 = rbAlloc.x0 := rfl; rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢; sym_branch hoom
  · exfalso; exact hbuf_ne (beq_iff_eq.mp hoom)
  · have hro65 := Entails.trans (hrm_ro_65 hctx) (extract_unreadable_slices pl)
    rw [← shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub11b4Atom.id lanon_003f00a79e91920624d59726495b7b90_65Atom.id 0x11b4] at hro65
    refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro65))) ?_
    rw [ptsToUninit_add (addr := rbAlloc.x0) (m := 16) (n := 6) (by decide)]; sym_steps to 0x034
    refine reaches_prep_overlap22 rbAlloc.x0 hbuf_bnd (by sep_frame; exact Entails.rfl) rfl ?_; sym_steps to 0x044
    refine reaches_pack_spe22 m.Block rbAlloc.x0 (pl.atomAddr cst4_offcAtom.id) 4#64 hbuf_ne hbuf_bnd (by sep_frame; exact Entails.rfl) (by simp) rfl ?_
    refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x164#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_; refine reaches_merge_uninit (spF + 0x130#64) 0x34 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x130#64) 0x38 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x180#64) (word64OfBytesLE ik.publicKey.bytes.toList 0) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x190#64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x1a8#64) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_3 (spF + 0x4d0#64) (BitVec.ofNat 64 spCap) spPtr (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x1750#64) (-1#64) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1750#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have h_err_1230 : ∀ (rbQ : MachineRegs), rbQ.sp = spF → rbQ.x2 = 22#64 → rbQ.x9 = rbAlloc.x0 → rbQ.x12 = speTagBaseWord + 1#64 →
        rbQ.x19 = storesPtr → rbQ.x20 = sretPtr → rbQ.x21 = BitVec.ofNat 64 lCap → rbQ.x23 = -1#64 → RunSimdSaved rb0 rbQ →
        Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub11b4Atom.id 0x11b4).atomAddr cliRunSub11b4Atom.id + 0x07c#64)
          (ctx ∗ CodeAtomLoaded cliRunSub11b4Atom (shiftAtomPl pl cliRunAtom.id cliRunSub11b4Atom.id 0x11b4) ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbQ ∗ StackBelow spF remCap ∗
            ptsToUninit (spF + 0x130#64) 0x40 ∗ ptsTo (spF + 0x170#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 22#64))) ∗
            ptsToUninit (spF + 0x178#64) 8 ∗ ptsToUninit (spF + 0x180#64) 8 ∗ ptsToUninit (spF + 0x188#64) 8 ∗ ptsToUninit (spF + 0x190#64) 8 ∗
            ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToUninit (spF + 0x1a8#64) 16 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
            ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
            ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
            SpeDetached6 m.Block (speTagBaseWord + 1#64) 22#64 rbAlloc.x0 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64 ∗
            RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗
            StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap (paS - mallocPhysCost 22) (saS - mallocSlotsCost 22) ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
          (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
      intro rbQ hspQ hx2Q hx9Q hx12Q hx19Q hx20Q hx21Q hx23Q hsimdQ
      have hrbQ : rbQ = { rbQ with sp := spF, x2 := 22#64, x9 := rbAlloc.x0, x12 := speTagBaseWord + 1#64, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x23 := -1#64 } := by
        cases rbQ; dsimp only at *; rw [hspQ, hx2Q, hx9Q, hx12Q, hx19Q, hx20Q, hx21Q, hx23Q]
      rw [hrbQ]; sym_steps to 0x080; sym_branch _hcmnS2; sym_steps to 0x204; sym_step
      refine reaches_exit_cliRunSub cliRunSub11b4Atom 0x11b4 0x19c4 0x2b78 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x170#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_merge_uninit (spF + 0x130#64) 0x40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbE
      exact finish_mono (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_cancel) herr
        (reaches_finish_2b78 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr rPtr lPtr bPtr rCap lCap bCap qTail
          (speTagBaseWord + 1#64) 22#64 rbAlloc.x0 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64 dqIn dqFs dqTape entries rName lName input tape rDev st
          physFloor slotsFloor (paS - mallocPhysCost 22) (saS - mallocSlotsCost 22) remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret (by omega)
          hr63 hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl rfl rfl rfl rfl
          ⟨rfl, rfl, rfl, rfl, mov_lsr56_tr8 rbAlloc.x0, rfl, rfl, rfl, rfl, shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub11b4Atom.id cst4_offcAtom.id 0x11b4, rfl⟩ hsimdQ)
    sym_branch hsp_cbz
    · have hsp0 : spCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hsp_cbz
      subst hsp0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_bind_regs rbQ
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel) (h_err_1230 rbQ rfl rfl rfl rfl rfl rfl rfl rfl hsimdS4)
    · have hsp_ne0 : spCap ≠ 0 := fun h0 => by subst h0; simp at hsp_cbz
      refine reaches_raw_ne_zero m.Block spPtr hsp_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x064; sym_call (liftRunSymOk cliRunSub11b4Atom 0x11b4 (dealloc_no_refund_in_runtime_ctx m spPtr spCap (paS - mallocPhysCost 22) (saS - mallocSlotsCost 22) hpl_d hrt hm))
      have hcsS5 := ‹CalleeSavedPreserved _ _›; sym_steps to 0x07c
      refine reaches_forget_ptsTo (spF + 0x188#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_; sym_bind_regs rbQ
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel)
        (h_err_1230 rbQ rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcsS5 hsimdS4))
set_option maxHeartbeats 400000 in
private theorem run_init_1230_to_1290_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pan : Bool) (rb0 rbQ : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr : BitVec 64) (lCap bCap rCap sCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry) (rName bundleDir lName idBs regBs spkFile input tape : List (BitVec 8)) (rDev : BitVec 8) (ik : IdentityKey) (regId : BitVec 32) (st : StoresState) (paS saS physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hr63 : rCap < 2 ^ 63) (hs_le : spkFile.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hs_ne : sPtr ≠ 0#64) (hs_bnd : sPtr.toNat + sCap ≤ 2 ^ 64)
    (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs) (hidDec : decodeIdentityKey idBs = .ok ik)
    (hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs) (hru_ok : readU32LE regBs = some regId) (hspkRead : bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile)
    (hpa_in : 3 * mallocPhysCost 14 ≤ paS) (hsa_in : 3 * mallocSlotsCost 14 ≤ saS) (hpa_fl : physFloor ≤ paS - 3 * mallocPhysCost 14) (hsa_fl : slotsFloor ≤ saS - 3 * mallocSlotsCost 14)
    (hspQ : rbQ.sp = spF) (hx2Q : rbQ.x2 = BitVec.ofNat 64 spkFile.length) (hx9Q : rbQ.x9 = sPtr) (hx19Q : rbQ.x19 = storesPtr) (hx20Q : rbQ.x20 = sretPtr)
    (hx21Q : rbQ.x21 = BitVec.ofNat 64 lCap) (hx22Q : rbQ.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16) (hx23Q : rbQ.x23 = BitVec.ofNat 64 sCap) (hx26Q : rbQ.x26 = bPtr) (hx28Q : rbQ.x28 = BitVec.ofNat 64 bundleDir.length) (hsimdQ : RunSimdSaved rb0 rbQ)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (spkKeyRaw spkSig : List (BitVec 8)) (spkId : BitVec 32) (pa3 sa3 : Nat) (rb3 : MachineRegs), splitSigned spkFile = some (spkId, spkKeyRaw, spkSig) →
      paS - 3 * mallocPhysCost 14 ≤ pa3 → saS - 3 * mallocSlotsCost 14 ≤ sa3 →
      rb3.sp = spF → rb3.x0 = spF + 0x4d0#64 → rb3.x1 = bPtr → rb3.x2 = BitVec.ofNat 64 bundleDir.length → rb3.x3 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id →
      rb3.x4 = 13#64 → rb3.x19 = storesPtr → rb3.x20 = sretPtr → rb3.x21 = BitVec.ofNat 64 lCap → rb3.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 →
      rb3.x23 = 64#64 → rb3.x25 = bPtr → rb3.x27 = BitVec.ofNat 64 spkKeyRaw.length → rb3.x28 = BitVec.ofNat 64 bundleDir.length → RunSimdSaved rb0 rb3 →
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1290#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb3 ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x130#64) 0x28 ∗
          ptsToU64 (spF + 0x158#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗ ptsToUninit (spF + 0x160#64) 4 ∗ ptsToU32 (spF + 0x164#64) .full regId ∗
          ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 0x178#64) .full (sPtr + 4#64) ∗
          ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToU64 (spF + 0x188#64) .full (spkId.zeroExtend 64) ∗
          ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
          CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
          ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa3 sa3 ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x1230#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbQ ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x130#64) 0x34 ∗
        ptsToU32 (spF + 0x164#64) .full regId ∗ ptsToUninit (spF + 0x168#64) 8 ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToUninit (spF + 0x178#64) 8 ∗
        ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paS saS ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  have v090 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub11b4Atom.id) (startOff := 0x11b4) hpl.hrm.no_veneers cliRunSub11b4Atom.id 0x090
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hs_ne_neg1 : BitVec.ofNat 64 sCap + 1#64 ≠ 0#64 := by clear * - hs63; bv_omega
  have hrbQ : rbQ = { rbQ with sp := spF, x2 := BitVec.ofNat 64 spkFile.length, x9 := sPtr, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x22 := word64OfBytesLE ik.publicKey.bytes.toList 16, x23 := BitVec.ofNat 64 sCap, x26 := bPtr, x28 := BitVec.ofNat 64 bundleDir.length } := by
    cases rbQ; dsimp only at *; rw [hspQ, hx2Q, hx9Q, hx19Q, hx20Q, hx21Q, hx22Q, hx23Q, hx26Q, hx28Q]
  rw [hrbQ]; refine reaches_enter_cliRunSub cliRunSub11b4Atom 0x11b4 0x07c cliRunSub11b4Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x080; sym_branch hcmnS2
  · exfalso; exact hs_ne_neg1 (beq_iff_eq.mp hcmnS2)
  · sym_steps to 0x090; sym_call (liftRunAtomOk cliRunSub11b4Atom 0x11b4 (split_signed_atom_ok m (spF + 0x4d0#64) sPtr .full spkFile paS saS hpl.parse hpl_d (cliAllLoadedCtx_to_parse hctx) hctx_d hrt hm))
    have hcsSS := ‹CalleeSavedPreserved _ _›; have hsimdSS := runSimdSaved_step hcsSS hsimdQ
    cases hspkSplit : splitSigned spkFile with
    | none =>
      have hpan0 : pan = false := hb_panic (by unfold readBundleData?; rw [hidRead, opt_bind_some, hidDec, except_ok_toOpt, opt_bind_some, hregRead, opt_bind_some, hru_ok, opt_bind_some, hspkRead, opt_bind_some, hspkSplit, opt_bind_none])
      dsimp only [SplitSignedResultOwn]; rw [hspkSplit]; dsimp only; sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d0#64)]; sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hw0_ne, _⟩
      sep_rw [Entails.of_eq (ptsToU64_eq_u32_pair (spF + 0x4e8#64) .full w3)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hw0_add2 : w0 + 2#64 ≠ 0#64 := by dsimp [resultOkNeg2Word] at hw0_ne; clear * - hw0_ne; bv_omega
      sym_steps to 0x0a8; sym_branch hss_ok
      · sym_steps to 0x228; sym_step
        refine reaches_exit_cliRunSub cliRunSub11b4Atom 0x11b4 0x1974 0x2b28 (by decide) (by sep_frame; exact Entails.rfl) ?_; sep_rw [Entails.of_eq (ptsToU64_eq_u32_pair (spF + 0x4e8#64) .full w3).symm]
        refine reaches_forget_u64_6 (spF + 0x4d0#64) w0 w1 w2 w3 w4 w5 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_vecTail_to_raw m.Block sCap sPtr spkFile hs_le hs_ne hs_bnd (by sep_frame; exact Entails.rfl) ?_; refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u32 (spF + 0x164#64) regId (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 0x34 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0x180#64) (word64OfBytesLE ik.publicKey.bytes.toList 0) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x190#64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x188#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0x1a8#64) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rbE
        exact finish_mono (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_cancel) (herr hpan0)
          (reaches_finish_2b28 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr sPtr rPtr lPtr bPtr sCap rCap lCap bCap qTail
            w0 w1 w2 w3 w4 w5 dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor (paS - 2 * mallocPhysCost 14) (saS - 2 * mallocSlotsCost 14) remCap
            hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hs63 hr63 hl_le hl63 hl_ne hl_bnd hb63 hpan0 (by omega) (by omega) rfl rfl rfl rfl
            ⟨rfl, rfl, rfl, rfl, mov_lsr56_tr8 w2, zext_tr32_tr8 w3,
             by dsimp only [rbE]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega, show 8 + i < 32 by omega, show 8 + i < 64 by omega],
             zext_hi32_tr24 w3, by dsimp only [rbE]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega, show 24 + i < 32 by omega, show 24 + i < 64 by omega, Nat.add_left_comm, ← Nat.add_assoc], rfl, rfl⟩ hsimdSS)
      · exfalso; exact hw0_add2 (bne_eq_false_iff_eq.mp hss_ok)
    | some triple =>
      rcases triple with ⟨spkId, spkKeyRaw, spkSig⟩
      dsimp only [SplitSignedResultOwn]; rw [hspkSplit]; dsimp only; sym_open_inv as ⟨padSpk4, _, hpadSpk4⟩
      rw [ptsToUninit_add (addr := spF + 0x130#64) (m := 0x28) (n := 12) (by decide), ptsToUninit_add (addr := (spF + 0x130#64) + 0x28#64) (m := 8) (n := 4) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0a8; sym_branch _hss_err; sym_steps to 0x0dc
      refine reaches_exit_cliRunSub cliRunSub11b4Atom 0x11b4 0x0dc 0x1290 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_3 (spF + 0x4d0#64) resultOkNeg2Word (sPtr + 4#64) (BitVec.ofNat 64 spkKeyRaw.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x4e8#64) spkId (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (spF + 0x4ec#64) 4 (by sep_frame; exact Entails.rfl) hpadSpk4 ?_
      refine reaches_forget_u64_2 (spF + 0x4f0#64) (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) 64#64 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x4e8#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4e8#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; sym_bind_regs rb3
      exact Reaches.mono_pre (by dsimp only [ptsToU32, ptsToU64]; simp only [BitVec.add_assoc]; sep_cancel)
        (hok spkKeyRaw spkSig spkId (paS - 2 * mallocPhysCost 14) (saS - 2 * mallocSlotsCost 14) rb3 hspkSplit (by omega) (by omega) rfl rfl rfl rfl
          (shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub11b4Atom.id lanon_003f00a79e91920624d59726495b7b90_62Atom.id 0x11b4) rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdSS)

set_option maxHeartbeats 400000 in
theorem run_init_0c6c_to_1290_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m) (pan : Bool) (rb0 rb2 : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr : BitVec 64) (lCap bCap rCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry) (rName bundleDir lName idBs regBs input tape : List (BitVec 8)) (rDev : BitVec 8) (ik : IdentityKey) (st : StoresState) (pa2 sa2 physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hr_le : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hr_ne : rPtr ≠ 0#64) (hr_bnd : rPtr.toNat + rCap ≤ 2 ^ 64)
    (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hbv : BundleAllValidRead entries bundleDir) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs) (hidDec : decodeIdentityKey idBs = .ok ik) (hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs)
    (hpa_in : PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 + 3 * mallocPhysCost 14 ≤ pa2) (hsa_in : PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 + 3 * mallocSlotsCost 14 ≤ sa2)
    (hpa_fl : physFloor ≤ pa2 - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 + 3 * mallocPhysCost 14)) (hsa_fl : slotsFloor ≤ sa2 - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 + 3 * mallocSlotsCost 14))
    (hsp : rb2.sp = spF) (hx19 : rb2.x19 = storesPtr) (hx20 : rb2.x20 = sretPtr) (hx21 : rb2.x21 = BitVec.ofNat 64 lCap) (hx22 : rb2.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16)
    (hx23 : rb2.x23 = BitVec.ofNat 64 rCap) (hx25 : rb2.x25 = BitVec.ofNat 64 regBs.length) (hx26 : rb2.x26 = bPtr) (hx28 : rb2.x28 = BitVec.ofNat 64 bundleDir.length) (hsimd : RunSimdSaved rb0 rb2)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (regId : BitVec 32) (sCap : Nat) (sPtr : BitVec 64) (spkFile spkKeyRaw spkSig : List (BitVec 8)) (spkId : BitVec 32) (pa3 sa3 : Nat) (rb3 : MachineRegs),
      readU32LE regBs = some regId → bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile → splitSigned spkFile = some (spkId, spkKeyRaw, spkSig) →
      spkFile.length ≤ sCap → sCap < 2 ^ 63 → sPtr ≠ 0#64 → sPtr.toNat + sCap ≤ 2 ^ 64 →
      pa2 - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 + 3 * mallocPhysCost 14) ≤ pa3 → sa2 - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 + 3 * mallocSlotsCost 14) ≤ sa3 →
      rb3.sp = spF → rb3.x0 = spF + 0x4d0#64 → rb3.x1 = bPtr → rb3.x2 = BitVec.ofNat 64 bundleDir.length → rb3.x3 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id →
      rb3.x4 = 13#64 → rb3.x19 = storesPtr → rb3.x20 = sretPtr → rb3.x21 = BitVec.ofNat 64 lCap → rb3.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 →
      rb3.x23 = 64#64 → rb3.x25 = bPtr → rb3.x27 = BitVec.ofNat 64 spkKeyRaw.length → rb3.x28 = BitVec.ofNat 64 bundleDir.length → RunSimdSaved rb0 rb3 →
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1290#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb3 ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x130#64) 0x28 ∗
          ptsToU64 (spF + 0x158#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗ ptsToUninit (spF + 0x160#64) 4 ∗ ptsToU32 (spF + 0x164#64) .full regId ∗
          ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 0x178#64) .full (sPtr + 4#64) ∗
          ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToU64 (spF + 0x188#64) .full (spkId.zeroExtend 64) ∗
          ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
          CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
          ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa3 sa3 ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0c6c#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb2 ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x130#64) 0x50 ∗
        ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q := by
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  rcases sp_off_props 0x1750 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h1750_nz, h1750_al, h1750_bnd⟩
  have v0c := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub0c6cAtom.id) (startOff := 0x0c6c) hpl.hrm.no_veneers
  have v030 := v0c cliRunSub0c6cAtom.id 0x030; have v048 := v0c cliRunSub0c6cAtom.id 0x048
  have v064 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub11b4Atom.id) (startOff := 0x11b4) hpl.hrm.no_veneers cliRunSub11b4Atom.id 0x064
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hb_len_bnd : bPtr.toNat + bundleDir.length ≤ 2 ^ 64 := by omega
  have hr_ne_neg1 : BitVec.ofNat 64 rCap + 1#64 ≠ 0#64 := by clear * - hr63; bv_omega
  rcases hbv with ⟨_, _, hbv_spk, _, _⟩; have _ := hbv_spk.1; unfold ReachesAt
  have hrb2 : rb2 = { rb2 with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x22 := word64OfBytesLE ik.publicKey.bytes.toList 16, x23 := BitVec.ofNat 64 rCap, x25 := BitVec.ofNat 64 regBs.length, x26 := bPtr, x28 := BitVec.ofNat 64 bundleDir.length } := by
    cases rb2; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx22, hx23, hx25, hx26, hx28]
  rw [hrb2]; refine reaches_enter_cliRunSub cliRunSub0c6cAtom 0x0c6c 0x000 cliRunSub0c6cAtom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x004; sym_branch hcmn2
  · exfalso; exact hr_ne_neg1 (beq_iff_eq.mp hcmn2)
  · sym_steps to 0x00c; sym_branch hlen4
    · have hne4 : regBs.length ≠ 4 := fun h4 => by rw [h4] at hlen4; simp at hlen4
      have hru_none : readU32LE regBs = none := by rcases regBs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp [readU32LE] at hne4 ⊢
      have hpan0 : pan = false := hb_panic (by unfold readBundleData?; rw [hidRead, opt_bind_some, hidDec, except_ok_toOpt, opt_bind_some, hregRead, opt_bind_some, hru_none, opt_bind_none])
      refine reaches_exit_cliRunSub cliRunSub0c6cAtom 0x0c6c 0x184 0x0df0 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbL
      exact Reaches.mono_pre (by sep_cancel)
        (run_init_0df0_reg_len_err_at m pan rb0 rbL spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr lCap bCap rCap qTail dqIn dqFs dqTape entries rName bundleDir lName regBs input tape rDev ik st pa2 sa2 physFloor slotsFloor remCap hpl hctx hrt hm
          hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hr_le hr63 hr_ne hr_bnd (by clear * - hstack; omega) hpan0 (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl hsimd (herr hpan0))
    · have h4_eq : BitVec.ofNat 64 regBs.length = 4#64 := bne_eq_false_iff_eq.mp hlen4
      have hreg4 : regBs.length = 4 := by clear * - hr_le hr63 h4_eq; bv_omega
      rcases regBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try (exfalso; simp at hreg4; done)
      let regId := ofLe32 b0 b1 b2 b3; have hru_ok : readU32LE [b0, b1, b2, b3] = some regId := rfl
      sep_rw [Entails.of_eq (ptsTo_reg4_eq rPtr b0 b1 b2 b3)]
      rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 24) (by decide), ptsToUninit_add (addr := spF + 0x1750#64) (m := 24) (n := 24) (by decide),
          ptsToUninit_add (addr := spF + 0x130#64) (m := 0x34) (n := 0x1c) (by decide), ptsToUninit_add (addr := (spF + 0x130#64) + 0x34#64) (m := 4) (n := 24) (by decide),
          ptsToUninit_add (addr := ((spF + 0x130#64) + 0x34#64) + 4#64) (m := 8) (n := 16) (by decide), ptsToUninit_add (addr := (((spF + 0x130#64) + 0x34#64) + 4#64) + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; have hro61 := extract_ro_pts_bnd (hrm_ro_61 hctx)
      change ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_61Atom.id).toNat + spkFileBytes.length ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_61Atom.id) .discarded spkFileBytes at hro61
      refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro61))) ?_
      sym_open_inv as ⟨hro61_bnd⟩; sym_steps to 0x030
      rw [shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0c6cAtom.id lanon_003f00a79e91920624d59726495b7b90_61Atom.id 0x0c6c]
      sep_rw [Entails.of_eq (ptsTo_reg4_eq rPtr b0 b1 b2 b3).symm]
      refine reaches_vecTail_to_raw m.Block rCap rPtr [b0, b1, b2, b3] hr_le hr_ne hr_bnd (by sep_frame; exact Entails.rfl) ?_
      sym_call (liftRunAtomOk cliRunSub0c6cAtom 0x0c6c (deps.path_ok (spF + 0x4d0#64) bPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_61Atom.id) .full .discarded bundleDir spkFileBytes pa2 sa2))
      have hcsS1 := ‹CalleeSavedPreserved _ _›; sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x4d0#64) .full (pathBytes bundleDir spkFileBytes)]
      sym_open_inv as ⟨spCap, spPtr, _, hsp_le, hsp63, hsp_ne, hsp_bnd2, hsp_len_bnd⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x048
      sym_call (liftRunSymOk cliRunSub0c6cAtom 0x0c6c (read_file_bundle_sym_ok m (spF + 0x1750#64) spPtr dqFs .full entries bundleDir spkFileBytes (pa2 - PATH_PHYS) (sa2 - PATH_SLOTS) hpl.io (hrm_to_io hctx) hm))
      have hcsS2 := ‹CalleeSavedPreserved _ _›; have hsimdS2 := runSimdSaved_step hcsS2 (runSimdSaved_step hcsS1 hsimd)
      refine reaches_vecTail_to_raw m.Block spCap spPtr (pathBytes bundleDir spkFileBytes) hsp_le hsp_ne hsp_bnd2 (by sep_frame; exact Entails.rfl) ?_
      cases hspkRead : bundleReadFileOpt entries bundleDir spkFileBytes with
      | none =>
        have hpan0 : pan = false := hb_panic (by unfold readBundleData?; rw [hidRead, opt_bind_some, hidDec, except_ok_toOpt, opt_bind_some, hregRead, opt_bind_some, hru_ok, opt_bind_some, hspkRead, opt_bind_none])
        dsimp only; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
        refine reaches_exit_cliRunSub cliRunSub0c6cAtom 0x0c6c 0x04c 0x0cb8 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbS
        exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.reduceNeg]; sep_cancel)
          (run_init_0cb8_spk_err_at m pan rb0 rbS spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr spPtr lCap bCap rCap spCap qTail
            dqIn dqFs dqTape entries rName bundleDir lName input tape rDev ik st paS saS physFloor slotsFloor remCap hpl hctx hrt hm
            hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hr63 hsp63 (by clear * - hstack; omega) hpan0
            (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl hsimdS2 (herr hpan0))
      | some spkFile =>
        dsimp only; sym_open_inv as ⟨sCap, sPtr, paS, saS, _, _, hpaS, hsaS, hs_le, hs63, hs_ne, hs_bnd⟩
        have hs_ne_neg1 : BitVec.ofNat 64 sCap + 1#64 ≠ 0#64 := by clear * - hs63; bv_omega
        have hjoin_1230 : ∀ (rbQ : MachineRegs), rbQ.sp = spF → rbQ.x2 = BitVec.ofNat 64 spkFile.length → rbQ.x9 = sPtr → rbQ.x19 = storesPtr → rbQ.x20 = sretPtr →
            rbQ.x21 = BitVec.ofNat 64 lCap → rbQ.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 → rbQ.x23 = BitVec.ofNat 64 sCap →
            rbQ.x26 = bPtr → rbQ.x28 = BitVec.ofNat 64 bundleDir.length → RunSimdSaved rb0 rbQ →
            Reaches onExit (pl.atomAddr cliRunAtom.id + 0x1230#64)
              (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbQ ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x130#64) 0x34 ∗
                ptsToU32 (spF + 0x164#64) .full regId ∗ ptsToUninit (spF + 0x168#64) 8 ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToUninit (spF + 0x178#64) 8 ∗
                ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
                ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
                ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
                CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
                ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
                ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paS saS ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
              (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := fun rbQ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
          run_init_1230_to_1290_at m pan rb0 rbQ spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr lCap bCap rCap sCap qTail
            dqIn dqFs dqTape entries rName bundleDir lName idBs [b0, b1, b2, b3] spkFile input tape rDev ik regId st paS saS physFloor slotsFloor remCap
            hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hr63 hs_le hs63 hs_ne hs_bnd
            hstack hb_panic hidRead hidDec hregRead hru_ok hspkRead (by omega) (by omega) (by omega) (by omega) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 herr
            (fun spkKeyRaw spkSig spkId pa3 sa3 rb3 hss hpa3 hsa3 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 =>
              hok regId sCap sPtr spkFile spkKeyRaw spkSig spkId pa3 sa3 rb3 hru_ok hspkRead hss hs_le hs63 hs_ne hs_bnd (by omega) (by omega) k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15)
        sym_steps to 0x058; sym_branch hcmnS
        · exfalso; exact hs_ne_neg1 (beq_iff_eq.mp hcmnS)
        · sym_steps to 0x06c; sym_step
          refine reaches_exit_cliRunSub cliRunSub0c6cAtom 0x0c6c 0x588 0x11f4 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_enter_cliRunSub cliRunSub11b4Atom 0x11b4 0x040 cliRunSub11b4Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x044
          refine reaches_forget_u64_3 (spF + 0x4d0#64) (BitVec.ofNat 64 spCap) spPtr (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64_3 (spF + 0x1750#64) (BitVec.ofNat 64 sCap) sPtr (BitVec.ofNat 64 spkFile.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          sym_branch hsp_cbz
          · have hsp0 : spCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hsp_cbz
            subst hsp0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]
            refine reaches_exit_cliRunSub cliRunSub11b4Atom 0x11b4 0x07c 0x1230 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbQ
            exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_cancel) (hjoin_1230 rbQ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdS2)
          · have hsp_ne0 : spCap ≠ 0 := fun h0 => by subst h0; simp at hsp_cbz
            refine reaches_raw_ne_zero m.Block spPtr hsp_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
            sym_steps to 0x064; sym_call (liftRunSymOk cliRunSub11b4Atom 0x11b4 (dealloc_no_refund_in_runtime_ctx m spPtr spCap paS saS hpl_d hrt hm))
            have hcsS5 := ‹CalleeSavedPreserved _ _›; sym_steps to 0x07c
            refine reaches_exit_cliRunSub cliRunSub11b4Atom 0x11b4 0x07c 0x1230 (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_forget_ptsTo (spF + 0x188#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_; sym_bind_regs rbQ
            exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_cancel) (hjoin_1230 rbQ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcsS5 hsimdS2))

/-! ## 2. Stages 4 & 5 (`+0x1290..+0x1318`) & Unified `run_init_to_1318_at` -/

set_option maxHeartbeats 400000 in
private theorem run_init_12fc_to_1318_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortEnv Q : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m) (pan : Bool) (rb0 rb4 : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr : BitVec 64)
    (lCap bCap rCap sCap kCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry) (rName bundleDir lName idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig input tape : List (BitVec 8))
    (rDev : BitVec 8) (ik : IdentityKey) (regId spkId kpkId : BitVec 32) (st : StoresState) (pa4s sa4s physFloor slotsFloor remCap : Nat) (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64) (hr63 : rCap < 2 ^ 63) (hs_le : spkFile.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hs_ne : sPtr ≠ 0#64) (hs_bnd : sPtr.toNat + sCap ≤ 2 ^ 64)
    (hk_le : kpkFile.length ≤ kCap) (hk63 : kCap < 2 ^ 63) (hk_ne : kPtr ≠ 0#64) (hk_bnd : kPtr.toNat + kCap ≤ 2 ^ 64) (hstack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hbv_opk : BundleFileValidRead entries bundleDir opkFileBytes) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs) (hidDec : decodeIdentityKey idBs = .ok ik) (hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs) (hru_ok : readU32LE regBs = some regId)
    (hspkRead : bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile) (hspkSplit : splitSigned spkFile = some (spkId, spkKeyRaw, spkSig)) (hkpkRead : bundleReadFileOpt entries bundleDir kpkFileBytes = some kpkFile) (hkpkSplit : splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig))
    (hpa_in : PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ pa4s) (hsa_in : PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ sa4s) (hpa_fl : physFloor ≤ pa4s - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22)) (hsa_fl : slotsFloor ≤ sa4s - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22))
    (hsp : rb4.sp = spF) (hx0 : rb4.x0 = spF + 0x4d0#64) (hx1 : rb4.x1 = bPtr) (hx2 : rb4.x2 = BitVec.ofNat 64 bundleDir.length) (hx3 : rb4.x3 = pl.atomAddr cst16_offa0Atom.id) (hx4 : rb4.x4 = 16#64) (hx19 : rb4.x19 = storesPtr) (hx20 : rb4.x20 = sretPtr)
    (hx21 : rb4.x21 = BitVec.ofNat 64 lCap) (hx22 : rb4.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16) (hx23 : rb4.x23 = kpkId.zeroExtend 64) (hx24 : rb4.x24 = 64#64) (hx26 : rb4.x26 = kPtr) (hx27 : rb4.x27 = BitVec.ofNat 64 spkKeyRaw.length) (hsimd : RunSimdSaved rb0 rb4)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (oCap : Nat) (oPtr : BitVec 64) (opkFile : List (BitVec 8)) (pa5 sa5 : Nat) (rb5 : MachineRegs), bundleReadFileOpt entries bundleDir opkFileBytes = some opkFile → opkFile.length ≤ oCap → oCap < 2 ^ 63 → oPtr ≠ 0#64 → oPtr.toNat + oCap ≤ 2 ^ 64 →
      pa4s - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa5 → sa4s - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa5 →
      rb5.sp = spF → rb5.x1 = BitVec.ofNat 64 oCap → rb5.x14 = oPtr → rb5.x19 = storesPtr → rb5.x20 = sretPtr → rb5.x21 = BitVec.ofNat 64 lCap → rb5.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 → rb5.x23 = kpkId.zeroExtend 64 → rb5.x24 = 64#64 → rb5.x25 = BitVec.ofNat 64 opkFile.length → rb5.x26 = kPtr → rb5.x27 = BitVec.ofNat 64 spkKeyRaw.length → RunSimdSaved rb0 rb5 →
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1318#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb5 ∗ StackBelow spF remCap ∗ ptsToU64 (spF + 0x130#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗ ptsToU64 (spF + 0x138#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗ ptsToU64 (spF + 0x140#64) .full (kPtr + 4#64) ∗ ptsToU64 (spF + 0x148#64) .full 64#64 ∗ ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (spF + 0x158#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗ ptsToUninit (spF + 0x160#64) 4 ∗ ptsToU32 (spF + 0x164#64) .full regId ∗ ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 0x178#64) .full (sPtr + 4#64) ∗
          ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToU64 (spF + 0x188#64) .full (spkId.zeroExtend 64) ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
          ptsTo oPtr .full opkFile ∗ VecU8Tail m.Block oCap oPtr .full opkFile ∗ ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗ ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x12fc#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb4 ∗ StackBelow spF remCap ∗ ptsTo (spF + 0x130#64) .full (leBytes64 (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length)) ∗ ptsToU64 (spF + 0x138#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗ ptsToU64 (spF + 0x140#64) .full (kPtr + 4#64) ∗ ptsToU64 (spF + 0x148#64) .full 64#64 ∗ ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (spF + 0x158#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗ ptsToUninit (spF + 0x160#64) 4 ∗ ptsToU32 (spF + 0x164#64) .full regId ∗ ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 0x178#64) .full (sPtr + 4#64) ∗
        ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToU64 (spF + 0x188#64) .full (spkId.zeroExtend 64) ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗ ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa4s sa4s ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  have v148 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub11b4Atom.id) (startOff := 0x11b4) hpl.hrm.no_veneers cliRunSub11b4Atom.id 0x148
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hb_len_bnd : bPtr.toNat + bundleDir.length ≤ 2 ^ 64 := by omega
  have hroa0_full := extract_ro_pts_bnd (hrm_ro_a0 hctx)
  change ctx ⊢ ⌜(pl.atomAddr cst16_offa0Atom.id).toNat + opkFileBytes.length ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded opkFileBytes at hroa0_full
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hroa0_full))) ?_; sym_open_inv as ⟨hroa0_bnd⟩
  have hrb4 : rb4 = { rb4 with sp := spF, x0 := spF + 0x4d0#64, x1 := bPtr, x2 := BitVec.ofNat 64 bundleDir.length, x3 := pl.atomAddr cst16_offa0Atom.id, x4 := 16#64, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x22 := word64OfBytesLE ik.publicKey.bytes.toList 16, x23 := kpkId.zeroExtend 64, x24 := 64#64, x26 := kPtr, x27 := BitVec.ofNat 64 spkKeyRaw.length } := by
    cases rb4; dsimp only at *; rw [hsp, hx0, hx1, hx2, hx3, hx4, hx19, hx20, hx21, hx22, hx23, hx24, hx26, hx27]
  rw [hrb4]; refine reaches_enter_cliRunSub cliRunSub11b4Atom 0x11b4 0x148 cliRunSub11b4Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftRunAtomOk cliRunSub11b4Atom 0x11b4 (read_bundle_closure_atom_ok m deps (spF + 0x4d0#64) bPtr (pl.atomAddr cst16_offa0Atom.id) .full .discarded dqFs entries bundleDir opkFileBytes pa4s sa4s hpl.io hpl.parse hpl_d (hrm_to_io hctx) (cliAllLoadedCtx_to_parse hctx) hrt hm))
  have hcsO := ‹CalleeSavedPreserved _ _›; have hsimdO := runSimdSaved_step hcsO hsimd; sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩
  refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
  cases hopkRead : bundleReadFileOpt entries bundleDir opkFileBytes with
  | none =>
    have hpan0 : pan = false := hb_panic (by unfold readBundleData?; rw [hidRead, opt_bind_some, hidDec, except_ok_toOpt, opt_bind_some, hregRead, opt_bind_some, hru_ok, opt_bind_some, hspkRead, opt_bind_some, hspkSplit, opt_bind_some]; dsimp only; rw [hkpkRead, opt_bind_some, hkpkSplit, opt_bind_some]; dsimp only; rw [hopkRead, opt_bind_none])
    dsimp only [ResultNeg2AnyErrOwn]; sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d0#64)]
    sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hw0_ne, _⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hw0_add2 : w0 + 2#64 ≠ 0#64 := by dsimp [resultOkNeg2Word] at hw0_ne; clear * - hw0_ne; bv_omega
    sym_steps to 0x160; sym_branch hopk_ok
    · refine reaches_exit_cliRunSub cliRunSub11b4Atom 0x11b4 0x9e4 0x1b98 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_enter_cliRunSub cliRunSub1b60Atom 0x1b60 0x038 cliRunSub1b60Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x078; sym_step
      refine reaches_exit_cliRunSub cliRunSub1b60Atom 0x1b60 0xf7c 0x2adc (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_6 (spF + 0x4d0#64) w0 w1 w2 w3 w4 w5 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_vecTail_to_raw m.Block kCap kPtr kpkFile hk_le hk_ne hk_bnd (by sep_frame; exact Entails.rfl) ?_; refine reaches_vecTail_to_raw m.Block sCap sPtr spkFile hs_le hs_ne hs_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x130#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_u64_2 (spF + 0x138#64) (BitVec.ofNat 64 kpkKeyRaw.length) (kPtr + 4#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_3 (spF + 0x148#64) 64#64 (BitVec.ofNat 64 kCap) (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x164#64) regId (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x160#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x148#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x138#64) 16 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 8 48 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_2 (spF + 0x178#64) (sPtr + 4#64) (word64OfBytesLE ik.publicKey.bytes.toList 0) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      rw [ptsToUninit_add (addr := spF + 0x178#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_u64 (spF + 0x190#64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x1a8#64) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbE
      exact finish_mono (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_cancel) (herr hpan0)
        (reaches_finish_2adc (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr kPtr sPtr rPtr lPtr bPtr kCap sCap rCap lCap bCap qTail
          w3 w0 w1 w2 w3 w4 w5 dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor pa5 sa5 remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free
          hk63 hs63 hr63 hl_le hl63 hl_ne hl_bnd hb63 hpan0 (by omega) (by omega) rfl rfl rfl rfl rfl rfl
          ⟨rfl, mov_w_zext_tr32 w1, rfl, rfl, mov_lsr56_tr8 w2, rfl, mov_lsr_w8_tr24 w3, mov_lsr32_w_tr24 w3, rfl, rfl, rfl⟩ hsimdO)
    · exfalso; exact hw0_add2 (bne_eq_false_iff_eq.mp hopk_ok)
  | some opkFile =>
    dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨padO16, _, _, hpadO16⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x4d8#64) .full opkFile]
    sym_open_inv as ⟨oCap, oPtr, _, ho_le, ho63, ho_ne, ho_bnd, _⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x160; sym_branch _hopk_err
    refine reaches_exit_cliRunSub cliRunSub11b4Atom 0x11b4 0x164 0x1318 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_3 (spF + 0x4d0#64) resultOkNeg2Word (BitVec.ofNat 64 oCap) oPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x4e8#64) (BitVec.ofNat 64 opkFile.length) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (spF + 0x4f0#64) 16 (by sep_frame; exact Entails.rfl) hpadO16 ?_
    refine reaches_merge_uninit (spF + 0x4e8#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb5
    exact Reaches.mono_pre (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc]; sep_cancel)
      (hok oCap oPtr opkFile pa5 sa5 rb5 hopkRead ho_le ho63 ho_ne ho_bnd (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdO)

set_option maxHeartbeats 400000 in
private theorem run_init_1290_to_1318_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortEnv Q : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m) (pan : Bool) (rb0 rb3 : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr : BitVec 64)
    (lCap bCap rCap sCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry) (rName bundleDir lName idBs regBs spkFile spkKeyRaw spkSig input tape : List (BitVec 8))
    (rDev : BitVec 8) (ik : IdentityKey) (regId spkId : BitVec 32) (st : StoresState) (pa3 sa3 physFloor slotsFloor remCap : Nat) (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64) (hr63 : rCap < 2 ^ 63) (hs_le : spkFile.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hs_ne : sPtr ≠ 0#64) (hs_bnd : sPtr.toNat + sCap ≤ 2 ^ 64)
    (hstack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap) (hbv : BundleAllValidRead entries bundleDir) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs) (hidDec : decodeIdentityKey idBs = .ok ik) (hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs) (hru_ok : readU32LE regBs = some regId)
    (hspkRead : bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile) (hspkSplit : splitSigned spkFile = some (spkId, spkKeyRaw, spkSig))
    (hpa_in : 2 * (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) + 2 * mallocPhysCost 14 ≤ pa3) (hsa_in : 2 * (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) + 2 * mallocSlotsCost 14 ≤ sa3)
    (hpa_fl : physFloor ≤ pa3 - (2 * (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) + 2 * mallocPhysCost 14)) (hsa_fl : slotsFloor ≤ sa3 - (2 * (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) + 2 * mallocSlotsCost 14))
    (hsp3 : rb3.sp = spF) (hx0_3 : rb3.x0 = spF + 0x4d0#64) (hx1_3 : rb3.x1 = bPtr) (hx2_3 : rb3.x2 = BitVec.ofNat 64 bundleDir.length) (hx3_3 : rb3.x3 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id) (hx4_3 : rb3.x4 = 13#64) (hx19_3 : rb3.x19 = storesPtr) (hx20_3 : rb3.x20 = sretPtr)
    (hx21_3 : rb3.x21 = BitVec.ofNat 64 lCap) (hx22_3 : rb3.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16) (hx23_3 : rb3.x23 = 64#64) (hx25_3 : rb3.x25 = bPtr) (hx27_3 : rb3.x27 = BitVec.ofNat 64 spkKeyRaw.length) (hx28_3 : rb3.x28 = BitVec.ofNat 64 bundleDir.length) (hsimd3 : RunSimdSaved rb0 rb3)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (kCap oCap : Nat) (kPtr oPtr : BitVec 64) (kpkFile kpkKeyRaw kpkSig opkFile : List (BitVec 8)) (kpkId : BitVec 32) (pa5 sa5 : Nat) (rb5 : MachineRegs),
      bundleReadFileOpt entries bundleDir kpkFileBytes = some kpkFile → splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig) → bundleReadFileOpt entries bundleDir opkFileBytes = some opkFile → kpkFile.length ≤ kCap → kCap < 2 ^ 63 → kPtr ≠ 0#64 → kPtr.toNat + kCap ≤ 2 ^ 64 → opkFile.length ≤ oCap → oCap < 2 ^ 63 → oPtr ≠ 0#64 → oPtr.toNat + oCap ≤ 2 ^ 64 →
      pa3 - (2 * (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) + 2 * mallocPhysCost 14) ≤ pa5 → sa3 - (2 * (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) + 2 * mallocSlotsCost 14) ≤ sa5 →
      rb5.sp = spF → rb5.x1 = BitVec.ofNat 64 oCap → rb5.x14 = oPtr → rb5.x19 = storesPtr → rb5.x20 = sretPtr → rb5.x21 = BitVec.ofNat 64 lCap → rb5.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 → rb5.x23 = kpkId.zeroExtend 64 → rb5.x24 = 64#64 → rb5.x25 = BitVec.ofNat 64 opkFile.length → rb5.x26 = kPtr → rb5.x27 = BitVec.ofNat 64 spkKeyRaw.length → RunSimdSaved rb0 rb5 →
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1318#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb5 ∗ StackBelow spF remCap ∗ ptsToU64 (spF + 0x130#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗ ptsToU64 (spF + 0x138#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗ ptsToU64 (spF + 0x140#64) .full (kPtr + 4#64) ∗ ptsToU64 (spF + 0x148#64) .full 64#64 ∗ ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (spF + 0x158#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗ ptsToUninit (spF + 0x160#64) 4 ∗ ptsToU32 (spF + 0x164#64) .full regId ∗ ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 0x178#64) .full (sPtr + 4#64) ∗
          ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToU64 (spF + 0x188#64) .full (spkId.zeroExtend 64) ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
          ptsTo oPtr .full opkFile ∗ VecU8Tail m.Block oCap oPtr .full opkFile ∗ ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗ ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1290#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb3 ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x130#64) 0x28 ∗ ptsToU64 (spF + 0x158#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗ ptsToUninit (spF + 0x160#64) 4 ∗ ptsToU32 (spF + 0x164#64) .full regId ∗ ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 0x178#64) .full (sPtr + 4#64) ∗
        ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToU64 (spF + 0x188#64) .full (spkId.zeroExtend 64) ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa3 sa3 ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q := by
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  have vSub := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub11b4Atom.id) (startOff := 0x11b4) hpl.hrm.no_veneers
  have v0dc := vSub cliRunSub11b4Atom.id 0x0dc; have v104 := vSub cliRunSub11b4Atom.id 0x104
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hb_len_bnd : bPtr.toNat + bundleDir.length ≤ 2 ^ 64 := by omega
  rcases hbv with ⟨_, _, _, hbv_kpk, hbv_opk⟩; unfold ReachesAt
  have hrb3 : rb3 = { rb3 with sp := spF, x0 := spF + 0x4d0#64, x1 := bPtr, x2 := BitVec.ofNat 64 bundleDir.length, x3 := pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id, x4 := 13#64, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x22 := word64OfBytesLE ik.publicKey.bytes.toList 16, x23 := 64#64, x25 := bPtr, x27 := BitVec.ofNat 64 spkKeyRaw.length, x28 := BitVec.ofNat 64 bundleDir.length } := by
    cases rb3; dsimp only at *; rw [hsp3, hx0_3, hx1_3, hx2_3, hx3_3, hx4_3, hx19_3, hx20_3, hx21_3, hx22_3, hx23_3, hx25_3, hx27_3, hx28_3]
  rw [hrb3]; have hro62 := extract_ro_pts_bnd (hrm_ro_62 hctx)
  change ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id).toNat + kpkFileBytes.length ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id) .discarded kpkFileBytes at hro62
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro62))) ?_; sym_open_inv as ⟨hro62_bnd⟩
  refine reaches_enter_cliRunSub cliRunSub11b4Atom 0x11b4 0x0dc cliRunSub11b4Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftRunAtomOk cliRunSub11b4Atom 0x11b4 (read_bundle_closure_atom_ok m deps (spF + 0x4d0#64) bPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id) .full .discarded dqFs entries bundleDir kpkFileBytes pa3 sa3 hpl.io hpl.parse hpl_d (hrm_to_io hctx) (cliAllLoadedCtx_to_parse hctx) hrt hm))
  have hcsK1 := ‹CalleeSavedPreserved _ _›; have hsimdK1 := runSimdSaved_step hcsK1 hsimd3; sym_open_inv as ⟨pa4, sa4, hpa4, hsa4⟩
  cases hkpkRead : bundleReadFileOpt entries bundleDir kpkFileBytes with
  | none =>
    have hpan0 : pan = false := hb_panic (by unfold readBundleData?; rw [hidRead, opt_bind_some, hidDec, except_ok_toOpt, opt_bind_some, hregRead, opt_bind_some, hru_ok, opt_bind_some, hspkRead, opt_bind_some, hspkSplit, opt_bind_some]; dsimp only; rw [hkpkRead, opt_bind_none])
    dsimp only [ResultNeg2AnyErrOwn]; sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d0#64)]
    sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hw0_ne, _⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hw0_add2 : w0 + 2#64 ≠ 0#64 := by dsimp [resultOkNeg2Word] at hw0_ne; clear * - hw0_ne; bv_omega
    sym_steps to 0x0f4; sym_branch hkpk_ok
    · refine reaches_exit_cliRunSub cliRunSub11b4Atom 0x11b4 0x8f4 0x1aa8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_enter_cliRunSub cliRunSub1aa8Atom 0x1aa8 0x000 cliRunSub1aa8Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x034; sym_step
      refine reaches_exit_cliRunSub cliRunSub1aa8Atom 0x1aa8 0x1080 0x2b28 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_6 (spF + 0x4d0#64) w0 w1 w2 w3 w4 w5 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_vecTail_to_raw m.Block sCap sPtr spkFile hs_le hs_ne hs_bnd (by sep_frame; exact Entails.rfl) ?_; refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x158#64) (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x164#64) regId (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x160#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x158#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 0x28 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_3 (spF + 0x178#64) (sPtr + 4#64) (word64OfBytesLE ik.publicKey.bytes.toList 0) (spkId.zeroExtend 64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x190#64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by sep_frame; exact Entails.rfl) ?_
      rw [ptsToUninit_add (addr := spF + 0x178#64) (m := 8) (n := 16) (by decide), ptsToUninit_add (addr := (spF + 0x178#64) + 8#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_merge_uninit (spF + 0x188#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x1a8#64) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbE
      exact finish_mono (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_cancel) (herr hpan0)
        (reaches_finish_2b28 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr sPtr rPtr lPtr bPtr sCap rCap lCap bCap qTail
          w0 w1 w2 w3 w4 w5 dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor pa4 sa4 remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free
          hs63 hr63 hl_le hl63 hl_ne hl_bnd hb63 hpan0 (by omega) (by omega) rfl rfl rfl rfl
          ⟨rfl, mov_w_zext_tr32 w1, rfl, rfl, mov_lsr56_tr8 w2, rfl, mov_lsr_w8_tr24 w3, mov_lsr32_w_tr24 w3, rfl, rfl, rfl⟩ hsimdK1)
    · exfalso; exact hw0_add2 (bne_eq_false_iff_eq.mp hkpk_ok)
  | some kpkFile =>
    dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨padK16, _, _, hpadK16⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x4d8#64) .full kpkFile]
    sym_open_inv as ⟨kCap, kPtr, _, hk_le, hk63, hk_ne, hk_bnd, _⟩
    rw [ptsToUninit_add (addr := spF + 0x130#64) (m := 0x18) (n := 16) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x0f4; sym_branch _hkpk_err; sym_steps to 0x104
    have hp148 := (ptsToU64_pair_eq (spF + 0x148#64) 64#64 (BitVec.ofNat 64 kCap)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp148; sep_rw [Entails.of_eq hp148]
    refine reaches_forget_u64_3 (spF + 0x4d0#64) resultOkNeg2Word (BitVec.ofNat 64 kCap) kPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x4e8#64) (BitVec.ofNat 64 kpkFile.length) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (spF + 0x4f0#64) 16 (by sep_frame; exact Entails.rfl) hpadK16 ?_
    refine reaches_merge_uninit (spF + 0x4e8#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_call (liftRunAtomOk cliRunSub11b4Atom 0x11b4 (split_signed_atom_ok m (spF + 0x4d0#64) kPtr .full kpkFile pa4 sa4 hpl.parse hpl_d (cliAllLoadedCtx_to_parse hctx) hctx_d hrt hm))
    have hcsKS := ‹CalleeSavedPreserved _ _›; have hsimdKS := runSimdSaved_step hcsKS hsimdK1
    cases hkpkSplit : splitSigned kpkFile with
    | none =>
      have hpan0 : pan = false := hb_panic (by unfold readBundleData?; rw [hidRead, opt_bind_some, hidDec, except_ok_toOpt, opt_bind_some, hregRead, opt_bind_some, hru_ok, opt_bind_some, hspkRead, opt_bind_some, hspkSplit, opt_bind_some]; dsimp only; rw [hkpkRead, opt_bind_some, hkpkSplit, opt_bind_none])
      dsimp only [SplitSignedResultOwn]; rw [hkpkSplit]; dsimp only; sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d0#64)]
      sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hw0_ne, _⟩; sep_rw [Entails.of_eq (ptsToU64_eq_u32_pair (spF + 0x4e8#64) .full w3)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hw0_add2 : w0 + 2#64 ≠ 0#64 := by dsimp [resultOkNeg2Word] at hw0_ne; clear * - hw0_ne; bv_omega
      sym_steps to 0x11c; sym_branch hkss_ok
      · refine reaches_exit_cliRunSub cliRunSub11b4Atom 0x11b4 0x9ac 0x1b60 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_enter_cliRunSub cliRunSub1b60Atom 0x1b60 0x000 cliRunSub1b60Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x034; sym_step
        refine reaches_exit_cliRunSub cliRunSub1b60Atom 0x1b60 0xf7c 0x2adc (by decide) (by sep_frame; exact Entails.rfl) ?_; sep_rw [Entails.of_eq (ptsToU64_eq_u32_pair (spF + 0x4e8#64) .full w3).symm]
        refine reaches_forget_u64_6 (spF + 0x4d0#64) w0 w1 w2 w3 w4 w5 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_vecTail_to_raw m.Block kCap kPtr kpkFile hk_le hk_ne hk_bnd (by sep_frame; exact Entails.rfl) ?_; refine reaches_vecTail_to_raw m.Block sCap sPtr spkFile hs_le hs_ne hs_bnd (by sep_frame; exact Entails.rfl) ?_; refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64_3 (spF + 0x148#64) 64#64 (BitVec.ofNat 64 kCap) (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u32 (spF + 0x164#64) regId (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x160#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x148#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 0x18 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64_2 (spF + 0x178#64) (sPtr + 4#64) (word64OfBytesLE ik.publicKey.bytes.toList 0) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        rw [ptsToUninit_add (addr := spF + 0x178#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine reaches_forget_u64 (spF + 0x190#64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0x1a8#64) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rbE
        exact finish_mono (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_cancel) (herr hpan0)
          (reaches_finish_2adc (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr kPtr sPtr rPtr lPtr bPtr kCap sCap rCap lCap bCap qTail
            rbE.x9 w0 w1 w2 w3 w4 w5 dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor (pa4 - 2 * mallocPhysCost 14) (sa4 - 2 * mallocSlotsCost 14) remCap
            hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hk63 hs63 hr63 hl_le hl63 hl_ne hl_bnd hb63 hpan0 (by omega) (by omega) rfl rfl rfl rfl rfl rfl
            ⟨rfl, rfl, mov_lsr32_tr32 w1, rfl, mov_lsr56_tr8 w2, by dsimp only [rbE]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega],
             by dsimp only [rbE]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega, show 8 + i < 32 by omega, show 8 + i < 64 by omega],
             zext_hi32_tr24 w3, by dsimp only [rbE]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega, show 24 + i < 32 by omega, show 24 + i < 64 by omega, Nat.add_left_comm, ← Nat.add_assoc], rfl, rfl⟩ hsimdKS)
      · exfalso; exact hw0_add2 (bne_eq_false_iff_eq.mp hkss_ok)
    | some ktriple =>
      rcases ktriple with ⟨kpkId, kpkKeyRaw, kpkSig⟩
      dsimp only [SplitSignedResultOwn]; rw [hkpkSplit]; dsimp only; sym_open_inv as ⟨padKpk4, _, hpadKpk4⟩
      rw [ptsToUninit_add (addr := spF + 0x130#64) (m := 8) (n := 16) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x11c; sym_branch _hkss_err; sym_steps to 0x148
      refine reaches_exit_cliRunSub cliRunSub11b4Atom 0x11b4 0x148 0x12fc (by decide) (by sep_frame; exact Entails.rfl) ?_
      have hp138 := (ptsToU64_pair_eq (spF + 0x138#64) (BitVec.ofNat 64 kpkKeyRaw.length) (kPtr + 4#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp138; sep_rw [Entails.of_eq hp138]
      refine reaches_forget_u64_3 (spF + 0x4d0#64) resultOkNeg2Word (kPtr + 4#64) (BitVec.ofNat 64 kpkKeyRaw.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x4e8#64) kpkId (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (spF + 0x4ec#64) 4 (by sep_frame; exact Entails.rfl) hpadKpk4 ?_
      refine reaches_forget_u64_2 (spF + 0x4f0#64) (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) 64#64 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x4e8#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x4e8#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb4
      exact Reaches.mono_pre (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc]; sep_cancel)
        (run_init_12fc_to_1318_at m deps pan rb0 rb4 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr
          lCap bCap rCap sCap kCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig input tape
          rDev ik regId spkId kpkId st (pa4 - 2 * mallocPhysCost 14) (sa4 - 2 * mallocSlotsCost 14) physFloor slotsFloor remCap
          hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hr63 hs_le hs63 hs_ne hs_bnd hk_le hk63 hk_ne hk_bnd
          hstack hbv_opk hb_panic hidRead hidDec hregRead hru_ok hspkRead hspkSplit hkpkRead hkpkSplit (by omega) (by omega) (by omega) (by omega)
          rfl rfl rfl rfl (shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub11b4Atom.id cst16_offa0Atom.id 0x11b4) rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdKS herr
          (fun oCap oPtr opkFile pa5 sa5 rb5 hopkRead ho_le ho63 ho_ne ho_bnd hpa5 hsa5 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
            hok kCap oCap kPtr oPtr kpkFile kpkKeyRaw kpkSig opkFile kpkId pa5 sa5 rb5
              hkpkRead hkpkSplit hopkRead hk_le hk63 hk_ne hk_bnd ho_le ho63 ho_ne ho_bnd (by omega) (by omega) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13))

set_option maxHeartbeats 400000 in
theorem run_init_to_1318_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (ops : CliProtocolModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m) (pan : Bool) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64) (lCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry) (rName bundleDir lName input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (paCur saCur physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hstack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hbv : BundleAllValidRead entries bundleDir) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hpa_in : INIT_READ5_PHYS ≤ paCur) (hsa_in : INIT_READ5_SLOTS ≤ saCur) (hpa_fl : physFloor ≤ paCur - INIT_READ5_PHYS) (hsa_fl : slotsFloor ≤ saCur - INIT_READ5_SLOTS)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx25 : rb.x25 = callPtr) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (bCap rCap sCap kCap oCap : Nat) (bPtr rPtr sPtr kPtr oPtr : BitVec 64)
      (idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile : List (BitVec 8)) (ik : IdentityKey) (regId spkId kpkId : BitVec 32) (pa5 sa5 : Nat) (rb5 : MachineRegs),
      bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs → decodeIdentityKey idBs = .ok ik →
      bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs → readU32LE regBs = some regId →
      bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile → splitSigned spkFile = some (spkId, spkKeyRaw, spkSig) →
      bundleReadFileOpt entries bundleDir kpkFileBytes = some kpkFile → splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig) →
      bundleReadFileOpt entries bundleDir opkFileBytes = some opkFile → bCap < 2 ^ 63 → rCap < 2 ^ 63 →
      spkFile.length ≤ sCap → sCap < 2 ^ 63 → sPtr ≠ 0#64 → sPtr.toNat + sCap ≤ 2 ^ 64 →
      kpkFile.length ≤ kCap → kCap < 2 ^ 63 → kPtr ≠ 0#64 → kPtr.toNat + kCap ≤ 2 ^ 64 →
      opkFile.length ≤ oCap → oCap < 2 ^ 63 → oPtr ≠ 0#64 → oPtr.toNat + oCap ≤ 2 ^ 64 →
      paCur - INIT_READ5_PHYS ≤ pa5 → saCur - INIT_READ5_SLOTS ≤ sa5 →
      rb5.sp = spF → rb5.x1 = BitVec.ofNat 64 oCap → rb5.x14 = oPtr → rb5.x19 = storesPtr → rb5.x20 = sretPtr →
      rb5.x21 = BitVec.ofNat 64 lCap → rb5.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 → rb5.x23 = kpkId.zeroExtend 64 →
      rb5.x24 = 64#64 → rb5.x25 = BitVec.ofNat 64 opkFile.length → rb5.x26 = kPtr → rb5.x27 = BitVec.ofNat 64 spkKeyRaw.length → RunSimdSaved rb0 rb5 →
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1318#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb5 ∗ StackBelow spF remCap ∗
          ptsToU64 (spF + 0x130#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗ ptsToU64 (spF + 0x138#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (spF + 0x140#64) .full (kPtr + 4#64) ∗ ptsToU64 (spF + 0x148#64) .full 64#64 ∗ ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (spF + 0x158#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗ ptsToUninit (spF + 0x160#64) 4 ∗ ptsToU32 (spF + 0x164#64) .full regId ∗
          ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 0x178#64) .full (sPtr + 4#64) ∗
          ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToU64 (spF + 0x188#64) .full (spkId.zeroExtend 64) ∗
          ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
          CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
          ptsTo oPtr .full opkFile ∗ VecU8Tail m.Block oCap oPtr .full opkFile ∗ ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
          ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0654#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗ ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗ StoresOwn pl m.Block storesPtr .full st ∗
        ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur ∗ (if pan then abortEnv else emp)) Q := by
  dsimp only [INIT_READ5_PHYS, INIT_READ5_SLOTS] at hpa_in hsa_in hpa_fl hsa_fl
  refine run_init_to_074c_at m F K ops ext deps pan rb0 rb spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap qTail dqIn dqFs dqTape entries rName bundleDir lName input tape rDev st paCur saCur physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd (by omega) hbv hb_panic (by omega) (by omega) (by omega) (by omega) hsp hx19 hx20 hx21 hx25 hx28 hsimd herr ?_
  intro bCap bPtr idBs ik pa1 sa1 rb1 hidRead hidDec hb_le hb63 hb_ne hb_bnd hpa1 hsa1 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx28_1 hsimd1
  refine run_init_074c_to_0c6c_at m deps pan rb0 rb1 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr lCap bCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs input tape rDev ik st pa1 sa1 physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd (by omega) hbv hb_panic hidRead hidDec (by omega) (by omega) (by omega) (by omega) hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx28_1 hsimd1 herr ?_
  intro rCap rPtr regBs pa2 sa2 rb2 hregRead hr_le hr63 hr_ne hr_bnd hpa2 hsa2 hsp2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx25_2 hx26_2 hx28_2 hsimd2
  refine run_init_0c6c_to_1290_at m deps pan rb0 rb2 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr lCap bCap rCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs regBs input tape rDev ik st pa2 sa2 physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hr_le hr63 hr_ne hr_bnd (by omega) hbv hb_panic hidRead hidDec hregRead (by omega) (by omega) (by omega) (by omega) hsp2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx25_2 hx26_2 hx28_2 hsimd2 herr ?_
  intro regId sCap sPtr spkFile spkKeyRaw spkSig spkId pa3 sa3 rb3 hru_ok hspkRead hspkSplit hs_le hs63 hs_ne hs_bnd hpa3 hsa3 hsp3 hx0_3 hx1_3 hx2_3 hx3_3 hx4_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx25_3 hx27_3 hx28_3 hsimd3
  exact run_init_1290_to_1318_at m deps pan rb0 rb3 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr lCap bCap rCap sCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs regBs spkFile spkKeyRaw spkSig input tape rDev ik regId spkId st pa3 sa3 physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hr63 hs_le hs63 hs_ne hs_bnd hstack hbv hb_panic hidRead hidDec hregRead hru_ok hspkRead hspkSplit (by omega) (by omega) (by omega) (by omega) hsp3 hx0_3 hx1_3 hx2_3 hx3_3 hx4_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx25_3 hx27_3 hx28_3 hsimd3 herr
    (fun kCap oCap kPtr oPtr kpkFile kpkKeyRaw kpkSig opkFile kpkId pa5 sa5 rb5 hkpkRead hkpkSplit hopkRead hk_le hk63 hk_ne hk_bnd ho_le ho63 ho_ne ho_bnd hpa5 hsa5 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      hok bCap rCap sCap kCap oCap bPtr rPtr sPtr kPtr oPtr idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile ik regId spkId kpkId pa5 sa5 rb5
        hidRead hidDec hregRead hru_ok hspkRead hspkSplit hkpkRead hkpkSplit hopkRead hb63 hr63 hs_le hs63 hs_ne hs_bnd hk_le hk63 hk_ne hk_bnd ho_le ho63 ho_ne ho_bnd
        (by dsimp only [INIT_READ5_PHYS]; omega) (by dsimp only [INIT_READ5_SLOTS]; omega) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)

end LibsignalBinary.Proofs.Cli.MainRunInit4

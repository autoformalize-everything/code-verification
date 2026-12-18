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
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit4 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves

/-!
# `libsignal_cli::run` `Call::Init` Sub-Atoms, Helpers, & Stage A (`+0x1318..+0x24ec`, `Cli.MainRunInit5`)

Sub-atom windows (`0x1318`, `0x23f4`, `0x2740`), SROA packers, `0x2aa8` error finisher, scratch stack
carve, and `one-time-pre-key` Stage A (`run_init_1318_to_24ec_at`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit5

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent CalleeSavedPreserved Dfrac AbiCallOk Entails Reaches ReachesAt MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero fdCredit fsEntries sepExists_intro emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey IdentityKey ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word speTagBaseWord isSpeCopyTag PublicKeyAt)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeInitiateSym)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn StoresState StoresOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (publicKeyDeserializeSym CurvePubKeyResultOwn decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_storesDrop CliHrmModelOps handshakeInitiateSpec_frameX16 handshakeInitiateSpec_frameX30 cliRunAtom)
open LibsignalBinary.Proofs.Cli.ParseDefs (ofLe32 readU32LE splitId splitSigned kemPublicKeyDecode SplitIdResultOwn)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cliTryAllocateInFreshSpec_frameX16 cliTryAllocateInFreshSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresDefs (regIdFileBytes)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (cliDropGlueSpeAtom CliStoresDropPlacement CliStoresDropLoadedCtx freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers)
open LibsignalBinary.Proofs.Cli.MainRunDefs (idKeyFileBytes spkFileBytes kpkFileBytes opkFileBytes bundleReadFileOpt readBundleData? kemPublicKeyDeserializeSpec_frameX16 kemPublicKeyDeserializeSpec_frameX30 VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached6 speAnyOwn_detach6)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (reaches_open_cliAddr_raw)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (splitIdAtom reaches_drop_ro ptsToU64_pair_eq readSlice_leBytes64_pair splitIdSpec_frameX16 splitIdSpec_frameX30 split_id_atom_ok)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero reaches_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (sp_off_props SroaSpe2adc SroaSpe2aa8 reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 pack_spe_copy_detached6 liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsToU64_eq_u32_pair ptsTo_reg4_eq splitSigned_eq le128_w128_le128 InitFrame2Gap InitBundlePass InitErrPost reaches_forget_u64_6 reaches_finish_err_post run_init_err_2aa8_at)
open LibsignalBinary.Proofs.Cli.MainRunInit3 (w64_pair_0 w64_pair_8)
open LibsignalBinary.Proofs.Cli.MainRunInit4 (opt_bind_some opt_bind_none except_ok_toOpt)
open LibsignalBinary.Generated.Cli (rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom)
attribute [local irreducible] CliHwStorageInv

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 splitIdSpec_frameX16 splitIdSpec_frameX30 publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30 cliTryAllocateInFreshSpec_frameX16 cliTryAllocateInFreshSpec_frameX30 kemPublicKeyDeserializeSpec_frameX16 kemPublicKeyDeserializeSpec_frameX30 handshakeInitiateSpec_frameX16 handshakeInitiateSpec_frameX30 dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30 readSlice_leBytes64_pair le128_w128_le128 w64_pair_0 w64_pair_8

abbrev cliTryAllocAtom := rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom
abbrev kemPubDeserAtom := rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom
@[expose] def INIT_TAIL_PHYS (hops : CliHrmModelOps) : Nat := mallocPhysCost 14 + 2 * mallocPhysCost 64 + mallocPhysCost 1568 + hops.initPhys
@[expose] def INIT_TAIL_SLOTS (hops : CliHrmModelOps) : Nat := mallocSlotsCost 14 + 2 * mallocSlotsCost 64 + mallocSlotsCost 1568 + hops.initSlots

/-! ## 1. Sub-Atom Windows (`0x1318`, `0x23f4`, `0x2740`), SROA Packers, & `0x2aa8` Finisher -/

private def cliRunSub1318Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1318 }, align := 4, bytes := [
    0xfc#8, 0x03#8, 0x18#8, 0xaa#8, 0xf8#8, 0x03#8, 0x0e#8, 0x91#8, 0xee#8, 0x6b#8, 0x12#8, 0xa9#8, 0x99#8, 0x86#8, 0x00#8, 0xb4#8, 0xe1#8, 0x8b#8, 0x00#8, 0xf9#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x0e#8, 0xaa#8, 0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x6b#8, 0x42#8, 0xf9#8, 0xe9#8, 0xdb#8, 0x44#8, 0xb9#8, 0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0xe9#8, 0x1f#8, 0x01#8, 0xb9#8, 0xa1#8, 0x86#8, 0x00#8, 0x54#8,
    0xe0#8, 0x73#8, 0x42#8, 0xf9#8, 0xe1#8, 0x77#8, 0x42#8, 0xf9#8, 0xe8#8, 0x43#8, 0x13#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x53#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x41#8, 0x89#8, 0x00#8, 0x54#8, 0xe8#8, 0x63#8, 0x53#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xac#8, 0x99#8, 0x00#8, 0x54#8, 0x48#8, 0xb7#8, 0x00#8, 0x35#8, 0xe9#8, 0x0f#8, 0x41#8, 0xb2#8, 0xc2#8, 0x05#8, 0x00#8, 0x14#8],
  relocs := [{ offset := 0x020, kind := .call26, target := .atom splitIdAtom.id 0, addend := 0 }, { offset := 0x044, kind := .call26, target := .sym publicKeyDeserializeSym false, addend := 0 }] }
set_option maxRecDepth 100000 in
private theorem cliRunSub1318Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1318Atom 0x1318 = true := by decide

@[expose] def cliRunSub23f4Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x23f4 }, align := 4, bytes := [
    0x3a#8, 0x00#8, 0x00#8, 0x14#8, 0xe0#8, 0xd7#8, 0xc5#8, 0x3d#8, 0xe1#8, 0xdb#8, 0xc5#8, 0x3d#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe2#8, 0xdf#8, 0xc5#8, 0x3d#8, 0xe0#8, 0x37#8, 0x81#8, 0x3d#8, 0xe1#8, 0x3b#8, 0x81#8, 0x3d#8, 0xe2#8, 0x3f#8, 0x81#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf6#8, 0x2b#8, 0x40#8, 0xf9#8, 0x3f#8, 0x02#8, 0x00#8, 0x14#8, 0xe8#8, 0xaf#8, 0x00#8, 0xf9#8, 0xe8#8, 0x73#8, 0x42#8, 0xf9#8, 0xf9#8, 0x77#8, 0x42#8, 0xf9#8, 0xe9#8, 0xdf#8, 0x44#8, 0xb9#8, 0xf6#8, 0x7b#8, 0x42#8, 0xf9#8, 0xfb#8, 0x03#8, 0x08#8, 0xaa#8, 0x18#8, 0xfd#8, 0x78#8, 0xd3#8,
    0x28#8, 0xff#8, 0x60#8, 0xd3#8, 0xe9#8, 0xdb#8, 0x00#8, 0xf9#8, 0xe9#8, 0x7f#8, 0x42#8, 0xf9#8, 0x37#8, 0x7f#8, 0x08#8, 0x53#8, 0x3c#8, 0xff#8, 0x78#8, 0xd3#8, 0xf9#8, 0xe3#8, 0x18#8, 0xa9#8, 0xe9#8, 0xd7#8, 0x00#8, 0xf9#8, 0xf8#8, 0x03#8, 0x08#8, 0x2a#8, 0x93#8, 0x01#8, 0x00#8, 0x14#8, 0xe0#8, 0xd7#8, 0xc5#8, 0x3d#8, 0xe1#8, 0xdb#8, 0xc5#8, 0x3d#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe2#8, 0xdf#8, 0xc5#8, 0x3d#8, 0xe0#8, 0x37#8, 0x81#8, 0x3d#8, 0xe1#8, 0x3b#8, 0x81#8, 0x3d#8, 0xe2#8, 0x3f#8, 0x81#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf9#8, 0x57#8, 0x5a#8, 0xa9#8,
    0xf6#8, 0x2b#8, 0x40#8, 0xf9#8, 0xf4#8, 0x17#8, 0x40#8, 0xf9#8, 0x22#8, 0x02#8, 0x00#8, 0x14#8, 0xea#8, 0x43#8, 0x13#8, 0x91#8, 0xe9#8, 0xd7#8, 0x44#8, 0xb9#8, 0xeb#8, 0x63#8, 0x53#8, 0x39#8, 0x48#8, 0x11#8, 0x40#8, 0xb8#8, 0x4a#8, 0xa1#8, 0x40#8, 0xb8#8, 0xe1#8, 0x8b#8, 0x40#8, 0xf9#8, 0xe8#8, 0xbb#8, 0x03#8, 0xb9#8, 0xe8#8, 0xbf#8, 0x49#8, 0x79#8, 0xea#8, 0xdb#8, 0x03#8, 0xb9#8, 0xea#8, 0x73#8, 0x42#8, 0xf9#8, 0x09#8, 0xb3#8, 0x03#8, 0xb8#8, 0xe9#8, 0x77#8, 0x42#8, 0xf9#8, 0xea#8, 0x77#8, 0x00#8, 0xf9#8, 0xea#8, 0x67#8, 0x53#8, 0x39#8, 0xe8#8, 0xbb#8, 0x07#8, 0x79#8,
    0xe8#8, 0xc3#8, 0x53#8, 0x39#8, 0xea#8, 0x2f#8, 0x1c#8, 0x29#8, 0xe9#8, 0x13#8, 0x01#8, 0xf9#8, 0xe8#8, 0xa3#8, 0x08#8, 0x39#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x93#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xbf#8, 0x40#8, 0xf9#8, 0xe8#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x53#8, 0x39#8, 0xe8#8, 0x00#8, 0x00#8, 0x36#8, 0xe8#8, 0x63#8, 0x53#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x4c#8, 0x09#8, 0x00#8, 0x54#8, 0xe8#8, 0x0d#8, 0x00#8, 0x35#8,
    0xec#8, 0x0f#8, 0x41#8, 0xb2#8, 0x76#8, 0x00#8, 0x00#8, 0x14#8, 0xe8#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0xa7#8, 0x40#8, 0xf9#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0x09#8, 0x91#8, 0x40#8, 0xb8#8, 0x0a#8, 0x11#8, 0x40#8, 0xf8#8, 0x1b#8, 0xd1#8, 0x40#8, 0xb8#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8, 0xe9#8, 0x7b#8, 0x00#8, 0xf9#8, 0x09#8, 0x11#8, 0x41#8, 0xf8#8, 0x08#8, 0x91#8, 0x41#8, 0xf8#8, 0xe9#8, 0x2b#8, 0x10#8, 0xa9#8, 0xe8#8, 0x7f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x6b#8, 0x42#8, 0xf9#8, 0xe9#8, 0x6f#8, 0x42#8, 0xf9#8,
    0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0xe9#8, 0x93#8, 0x00#8, 0xf9#8, 0xc0#8, 0x3f#8, 0x00#8, 0x54#8, 0xfa#8, 0x73#8, 0x42#8, 0xf9#8, 0xe8#8, 0xa7#8, 0x40#8, 0xf9#8, 0xa8#8, 0x00#8, 0x00#8, 0xb4#8, 0xe1#8, 0xaf#8, 0x40#8, 0xf9#8, 0xe2#8, 0xa7#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x1a#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe2#8, 0x87#8, 0x53#8, 0xa9#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xfa#8, 0x8b#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0x6f#8, 0x42#8, 0xf9#8, 0xe8#8, 0x6b#8, 0x42#8, 0xf9#8, 0xe9#8, 0xbf#8, 0x00#8, 0xf9#8, 0xe9#8, 0x73#8, 0x42#8, 0xf9#8,
    0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0xe8#8, 0xaf#8, 0x00#8, 0xf9#8, 0xe9#8, 0xa3#8, 0x00#8, 0xf9#8, 0x21#8, 0x05#8, 0x00#8, 0x54#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x1c#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x6b#8, 0x42#8, 0xf9#8, 0xe9#8, 0x6f#8, 0x42#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0xe9#8, 0xaf#8, 0x00#8, 0xf9#8, 0xe0#8, 0x3c#8, 0x00#8, 0x54#8, 0xe8#8, 0x73#8, 0x42#8, 0xf9#8, 0xe8#8, 0x9f#8, 0x00#8, 0xf9#8, 0x9c#8, 0x00#8, 0x00#8, 0xb4#8, 0xe1#8, 0x03#8, 0x53#8, 0xa9#8,
    0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x79#8, 0x0a#8, 0x00#8, 0xb4#8, 0xe8#8, 0xbb#8, 0x43#8, 0xb9#8, 0x09#8, 0xb3#8, 0x43#8, 0xb8#8, 0x39#8, 0x00#8, 0x80#8, 0x52#8, 0xea#8, 0xdb#8, 0x43#8, 0xb9#8, 0x3a#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0x83#8, 0x03#8, 0xb9#8, 0xe8#8, 0xbb#8, 0x47#8, 0x79#8, 0x09#8, 0x33#8, 0x00#8, 0xb8#8, 0xe9#8, 0x13#8, 0x41#8, 0xf9#8, 0xe8#8, 0x0b#8, 0x06#8, 0x79#8, 0xe8#8, 0xa3#8, 0x48#8, 0x39#8, 0xea#8, 0x03#8, 0x03#8, 0xb9#8, 0xe9#8, 0x93#8, 0x01#8, 0xf9#8, 0xe8#8, 0xa3#8, 0x0c#8, 0x39#8, 0x45#8, 0x00#8, 0x00#8, 0x14#8,
    0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0x41#8, 0x05#8, 0x00#8, 0x54#8, 0xe9#8, 0x73#8, 0x42#8, 0xf9#8, 0x0a#8, 0x01#8, 0x80#8, 0xd2#8, 0x0a#8, 0x00#8, 0xf0#8, 0xf2#8, 0x28#8, 0xdd#8, 0x78#8, 0x92#8, 0x4c#8, 0x01#8, 0x40#8, 0xb2#8, 0x28#8, 0x00#8, 0x00#8, 0x14#8, 0xea#8, 0xbf#8, 0x40#8, 0xf9#8, 0xe9#8, 0x77#8, 0x42#8, 0xf9#8, 0xf9#8, 0x7b#8, 0x42#8, 0xf9#8, 0xe8#8, 0x93#8, 0x40#8, 0xf9#8, 0x56#8, 0xfd#8, 0x60#8, 0xd3#8, 0xea#8, 0xa3#8, 0x40#8, 0xf9#8, 0x3b#8, 0xfd#8, 0x60#8, 0xd3#8, 0xe9#8, 0xc7#8, 0x00#8, 0xf9#8, 0x3c#8, 0xfd#8, 0x78#8, 0xd3#8, 0xe9#8, 0x7f#8, 0x42#8, 0xf9#8,
    0x58#8, 0xfd#8, 0x78#8, 0xd3#8, 0xe9#8, 0xd7#8, 0x00#8, 0xf9#8, 0x48#8, 0x04#8, 0x00#8, 0xb4#8, 0xe8#8, 0xc7#8, 0x40#8, 0xf9#8, 0xe0#8, 0x8b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x93#8, 0x40#8, 0xf9#8, 0x17#8, 0x7d#8, 0x08#8, 0x53#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xef#8, 0x03#8, 0x17#8, 0xaa#8, 0x1d#8, 0x00#8, 0x00#8, 0x14#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0x61#8, 0x1e#8, 0x00#8, 0x54#8, 0x0a#8, 0x01#8, 0x80#8, 0xd2#8, 0xe9#8, 0x73#8, 0x42#8, 0xf9#8, 0x0a#8, 0x00#8, 0xf0#8, 0xf2#8, 0x4a#8, 0x01#8, 0x40#8, 0xb2#8, 0x28#8, 0xdd#8, 0x78#8, 0x92#8,
    0xea#8, 0xaf#8, 0x00#8, 0xf9#8, 0xf1#8, 0x00#8, 0x00#8, 0x14#8, 0xe9#8, 0x67#8, 0x53#8, 0x39#8, 0x0c#8, 0x01#8, 0x80#8, 0xd2#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x0c#8, 0x00#8, 0xf0#8, 0xf2#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8, 0x09#8, 0x01#8, 0x80#8, 0xd2#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x09#8, 0x00#8, 0xf0#8, 0xf2#8, 0x2c#8, 0x01#8, 0x7f#8, 0xb2#8, 0x17#8, 0xfd#8, 0x60#8, 0xd3#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0xe1#8, 0xab#8, 0x40#8, 0xf9#8, 0xfa#8, 0x97#8, 0x40#8, 0xf9#8, 0x0a#8, 0x01#8, 0x09#8, 0x2a#8, 0xe8#8, 0xc7#8, 0x00#8, 0xf9#8, 0xf5#8, 0x00#8, 0x00#8, 0x14#8,
    0xe8#8, 0xc7#8, 0x40#8, 0xf9#8, 0x1a#8, 0x7d#8, 0x08#8, 0x53#8, 0xef#8, 0x03#8, 0x1a#8, 0x2a#8, 0xe1#8, 0x33#8, 0x55#8, 0xa9#8, 0xee#8, 0x03#8, 0x1b#8, 0xaa#8, 0xfa#8, 0x97#8, 0x40#8, 0xf9#8, 0xea#8, 0xbf#8, 0x40#8, 0xf9#8, 0xeb#8, 0x03#8, 0x19#8, 0xaa#8, 0xed#8, 0xd7#8, 0x40#8, 0xf9#8, 0xfb#8, 0xa3#8, 0x40#8, 0xf9#8, 0xf0#8, 0x03#8, 0x18#8, 0xaa#8, 0xf7#8, 0x03#8, 0x16#8, 0xaa#8, 0xe8#8, 0x00#8, 0x00#8, 0x14#8],
  relocs := [
    { offset := 0x020, kind := .call26, target := .atom cliDropGlueSpeAtom.id 0, addend := 0 }, { offset := 0x088, kind := .call26, target := .atom cliDropGlueSpeAtom.id 0, addend := 0 },
    { offset := 0x0f4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x104, kind := .call26, target := .sym publicKeyDeserializeSym false, addend := 0 },
    { offset := 0x15c, kind := .call26, target := .atom cliTryAllocAtom.id 0, addend := 0 }, { offset := 0x18c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x19c, kind := .call26, target := .atom kemPubDeserAtom.id 0, addend := 0 }, { offset := 0x1d0, kind := .call26, target := .atom cliTryAllocAtom.id 0, addend := 0 },
    { offset := 0x1fc, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x2a8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }] }
set_option maxRecDepth 100000 in
theorem cliRunSub23f4Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub23f4Atom 0x23f4 = true := by decide

@[expose] def cliRunSub2740Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x2740 }, align := 4, bytes := [
    0xfa#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe8#8, 0x83#8, 0x43#8, 0xb9#8, 0x09#8, 0x33#8, 0x40#8, 0xb8#8, 0xeb#8, 0x13#8, 0x04#8, 0x91#8, 0xea#8, 0x03#8, 0x43#8, 0xb9#8, 0xe8#8, 0x03#8, 0x02#8, 0xb9#8, 0xe8#8, 0x0b#8, 0x46#8, 0x79#8, 0x69#8, 0xf1#8, 0x0f#8, 0xb8#8, 0xe9#8, 0x93#8, 0x41#8, 0xf9#8, 0xe8#8, 0xfb#8, 0x03#8, 0x79#8, 0xe8#8, 0xa3#8, 0x4c#8, 0x39#8, 0xea#8, 0xfb#8, 0x01#8, 0xb9#8, 0xe8#8, 0xc3#8, 0x07#8, 0x39#8, 0xe8#8, 0xab#8, 0x40#8, 0xf9#8, 0xe9#8, 0xf7#8, 0x00#8, 0xf9#8, 0xa8#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x97#8, 0x40#8, 0xf9#8, 0xe1#8, 0xab#8, 0x40#8, 0xf9#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xbb#8, 0x40#8, 0xf9#8, 0x88#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x87#8, 0x56#8, 0xa9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x78#8, 0x7f#8, 0x60#8, 0xd3#8, 0xe8#8, 0xcf#8, 0x40#8, 0xf9#8, 0x88#8, 0x00#8, 0x00#8, 0xb4#8, 0xe1#8, 0x83#8, 0x59#8, 0xa9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xdf#8, 0x40#8, 0xf9#8, 0xea#8, 0x43#8, 0x13#8, 0x91#8, 0xe0#8, 0x9b#8, 0xc0#8, 0x3d#8, 0x03#8, 0x00#8, 0x00#8, 0x90#8, 0x63#8, 0x00#8, 0x00#8, 0x91#8,
    0x05#8, 0x00#8, 0x00#8, 0x90#8, 0xa5#8, 0x00#8, 0x00#8, 0x91#8, 0xe8#8, 0x97#8, 0x01#8, 0xf9#8, 0xe8#8, 0x93#8, 0x40#8, 0xf9#8, 0xe0#8, 0x83#8, 0x0a#8, 0x91#8, 0xe1#8, 0x83#8, 0x0c#8, 0x91#8, 0xe4#8, 0x03#8, 0x13#8, 0xaa#8, 0xe8#8, 0x6b#8, 0x02#8, 0xf9#8, 0xe9#8, 0xa3#8, 0x50#8, 0xa9#8, 0x62#8, 0xc2#8, 0x03#8, 0x91#8, 0xe6#8, 0x43#8, 0x13#8, 0x91#8, 0xe7#8, 0x03#8, 0x1f#8, 0xaa#8, 0xf5#8, 0x93#8, 0x01#8, 0xf9#8, 0xe8#8, 0x6f#8, 0x02#8, 0xf9#8, 0xe8#8, 0xa7#8, 0x40#8, 0xf9#8, 0xe9#8, 0x77#8, 0x02#8, 0xf9#8, 0xe8#8, 0x73#8, 0x02#8, 0xf9#8, 0xe8#8, 0x7b#8, 0x40#8, 0xf9#8,
    0xe0#8, 0xcf#8, 0x80#8, 0x3d#8, 0x08#8, 0x03#8, 0x08#8, 0xaa#8, 0xfc#8, 0x93#8, 0x02#8, 0xf9#8, 0xe8#8, 0x7b#8, 0x02#8, 0xf9#8, 0xe8#8, 0xa7#8, 0x4f#8, 0xa9#8, 0xf7#8, 0x3b#8, 0x05#8, 0xb9#8, 0xfa#8, 0x43#8, 0x05#8, 0xb9#8, 0xe8#8, 0x83#8, 0x02#8, 0xf9#8, 0xe8#8, 0xc7#8, 0x40#8, 0xf9#8, 0xe9#8, 0x7f#8, 0x02#8, 0xf9#8, 0xe9#8, 0x03#8, 0x42#8, 0xb9#8, 0xe8#8, 0x0b#8, 0x05#8, 0xb9#8, 0xe8#8, 0xaf#8, 0x40#8, 0xf9#8, 0xf6#8, 0xaf#8, 0x02#8, 0xf9#8, 0xe8#8, 0x8b#8, 0x02#8, 0xf9#8, 0xe8#8, 0x9f#8, 0x40#8, 0xf9#8, 0xf9#8, 0xb3#8, 0x15#8, 0x39#8, 0xe8#8, 0x8f#8, 0x02#8, 0xf9#8,
    0xe8#8, 0xbf#8, 0x40#8, 0xf9#8, 0xe8#8, 0x97#8, 0x02#8, 0xf9#8, 0xe8#8, 0xa3#8, 0x40#8, 0xf9#8, 0xe8#8, 0x9b#8, 0x02#8, 0xf9#8, 0xe8#8, 0x1f#8, 0x41#8, 0xb9#8, 0xe8#8, 0x47#8, 0x05#8, 0xb9#8, 0xe8#8, 0xc3#8, 0x40#8, 0xf9#8, 0xe8#8, 0xa7#8, 0x02#8, 0xf9#8, 0xe8#8, 0xd7#8, 0x40#8, 0xf9#8, 0xe8#8, 0xab#8, 0x02#8, 0xf9#8, 0xe8#8, 0xcb#8, 0x40#8, 0xf9#8, 0xe8#8, 0xb3#8, 0x02#8, 0xf9#8, 0xe8#8, 0x67#8, 0x41#8, 0xb9#8, 0xe8#8, 0x6b#8, 0x05#8, 0xb9#8, 0xe8#8, 0x13#8, 0x04#8, 0x91#8, 0x08#8, 0xf1#8, 0x4f#8, 0xb8#8, 0xe8#8, 0x73#8, 0x05#8, 0xb9#8, 0x49#8, 0xd1#8, 0x09#8, 0xb8#8,
    0xe9#8, 0x23#8, 0x5c#8, 0x29#8, 0xe8#8, 0xd3#8, 0x15#8, 0x39#8, 0xe8#8, 0xfb#8, 0x43#8, 0x79#8, 0xe9#8, 0xd7#8, 0x15#8, 0x39#8, 0xe9#8, 0xfb#8, 0x41#8, 0xb9#8, 0xe8#8, 0xf7#8, 0x0a#8, 0x79#8, 0xe8#8, 0xc3#8, 0x47#8, 0x39#8, 0x49#8, 0x61#8, 0x0a#8, 0xb8#8, 0xe9#8, 0x77#8, 0x40#8, 0xf9#8, 0xe8#8, 0x33#8, 0x16#8, 0x39#8, 0xe8#8, 0xb3#8, 0x41#8, 0xb9#8, 0x49#8, 0xc1#8, 0x0a#8, 0xf8#8, 0xe9#8, 0xf7#8, 0x40#8, 0xf9#8, 0xe8#8, 0x37#8, 0x16#8, 0x39#8, 0xe8#8, 0x0b#8, 0x40#8, 0x91#8, 0x08#8, 0xc1#8, 0x0e#8, 0x91#8, 0x49#8, 0x41#8, 0x0b#8, 0xf8#8, 0xff#8, 0x03#8, 0x00#8, 0xb9#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xdb#8, 0x51#8, 0xf9#8, 0x1f#8, 0x0d#8, 0x00#8, 0xb1#8, 0xa0#8, 0x06#8, 0x00#8, 0x54#8, 0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0xa1#8, 0x04#8, 0x00#8, 0x54#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0xff#8, 0x07#8, 0x01#8, 0xf9#8, 0xe8#8, 0x0b#8, 0x01#8, 0xf9#8, 0xe8#8, 0x93#8, 0x40#8, 0xf9#8, 0xff#8, 0x0f#8, 0x01#8, 0xf9#8, 0xa8#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x8b#8, 0x40#8, 0xf9#8, 0xe1#8, 0x93#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xa3#8, 0x40#8, 0xf9#8, 0xa8#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0xbf#8, 0x40#8, 0xf9#8, 0xe1#8, 0xa3#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xaf#8, 0x40#8, 0xf9#8, 0xa8#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x9f#8, 0x40#8, 0xf9#8, 0xe1#8, 0xaf#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb5#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0xdf#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xe3#8, 0x40#8, 0xf9#8, 0x88#8, 0x00#8, 0x00#8, 0xb4#8, 0xe1#8, 0x03#8, 0x5c#8, 0xa9#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x53#8, 0x41#8, 0xf9#8, 0x01#8, 0x30#8, 0xff#8, 0xb4#8, 0xe0#8, 0x57#8, 0x41#8, 0xf9#8, 0x7c#8, 0xf9#8, 0xff#8, 0x17#8, 0xe9#8, 0x0b#8, 0x40#8, 0x91#8, 0xea#8, 0x07#8, 0x40#8, 0x91#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x29#8, 0xc1#8, 0x0e#8, 0x91#8, 0x4a#8, 0x41#8, 0x1d#8, 0x91#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0x20#8, 0x81#8, 0xc0#8, 0x3c#8, 0x21#8, 0x81#8, 0xc1#8, 0x3c#8, 0xe9#8, 0xef#8, 0x51#8, 0xf9#8, 0xe8#8, 0xab#8, 0x0b#8, 0xf9#8, 0x40#8, 0x81#8, 0x80#8, 0x3c#8, 0x41#8, 0x81#8, 0x81#8, 0x3c#8,
    0xe9#8, 0xbf#8, 0x0b#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x00#8, 0x80#8, 0x92#8, 0x88#8, 0x02#8, 0x00#8, 0xf9#8, 0xe8#8, 0x93#8, 0x40#8, 0xf9#8, 0xa8#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x8b#8, 0x40#8, 0xf9#8, 0xe1#8, 0x93#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xa3#8, 0x40#8, 0xf9#8, 0xa8#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0xbf#8, 0x40#8, 0xf9#8, 0xe1#8, 0xa3#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xaf#8, 0x40#8, 0xf9#8, 0xa8#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x9f#8, 0x40#8, 0xf9#8, 0xe1#8, 0xaf#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb5#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0xdf#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf8#8, 0x5b#8, 0x5c#8, 0xa9#8, 0x87#8, 0x00#8, 0x00#8, 0x14#8, 0xe0#8, 0xd7#8, 0xc5#8, 0x3d#8, 0xe1#8, 0xdb#8, 0xc5#8, 0x3d#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe2#8, 0xdf#8, 0xc5#8, 0x3d#8, 0xe0#8, 0x37#8, 0x81#8, 0x3d#8, 0xe1#8, 0x3b#8, 0x81#8, 0x3d#8, 0xe2#8, 0x3f#8, 0x81#8, 0x3d#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa9#8, 0x00#8, 0x00#8, 0x14#8, 0x0a#8, 0x01#8, 0x80#8, 0xd2#8, 0xe9#8, 0x67#8, 0x53#8, 0x39#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x0a#8, 0x00#8, 0xf0#8, 0xf2#8, 0xea#8, 0xaf#8, 0x00#8, 0xf9#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8, 0x09#8, 0x01#8, 0x80#8, 0xd2#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x09#8, 0x00#8, 0xf0#8, 0xf2#8, 0x29#8, 0x01#8, 0x7f#8, 0xb2#8, 0xe9#8, 0xaf#8, 0x00#8, 0xf9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x0a#8, 0xfd#8, 0x60#8, 0xd3#8, 0x08#8, 0x01#8, 0x09#8, 0x2a#8, 0xea#8, 0xdb#8, 0x00#8, 0xf9#8, 0xe8#8, 0x1f#8, 0x01#8, 0xb9#8, 0xe8#8, 0xcb#8, 0x00#8, 0xf9#8, 0xe8#8, 0xc7#8, 0x00#8, 0xf9#8],
  relocs := [
    { offset := 0x04c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x060, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x078, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x088, kind := .adrpHi21, target := .atom sessionStoreVtAtom.id 0, addend := 0 },
    { offset := 0x08c, kind := .addLo12, target := .atom sessionStoreVtAtom.id 0, addend := 0 }, { offset := 0x090, kind := .adrpHi21, target := .atom identityStoreVtAtom.id 0, addend := 0 },
    { offset := 0x094, kind := .addLo12, target := .atom identityStoreVtAtom.id 0, addend := 0 }, { offset := 0x1b0, kind := .call26, target := .sym handshakeInitiateSym false, addend := 0 },
    { offset := 0x1ec, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x204, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x21c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x230, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x244, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x28c, kind := .call26, target := .atom cliDropGlueSpeAtom.id 0, addend := 0 },
    { offset := 0x2ac, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x2c4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x2dc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x2f0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x318, kind := .call26, target := .atom cliDropGlueSpeAtom.id 0, addend := 0 }] }
#derive_code_word_tree cliRunSub2740Atom
set_option maxRecDepth 100000 in
theorem cliRunSub2740Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub2740Atom 0x2740 = true := by decide

theorem reaches_exit_cliRunSub_bv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff : Nat) (localEnd targetOff : BitVec 64) (htgt : BitVec.ofNat 64 startOff + localEnd = targetOff := by decide)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl cliRunAtom.id subAtom.id startOff) ∗ rest)
    (hk : Reaches onExit (pl.atomAddr cliRunAtom.id + targetOff) rest post) :
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id subAtom.id startOff).atomAddr subAtom.id + localEnd) P post := by
  have hpc : (shiftAtomPl pl cliRunAtom.id subAtom.id startOff).atomAddr subAtom.id + localEnd = pl.atomAddr cliRunAtom.id + targetOff := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, htgt]
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (AtomSep.sepConj_elim_right _ _)) hk

theorem finish_mono {onExit : ProcessOutcome → Prop} {pc endPc : BitVec 64} {P1 P2 Q1 Q2 : SepProp}
    (hp : P1 ⊢ P2) (hq : Q1 ⊢ Q2) (hr : ReachesAt onExit pc endPc P2 Q1) : ReachesAt onExit pc endPc P1 Q2 :=
  Reaches.mono_pre hp (MainRunInit2.reachesAt_mono_post hq hr)

@[expose] def copyW1 (lo : BitVec 32) (hi : BitVec 64) : BitVec 64 := (hi <<< 32) ||| lo.zeroExtend 64
@[expose] def copyW2 (x27 hi8 : BitVec 64) : BitVec 64 := (hi8 <<< 56) ||| (x27 &&& 0x00ffffffffffffff#64)
@[expose] def copyW3 (b0 m1 m2 b7 : BitVec 64) : BitVec 64 := (b7 <<< 56) ||| ((m2 &&& 16777215#64) <<< 32) ||| ((m1 &&& 16777215#64) <<< 8) ||| (b0 &&& 0xff#64)

private theorem copyW_props (lo : BitVec 32) (hi x27 hi8 b0 m1 m2 b7 : BitVec 64) :
    lo = (copyW1 lo hi).truncate 32 ∧ hi.truncate 32 = ((copyW1 lo hi) >>> 32).truncate 32 ∧
    x27 &&& 0x00ffffffffffffff#64 = (copyW2 x27 hi8) &&& 0x00ffffffffffffff#64 ∧ hi8.truncate 8 = ((copyW2 x27 hi8) >>> 56).truncate 8 ∧
    b0.truncate 8 = (copyW3 b0 m1 m2 b7).truncate 8 ∧ m1.truncate 24 = ((copyW3 b0 m1 m2 b7) >>> 8).truncate 24 ∧
    m2.truncate 24 = ((copyW3 b0 m1 m2 b7) >>> 32).truncate 24 ∧ b7.truncate 8 = ((copyW3 b0 m1 m2 b7) >>> 56).truncate 8 := by
  dsimp only [copyW1, copyW2, copyW3]
  refine ⟨by ext i hi'; interval_cases i <;> simp, by ext i hi'; interval_cases i <;> simp,
    by ext i hi'; interval_cases i <;> simp, by ext i hi'; interval_cases i <;> simp,
    by ext i hi'; interval_cases i <;> simp, by ext i hi'; interval_cases i <;> simp,
    by ext i hi'; interval_cases i <;> simp, by ext i hi'; interval_cases i <;> simp⟩

theorem sroa2aa8_copy (rb : MachineRegs) (m11c : BitVec 32) (m188 m190 m1b0 : BitVec 64) :
    SroaSpe2aa8 rb m11c m188 m190 m1b0 (copyW1 m11c m1b0) (copyW2 rb.x27 m190) (copyW3 m188 rb.x23 rb.x24 rb.x28) rb.x22 := by
  rcases copyW_props m11c m1b0 rb.x27 m190 m188 rb.x23 rb.x24 rb.x28 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩

theorem sroa2adc_copy (rb : MachineRegs) (m188 : BitVec 64) :
    SroaSpe2adc rb m188 rb.x12 (copyW1 (rb.x10.truncate 32) rb.x23) (copyW2 rb.x27 rb.x16) (copyW3 m188 rb.x15 rb.x14 rb.x28) rb.x11 rb.x13 := by
  rcases copyW_props (rb.x10.truncate 32) rb.x23 rb.x27 rb.x16 m188 rb.x15 rb.x14 rb.x28 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, rfl, rfl⟩

theorem reaches_finish_2aa8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortEnv : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pan : Bool) (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr oPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (oCap kCap sCap rCap lCap bCap : Nat) (qTail : BitVec 128) (m11c : BitVec 32) (m188 m190 m1b0 w0 w1 w2 w3 w4 w5 : BitVec 64) (dqIn dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry) (rName lName input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (physFloor slotsFloor pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (ho63 : oCap < 2 ^ 63) (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64) (hb63 : bCap < 2 ^ 63) (hpan : pan = false) (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap)
    (hsroa : SroaSpe2aa8 rb m11c m188 m190 m1b0 w1 w2 w3 w4) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2aa8#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit spF 0x110 ∗
        ptsToU64 (spF + 0x110#64) .full (BitVec.ofNat 64 oCap) ∗ ptsToUninit (spF + 0x118#64) 4 ∗ ptsToU32 (spF + 0x11c#64) .full m11c ∗
        ptsToU64 (spF + 0x120#64) .full oPtr ∗ ptsToU64 (spF + 0x128#64) .full kPtr ∗ ptsToUninit (spF + 0x130#64) 0x20 ∗
        ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (spF + 0x158#64) .full w0 ∗ ptsToUninit (spF + 0x160#64) 8 ∗
        ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToUninit (spF + 0x178#64) 16 ∗
        ptsToU64 (spF + 0x188#64) .full m188 ∗ ptsToU64 (spF + 0x190#64) .full m190 ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full w5 ∗ ptsToU64 (spF + 0x1b0#64) .full m1b0 ∗
        ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToUninit (spF + 0x1e0#64) 0x80 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗ ptsToUninit (spF + 0x270#64) 0x30 ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x2c0#64) 0x210 ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗
        ptsToUninit (spF + 0x500#64) 0x1250 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x1780#64) 0xc30 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsToUninit (spF + 0x23e0#64) 0x610 ∗ SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗ RawHeapBuf m.Block oCap oPtr ∗ RawHeapBuf m.Block kCap kPtr ∗
        RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ ptsToUninit callPtr 56 ∗
        ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ (if pan then abortEnv else emp))
      (InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap) := by
  unfold ReachesAt
  refine reaches_vecTail_to_raw m.Block lCap lPtr lName hl_le hl_ne hl_bnd (by sep_frame; exact Entails.rfl) ?_
  refine reaches_open_cliAddr_raw m.Block (spF + 0x2a0#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
  rw [ptsToUninit_add (addr := spF + 0x178#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_init_err_2aa8_at m rb0 rb spF sretPtr storesPtr oPtr kPtr sPtr rPtr lPtr bPtr pPtr oCap kCap sCap rCap lCap bCap pCap
      m11c m188 m190 m1b0 w0 w1 w2 w3 w4 w5 st pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack ho63 hk63 hs63 hr63 hl63 hb63 hp63 hsp hx19 hx20 hx21 hsroa hsimd) ?_
  sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x110 32 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 0x20 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x30 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 0x38 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x50 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 0x58 72 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x2a0#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact reaches_finish_err_post m pan rb0 rb1 spF sretPtr callPtr storesPtr inputPtr nextPtr qTail dqIn dqFs dqTape entries input tape physFloor slotsFloor pa sa remCap hpan hpa hsa hsp1 hsimd1 (by dsimp only [InitBundlePass, InitFrame2Gap, Nat.reduceAdd]; sep_frame)

/-! ## 2. Slice Splitters, 7-Byte Overlap Helpers, & `PreKeyBundleOwn` Fractional Borrow -/

theorem splitId_eq {file rest : List (BitVec 8)} {id : BitVec 32} (h : splitId file = some (id, rest)) :
    file = file.take 4 ++ rest ∧ (file.take 4).length = 4 ∧ 4 + rest.length = file.length := by
  unfold splitId at h; rcases file with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try contradiction
  injection h with hp; injection hp with _ hr; subst hr; exact ⟨rfl, rfl, by simp; omega⟩

theorem kemPublicKeyDecode_len {bs kpkRaw : List (BitVec 8)} (h : kemPublicKeyDecode bs = .ok kpkRaw) : kpkRaw.length = 1568 := by
  unfold kemPublicKeyDecode at h
  rcases bs with _ | ⟨b, rest⟩
  · simp at h
  · by_cases hb : b = 8#8
    · by_cases hlen : rest.length = 1568
      · simp [hb, hlen] at h; subst h; exact hlen
      · simp [hb, hlen] at h
    · simp [hb] at h

theorem tr8_ze64_b8 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
theorem tr16_ze64_h16 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
theorem tr32_ze64_w32 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
theorem tr8_ze64_ze32_b8 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) = b := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
theorem lsr_ze64_w8_tr24 (w : BitVec 64) : BitVec.truncate 24 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (w.truncate 32) >>> 8))) = (w >>> 8).truncate 24 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 8 + i < 32 by omega, show 8 + i < 64 by omega]
attribute [local simp] tr8_ze64_b8 tr16_ze64_h16 tr32_ze64_w32 tr8_ze64_ze32_b8

theorem sw1_recombine (w : BitVec 64) : (BitVec.zeroExtend 64 ((w >>> 32).truncate 32) <<< 32) ||| BitVec.zeroExtend 64 (w.truncate 32) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h32 : i < 32
  · simp [hi, h32]
  · simp [hi, h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

private theorem pk32_decomp {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 : BitVec 8) (w9 : BitVec 32) (h13 : BitVec 16) (q15 q23 : BitVec 64) (b31 : BitVec 8),
      bs = [b0, b1, b2, b3, b4, b5, b6] ++ [b7] ++ [b8] ++ leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, r9⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (exfalso; simp at h32; done)
  have hr9 : r9.length = 23 := by simp at h32; omega
  have hw9 : leBytes32 (word32OfBytesLE r9 0) = r9.take 4 := by simpa using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := r9) (off := 0) (by omega)
  have hh13 : leBytes16 (word16OfBytesLE r9 4) = (r9.drop 4).take 2 := by simpa using AtomSep.Pure.leBytes16_word16OfBytesLE (xs := r9) (off := 4) (by omega)
  have hq15 : leBytes64 (word64OfBytesLE r9 6) = (r9.drop 6).take 8 := by simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := r9) (off := 6) (by omega)
  have hq23 : leBytes64 (word64OfBytesLE r9 14) = (r9.drop 14).take 8 := by simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := r9) (off := 14) (by omega)
  have hr22 : (r9.drop 22).length = 1 := by simp [hr9]
  rcases hd22 : r9.drop 22 with _ | ⟨b31, _ | _⟩ <;> rw [hd22] at hr22 <;> try (exfalso; simp at hr22; done)
  refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, word32OfBytesLE r9 0, word16OfBytesLE r9 4, word64OfBytesLE r9 6, word64OfBytesLE r9 14, b31, ?_⟩
  rw [hw9, hh13, hq15, hq23, ← hd22]
  have c1 : (r9.drop 14).take 8 ++ r9.drop 22 = r9.drop 14 := by (conv_rhs => rw [← List.take_append_drop 8 (r9.drop 14)]); rw [List.drop_drop]
  have c2 : (r9.drop 6).take 8 ++ r9.drop 14 = r9.drop 6 := by (conv_rhs => rw [← List.take_append_drop 8 (r9.drop 6)]); rw [List.drop_drop]
  have c3 : (r9.drop 4).take 2 ++ r9.drop 6 = r9.drop 4 := by (conv_rhs => rw [← List.take_append_drop 2 (r9.drop 4)]); rw [List.drop_drop]
  simp only [List.append_assoc, List.cons_append, List.nil_append]; rw [c1, c2, c3, List.take_append_drop 4 r9]

theorem ptsTo7_lo (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6] = (ptsToU32 p .full (ofLe32 b0 b1 b2 b3) ∗ ptsTo (p + 4#64) .full [b4, b5, b6]) := by
  rw [show ([b0, b1, b2, b3, b4, b5, b6] : List (BitVec 8)) = [b0, b1, b2, b3] ++ [b4, b5, b6] from rfl, ptsTo_append (addr := p) (by simp), ptsTo_reg4_eq]; rfl

theorem ptsTo7_hi (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6] = (ptsTo p .full [b0, b1, b2] ∗ ptsToU32 (p + 3#64) .full (ofLe32 b3 b4 b5 b6)) := by
  rw [show ([b0, b1, b2, b3, b4, b5, b6] : List (BitVec 8)) = [b0, b1, b2] ++ [b3, b4, b5, b6] from rfl, ptsTo_append (addr := p) (by simp), ptsTo_reg4_eq]; rfl

theorem reaches_prep_overlap7_fwd {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (b0 b1 b2 b3 : BitVec 8) (hperm : P ⊢ (ptsToU32 p .full (ofLe32 b0 b1 b2 b3) ∗ ptsToUninit (p + 4#64) 3) ∗ R)
    (hk : Reaches onExit pc (ptsTo p .full [b0, b1, b2] ∗ ptsToUninit (p + 3#64) 4 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; rw [← ptsTo_reg4_eq, show ([b0, b1, b2, b3] : List (BitVec 8)) = [b0, b1, b2] ++ [b3] from rfl, ptsTo_append (addr := p) (by simp), show BitVec.ofNat 64 ([b0, b1, b2] : List (BitVec 8)).length = 3#64 from rfl]
  refine reaches_forget_ptsTo (p + 3#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit (p + 3#64) 1 3 (by decide) (by rw [show (p + 3#64) + 1#64 = p + 4#64 by bv_omega]; sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm) hk)

theorem reaches_prep_overlap7_rev {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (b3 b4 b5 b6 : BitVec 8) (hperm : P ⊢ (ptsToUninit p 3 ∗ ptsToU32 (p + 3#64) .full (ofLe32 b3 b4 b5 b6)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 4 ∗ ptsTo (p + 4#64) .full [b4, b5, b6] ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; rw [← ptsTo_reg4_eq, show ([b3, b4, b5, b6] : List (BitVec 8)) = [b3] ++ [b4, b5, b6] from rfl, ptsTo_append (addr := p + 3#64) (by simp)]
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo (p + 3#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit p 3 1 (by decide) (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm) hk)

theorem ptsTo_pk32_split (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 : BitVec 8) (w9 : BitVec 32) (h13 : BitVec 16) (q15 q23 : BitVec 64) (b31 : BitVec 8) :
    ptsTo p .full ([b0, b1, b2, b3, b4, b5, b6] ++ [b7] ++ [b8] ++ leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31]) =
      (ptsTo p .full [b0, b1, b2, b3, b4, b5, b6] ∗ ptsToU8 (p + 7#64) .full b7 ∗ ptsToU8 (p + 8#64) .full b8 ∗ ptsToU32 (p + 9#64) .full w9 ∗
        ptsToU16 (p + 13#64) .full h13 ∗ ptsToU64 (p + 15#64) .full q15 ∗ ptsToU64 (p + 23#64) .full q23 ∗ ptsToU8 (p + 31#64) .full b31) := by
  dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64]; simp only [List.append_assoc]; repeat rw [ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, AtomSep.length_leBytes16, AtomSep.length_leBytes32, AtomSep.length_leBytes64, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 3. Scratch Stack Carve & Stages A–B (`+0x0654..+0x2744`) -/

@[expose] def InitGapRest (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 0x004#64) 0xdc ∗ ptsToUninit (spF + 0x1e0#64) 8 ∗ ptsToUninit (spF + 0x1f1#64) 7 ∗ ptsToUninit (spF + 0x1fe#64) 2 ∗
  ptsToUninit (spF + 0x207#64) 1 ∗ ptsToUninit (spF + 0x229#64) 0x37 ∗ ptsToUninit (spF + 0x270#64) 0x30 ∗ ptsToUninit (spF + 0x2c0#64) 0x40 ∗
  ptsToUninit (spF + 0x306#64) 0x1a ∗ ptsToUninit (spF + 0x340#64) 0x40 ∗ ptsToUninit (spF + 0x387#64) 0x31 ∗ ptsToUninit (spF + 0x3bf#64) 0x19 ∗
  ptsToUninit (spF + 0x3de#64) 0xf2 ∗ ptsToUninit (spF + 0x628#64) 0x1128 ∗ ptsToUninit (spF + 0x1780#64) 0xc30 ∗ ptsToUninit (spF + 0x23e0#64) 0x610

abbrev InitGapMidLHS (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 0x110 ∗ ptsToUninit (spF + 0x1e0#64) 0x80 ∗ ptsToUninit (spF + 0x270#64) 0x30 ∗ ptsToUninit (spF + 0x2c0#64) 0x210 ∗
  ptsToUninit (spF + 0x500#64) 0x1250 ∗ ptsToUninit (spF + 0x1780#64) 0xc30 ∗ ptsToUninit (spF + 0x23e0#64) 0x610

abbrev InitGapMidCarved (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 4 ∗ ptsToUninit (spF + 0x0e0#64) 16 ∗ ptsToUninit (spF + 0x0f0#64) 32 ∗ ptsToUninit (spF + 0x1e8#64) 8 ∗ ptsToUninit (spF + 0x1f0#64) 1 ∗
  ptsToUninit (spF + 0x1f8#64) 4 ∗ ptsToUninit (spF + 0x1fc#64) 2 ∗ ptsToUninit (spF + 0x200#64) 7 ∗ ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 9 ∗
  ptsToUninit (spF + 0x300#64) 6 ∗ ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x380#64) 7 ∗ ptsToUninit (spF + 0x3b8#64) 7 ∗ ptsToUninit (spF + 0x3d8#64) 6 ∗
  ptsToUninit (spF + 0x500#64) 296 ∗ InitGapRest spF

private theorem init_gap_mid_eq (spF : BitVec 64) : InitGapMidLHS spF = InitGapMidCarved spF := by
  dsimp only [InitGapMidLHS, InitGapMidCarved, InitGapRest]
  rw [ptsToUninit_add (addr := spF) (m := 4) (n := 0x10c) (by decide), ptsToUninit_add (addr := spF + 4#64) (m := 0xdc) (n := 48) (by decide), ptsToUninit_add (addr := (spF + 4#64) + 0xdc#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := spF + 0x1e0#64) (m := 8) (n := 0x78) (by decide), ptsToUninit_add (addr := (spF + 0x1e0#64) + 8#64) (m := 8) (n := 0x70) (by decide), ptsToUninit_add (addr := ((spF + 0x1e0#64) + 8#64) + 8#64) (m := 1) (n := 0x6f) (by decide),
      ptsToUninit_add (addr := (((spF + 0x1e0#64) + 8#64) + 8#64) + 1#64) (m := 7) (n := 0x68) (by decide), ptsToUninit_add (addr := ((((spF + 0x1e0#64) + 8#64) + 8#64) + 1#64) + 7#64) (m := 4) (n := 0x64) (by decide), ptsToUninit_add (addr := (((((spF + 0x1e0#64) + 8#64) + 8#64) + 1#64) + 7#64) + 4#64) (m := 2) (n := 0x62) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x1e0#64) + 8#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) (m := 2) (n := 0x60) (by decide), ptsToUninit_add (addr := (((((((spF + 0x1e0#64) + 8#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) + 2#64) (m := 7) (n := 0x59) (by decide), ptsToUninit_add (addr := ((((((((spF + 0x1e0#64) + 8#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) + 2#64) + 7#64) (m := 1) (n := 0x58) (by decide),
      ptsToUninit_add (addr := (((((((((spF + 0x1e0#64) + 8#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) + 2#64) + 7#64) + 1#64) (m := 24) (n := 0x40) (by decide), ptsToUninit_add (addr := ((((((((((spF + 0x1e0#64) + 8#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) + 2#64) + 7#64) + 1#64) + 24#64) (m := 9) (n := 0x37) (by decide),
      ptsToUninit_add (addr := spF + 0x2c0#64) (m := 0x40) (n := 0x1d0) (by decide), ptsToUninit_add (addr := (spF + 0x2c0#64) + 0x40#64) (m := 6) (n := 0x1ca) (by decide), ptsToUninit_add (addr := ((spF + 0x2c0#64) + 0x40#64) + 6#64) (m := 0x1a) (n := 0x1b0) (by decide),
      ptsToUninit_add (addr := (((spF + 0x2c0#64) + 0x40#64) + 6#64) + 0x1a#64) (m := 32) (n := 0x190) (by decide), ptsToUninit_add (addr := ((((spF + 0x2c0#64) + 0x40#64) + 6#64) + 0x1a#64) + 32#64) (m := 0x40) (n := 0x150) (by decide), ptsToUninit_add (addr := (((((spF + 0x2c0#64) + 0x40#64) + 6#64) + 0x1a#64) + 32#64) + 0x40#64) (m := 7) (n := 0x149) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x2c0#64) + 0x40#64) + 6#64) + 0x1a#64) + 32#64) + 0x40#64) + 7#64) (m := 0x31) (n := 0x118) (by decide), ptsToUninit_add (addr := (((((((spF + 0x2c0#64) + 0x40#64) + 6#64) + 0x1a#64) + 32#64) + 0x40#64) + 7#64) + 0x31#64) (m := 7) (n := 0x111) (by decide), ptsToUninit_add (addr := ((((((((spF + 0x2c0#64) + 0x40#64) + 6#64) + 0x1a#64) + 32#64) + 0x40#64) + 7#64) + 0x31#64) + 7#64) (m := 0x19) (n := 0xf8) (by decide),
      ptsToUninit_add (addr := (((((((((spF + 0x2c0#64) + 0x40#64) + 6#64) + 0x1a#64) + 32#64) + 0x40#64) + 7#64) + 0x31#64) + 7#64) + 0x19#64) (m := 6) (n := 0xf2) (by decide), ptsToUninit_add (addr := spF + 0x500#64) (m := 296) (n := 0x1128) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem unsplit_init_gap_mid (spF : BitVec 64) : InitGapMidCarved spF ⊢ InitGapMidLHS spF := Entails.of_eq (init_gap_mid_eq spF).symm

private theorem init_gap_full_eq (spF : BitVec 64) :
    InitFrame2Gap spF = (ptsToUninit (spF + 0x110#64) 8 ∗ ptsToUninit (spF + 0x118#64) 4 ∗ ptsToUninit (spF + 0x11c#64) 4 ∗ ptsToUninit (spF + 0x120#64) 16 ∗ InitGapMidCarved spF) := by
  rw [← init_gap_mid_eq spF]; unfold InitFrame2Gap InitGapMidLHS
  rw [ptsToUninit_add (addr := spF) (m := 0x110) (n := 32) (by decide), ptsToUninit_add (addr := spF + 0x110#64) (m := 8) (n := 24) (by decide), ptsToUninit_add (addr := (spF + 0x110#64) + 8#64) (m := 4) (n := 20) (by decide), ptsToUninit_add (addr := ((spF + 0x110#64) + 8#64) + 4#64) (m := 4) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem carve_init_gap (spF : BitVec 64) :
    InitFrame2Gap spF ⊢ ptsToUninit (spF + 0x110#64) 8 ∗ ptsToUninit (spF + 0x118#64) 4 ∗ ptsToUninit (spF + 0x11c#64) 4 ∗ ptsToUninit (spF + 0x120#64) 16 ∗ InitGapMidCarved spF :=
  Entails.of_eq (init_gap_full_eq spF)

theorem unsplit_init_gap_full (spF : BitVec 64) :
    (ptsToUninit (spF + 0x110#64) 8 ∗ ptsToUninit (spF + 0x118#64) 4 ∗ ptsToUninit (spF + 0x11c#64) 4 ∗ ptsToUninit (spF + 0x120#64) 16 ∗ InitGapMidCarved spF) ⊢ InitFrame2Gap spF :=
  Entails.of_eq (init_gap_full_eq spF).symm

@[expose] def OpkHold (spF : BitVec 64) (optId : Option (BitVec 32)) (optPk : Option PublicKey) : SepProp :=
  match optId, optPk with
  | none, none => ptsToUninit (spF + 0x0e0#64) 16 ∗ ptsToUninit (spF + 0x11c#64) 4 ∗ ptsToUninit (spF + 0x220#64) 9 ∗ ptsToUninit (spF + 0x3b8#64) 7 ∗ ptsToUninit (spF + 0x3d8#64) 6
  | some opkId, some opkPk =>
    ∃ₛ (b0 b1 b2 b3 b4 b5 b6 b7 b8 : BitVec 8) (w9 : BitVec 32) (h13 : BitVec 16) (q15 q23 : BitVec 64) (b31 : BitVec 8),
      ⌜opkPk.bytes.toList = [b0, b1, b2, b3, b4, b5, b6] ++ [b7] ++ [b8] ++ leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31]⌝ ∗
      ptsToU32 (spF + 0x0e0#64) .full (b8.zeroExtend 32) ∗ ptsToU32 (spF + 0x0e4#64) .full (b7.zeroExtend 32) ∗ ptsToU64 (spF + 0x0e8#64) .full q15 ∗
      ptsToU32 (spF + 0x11c#64) .full opkId ∗ ptsToU64 (spF + 0x220#64) .full q23 ∗ ptsToU8 (spF + 0x228#64) .full b31 ∗
      ptsTo (spF + 0x3b8#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗ ptsToU32 (spF + 0x3d8#64) .full w9 ∗ ptsToU16 (spF + 0x3dc#64) .full h13
  | _, _ => ⌜False⌝

theorem reaches_forget_opkHold {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (optId : Option (BitVec 32)) (optPk : Option PublicKey) (hperm : P ⊢ OpkHold spF optId optPk ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x0e0#64) 16 ∗ ptsToUninit (spF + 0x11c#64) 4 ∗ ptsToUninit (spF + 0x220#64) 9 ∗ ptsToUninit (spF + 0x3b8#64) 7 ∗ ptsToUninit (spF + 0x3d8#64) 6 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases optId <;> cases optPk <;> dsimp only [OpkHold]
  · exact Reaches.mono_pre (by sep_perm) hk
  · exact Reaches.assert_pure (φ := False) (by sep_cancel) False.elim
  · exact Reaches.assert_pure (φ := False) (by sep_cancel) False.elim
  · sym_open_inv as ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, w9, h13, q15, q23, b31, _⟩; dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64]
    refine reaches_forget_ptsTo (spF + 0x0e0#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (spF + 0x0e4#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (spF + 0x0e8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (spF + 0x0e0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x0e0#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (spF + 0x11c#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (spF + 0x220#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (spF + 0x228#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (spF + 0x220#64) 8 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x3b8#64) 7 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (spF + 0x3d8#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (spF + 0x3dc#64) 2 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit (spF + 0x3d8#64) 4 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; dsimp only [Nat.reduceAdd]; exact Reaches.mono_pre (by sep_cancel) hk

theorem reaches_forget_curve_noType {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) {pad7 tail24 : List (BitVec 8)} (hp7 : pad7.length = 7) (ht24 : tail24.length = 24)
    (hperm : P ⊢ (ptsToU8 p .full 1#8 ∗ ptsTo (p + 1#64) .full pad7 ∗ ptsTo (p + 8#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (p + 16#64) .full tail24 ∗ ptsToUninit (p + 40#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU8]
  refine reaches_forget_ptsTo p 1 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (p + 1#64) 7 (by sep_frame; exact Entails.rfl) hp7 ?_
  refine reaches_forget_ptsTo (p + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (p + 16#64) 24 (by sep_frame; exact Entails.rfl) ht24 ?_
  refine reaches_merge_uninit p 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 16 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]; exact Reaches.mono_pre (by sep_cancel) hk

theorem reaches_forget_curve_badType {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (t : BitVec 8) {pad7 tail30 : List (BitVec 8)} (hp7 : pad7.length = 7) (ht30 : tail30.length = 30)
    (hperm : P ⊢ (ptsToU8 p .full 1#8 ∗ ptsTo (p + 1#64) .full pad7 ∗ ptsTo (p + 8#64) .full [1#8] ∗ ptsTo (p + 9#64) .full [t] ∗ ptsTo (p + 10#64) .full tail30 ∗ ptsToUninit (p + 40#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU8]
  refine reaches_forget_ptsTo p 1 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (p + 1#64) 7 (by sep_frame; exact Entails.rfl) hp7 ?_
  refine reaches_forget_ptsTo (p + 8#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (p + 9#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (p + 10#64) 30 (by sep_frame; exact Entails.rfl) ht30 ?_
  refine reaches_merge_uninit p 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 9 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 10 30 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]; exact Reaches.mono_pre (by sep_cancel) hk

theorem reaches_forget_curve_badLen {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (n : Nat) {pad7 tail16 : List (BitVec 8)} (hp7 : pad7.length = 7) (ht16 : tail16.length = 16)
    (hperm : P ⊢ (ptsToU8 p .full 1#8 ∗ ptsTo (p + 1#64) .full pad7 ∗ ptsTo (p + 8#64) .full [2#8] ∗ ptsTo (p + 9#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗ ptsTo (p + 24#64) .full tail16 ∗ ptsToUninit (p + 40#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU8]
  refine reaches_forget_ptsTo p 1 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (p + 1#64) 7 (by sep_frame; exact Entails.rfl) hp7 ?_
  refine reaches_forget_ptsTo (p + 8#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (p + 9#64) 7 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (p + 16#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (p + 24#64) 16 (by sep_frame; exact Entails.rfl) ht16 ?_
  refine reaches_merge_uninit p 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 9 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]; exact Reaches.mono_pre (by sep_cancel) hk

theorem ptsTo_signed_split (p : BitVec 64) {file keyRaw sig : List (BitVec 8)} {id : BitVec 32}
    (h : splitSigned file = some (id, keyRaw, sig)) (hb : p.toNat + file.length ≤ 2 ^ 64) :
    ptsTo p .full file = (ptsTo p .full (file.take 4) ∗ ptsTo (p + 4#64) .full keyRaw ∗ ptsTo (p + (4#64 + BitVec.ofNat 64 keyRaw.length)) .full sig) := by
  rcases splitSigned_eq h with ⟨hcat, ht4, _, hsum⟩; conv_lhs => rw [hcat]
  rw [ptsTo_append (addr := p) (by simp [ht4]; omega), ptsTo_append (addr := p) (by simp [ht4]; omega)]
  simp only [ht4, List.length_append, BitVec.ofNat_add, sepConj_assoc]

theorem vec64_tail {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {bs : List (BitVec 8)} (h64 : bs.length = 64) :
    block ptr 64 ⊢ VecU8Tail block 64 ptr .full bs := by
  unfold VecU8Tail; simp [h64, ptsToUninit_zero]; exact Entails.rfl

theorem readBundleData_pre_opk {entries : FsPath → Option FsEntry} {bundleDir idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile : List (BitVec 8)}
    {rDev : BitVec 8} {ik : IdentityKey} {regId spkId kpkId : BitVec 32}
    (hidR : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs) (hidD : decodeIdentityKey idBs = .ok ik)
    (hregR : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs) (hregD : readU32LE regBs = some regId)
    (hspkR : bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile) (hspkS : splitSigned spkFile = some (spkId, spkKeyRaw, spkSig))
    (hkpkR : bundleReadFileOpt entries bundleDir kpkFileBytes = some kpkFile) (hkpkS : splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig))
    (hopkR : bundleReadFileOpt entries bundleDir opkFileBytes = some opkFile) :
    readBundleData? entries bundleDir rDev = (do
      let (optId, optPk) ← (if opkFile.isEmpty then some (none, none) else do let (opkId, opkKeyRaw) ← splitId opkFile; let opkPk ← (PublicKey.deserialize opkKeyRaw).toOption; some (some opkId, some opkPk))
      let spkPk ← (PublicKey.deserialize spkKeyRaw).toOption
      let kpkRaw ← (kemPublicKeyDecode kpkKeyRaw).toOption
      some { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk, signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig, kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig, identityKey := ik }) := by
  unfold readBundleData?
  rw [hidR, opt_bind_some, hidD, except_ok_toOpt, opt_bind_some, hregR, opt_bind_some, hregD, opt_bind_some, hspkR, opt_bind_some, hspkS, opt_bind_some]
  change (do let __x ← bundleReadFileOpt entries bundleDir kpkFileBytes; _) = _; rw [hkpkR, opt_bind_some]
  change (do let __x ← splitSigned kpkFile; _) = _; rw [hkpkS, opt_bind_some]
  change (do let opkBytes ← bundleReadFileOpt entries bundleDir opkFileBytes; _) = _; rw [hopkR, opt_bind_some]
  cases opkFile.isEmpty
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    cases splitId opkFile with
    | none => rfl
    | some p =>
      rcases p with ⟨opkId, opkKeyRaw⟩; dsimp only [opt_bind_some]
      cases (PublicKey.deserialize opkKeyRaw).toOption <;> rfl
  · rfl

theorem readBundleData_step {entries : FsPath → Option FsEntry} {bundleDir idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile : List (BitVec 8)}
    {rDev : BitVec 8} {ik : IdentityKey} {regId spkId kpkId : BitVec 32} {optId : Option (BitVec 32)} {optPk : Option PublicKey}
    (hidR : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs) (hidD : decodeIdentityKey idBs = .ok ik)
    (hregR : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs) (hregD : readU32LE regBs = some regId)
    (hspkR : bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile) (hspkS : splitSigned spkFile = some (spkId, spkKeyRaw, spkSig))
    (hkpkR : bundleReadFileOpt entries bundleDir kpkFileBytes = some kpkFile) (hkpkS : splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig))
    (hopkR : bundleReadFileOpt entries bundleDir opkFileBytes = some opkFile)
    (hopkE : (if opkFile.isEmpty then some (none, none) else do let (opkId, opkKeyRaw) ← splitId opkFile; let opkPk ← (PublicKey.deserialize opkKeyRaw).toOption; some (some opkId, some opkPk)) = some (optId, optPk)) :
    readBundleData? entries bundleDir rDev = (do
      let spkPk ← (PublicKey.deserialize spkKeyRaw).toOption
      let kpkRaw ← (kemPublicKeyDecode kpkKeyRaw).toOption
      some { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk, signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig, kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig, identityKey := ik }) := by
  rw [readBundleData_pre_opk hidR hidD hregR hregD hspkR hspkS hkpkR hkpkS hopkR, hopkE, opt_bind_some]

abbrev StageBPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (ctx abortEnv : SepProp) (m : MallocngIface onExit pl)
    (pan : Bool) (rb6 : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr : BitVec 64)
    (lCap bCap rCap sCap kCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName lName spkFile spkKeyRaw kpkFile kpkKeyRaw input tape : List (BitVec 8)) (rDev : BitVec 8) (ik : IdentityKey) (regId spkId : BitVec 32)
    (optId : Option (BitVec 32)) (optPk : Option PublicKey) (st : StoresState) (pa6 sa6 remCap : Nat) : SepProp :=
  ctx ∗ CodeAtomLoaded cliRunSub23f4Atom (shiftAtomPl pl cliRunAtom.id cliRunSub23f4Atom.id 0x23f4) ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb6 ∗ StackBelow spF remCap ∗
  ptsToUninit spF 4 ∗ OpkHold spF optId optPk ∗ ptsToUninit (spF + 0x0f0#64) 32 ∗ ptsToUninit (spF + 0x110#64) 8 ∗ ptsToUninit (spF + 0x118#64) 4 ∗
  ptsToUninit (spF + 0x120#64) 8 ∗ ptsToU64 (spF + 0x128#64) .full kPtr ∗ ptsToU64 (spF + 0x130#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
  ptsToU64 (spF + 0x138#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗ ptsToU64 (spF + 0x140#64) .full (kPtr + 4#64) ∗ ptsToU64 (spF + 0x148#64) .full 64#64 ∗
  ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (spF + 0x158#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
  ptsToUninit (spF + 0x160#64) 4 ∗ ptsToU32 (spF + 0x164#64) .full regId ∗ ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗
  ptsToU64 (spF + 0x178#64) .full (sPtr + 4#64) ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
  ptsToU64 (spF + 0x188#64) .full (spkId.zeroExtend 64) ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
  ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
  ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
  ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
  ptsToUninit (spF + 0x1e8#64) 8 ∗ ptsToUninit (spF + 0x1f0#64) 1 ∗ ptsToUninit (spF + 0x1f8#64) 4 ∗ ptsToUninit (spF + 0x1fc#64) 2 ∗ ptsToUninit (spF + 0x200#64) 7 ∗
  ptsToUninit (spF + 0x208#64) 24 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
  ptsToUninit (spF + 0x300#64) 6 ∗ ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x380#64) 7 ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗
  ptsToUninit (spF + 0x500#64) 296 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ InitGapRest spF ∗
  ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗ ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
  RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗
  StoresOwn pl m.Block storesPtr .full st ∗ ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗
  CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa6 sa6 ∗ (if pan then abortEnv else emp)

abbrev StageCPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (ctx abortEnv : SepProp) (m : MallocngIface onExit pl)
    (pan : Bool) (rb7 : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr : BitVec 64)
    (lCap bCap rCap sCap kCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName lName spkSig kpkKeyRaw kpkSig kpkRaw input tape : List (BitVec 8)) (rDev : BitVec 8) (ik : IdentityKey) (spkPk : PublicKey)
    (regId spkId opkIdWord e0 e4 pw9 : BitVec 32) (ph13 : BitVec 16) (pq15 pq23 : BitVec 64) (pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb31 : BitVec 8)
    (st : StoresState) (pa7 sa7 remCap : Nat) : SepProp :=
  ctx ∗ CodeAtomLoaded cliRunSub2740Atom (shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740) ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb7 ∗ StackBelow spF remCap ∗
  ptsToUninit spF 4 ∗ ptsToU32 (spF + 0x0e0#64) .full e0 ∗ ptsToU32 (spF + 0x0e4#64) .full e4 ∗ ptsToU64 (spF + 0x0e8#64) .full pq15 ∗
  ptsToU64 (spF + 0x0f0#64) .full (BitVec.zeroExtend 64 ((word64OfBytesLE spkPk.bytes.toList 8).truncate 32)) ∗
  ptsToU64 (spF + 0x0f8#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗ ptsToU64 (spF + 0x100#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
  ptsToU64 (spF + 0x108#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗ ptsToU64 (spF + 0x110#64) .full spkSigPtr ∗ ptsToUninit (spF + 0x118#64) 4 ∗
  ptsToU32 (spF + 0x11c#64) .full opkIdWord ∗ ptsToU64 (spF + 0x120#64) .full 64#64 ∗ ptsToU64 (spF + 0x128#64) .full kPtr ∗
  ptsToU64 (spF + 0x130#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗ ptsToU64 (spF + 0x138#64) .full kpkSigPtr ∗
  ptsToU64 (spF + 0x140#64) .full (BitVec.ofNat 64 kpkRaw.length) ∗ ptsToU64 (spF + 0x148#64) .full 64#64 ∗ ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗
  ptsToU64 (spF + 0x158#64) .full 64#64 ∗ ptsToUninit (spF + 0x160#64) 4 ∗ ptsToU32 (spF + 0x164#64) .full regId ∗ ptsToU64 (spF + 0x168#64) .full sPtr ∗
  ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 0x178#64) .full kpkBoxPtr ∗
  ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToU64 (spF + 0x188#64) .full (spkId.zeroExtend 64) ∗
  ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗
  ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
  ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
  ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
  ptsToUninit (spF + 0x1e8#64) 8 ∗ ptsToUninit (spF + 0x1f0#64) 1 ∗ ptsToUninit (spF + 0x1f8#64) 4 ∗ ptsToUninit (spF + 0x1fc#64) 2 ∗ ptsToUninit (spF + 0x200#64) 7 ∗
  ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 9 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
  ptsToU32 (spF + 0x300#64) .full pw9 ∗ ptsToU16 (spF + 0x304#64) .full ph13 ∗ ptsToU64 (spF + 0x320#64) .full pq23 ∗ ptsToU8 (spF + 0x328#64) .full pb31 ∗
  ptsToUninit (spF + 0x329#64) 23 ∗ ptsTo (spF + 0x380#64) .full [pb0, pb1, pb2, pb3, pb4, pb5, pb6] ∗ ptsToUninit (spF + 0x3b8#64) 7 ∗ ptsToUninit (spF + 0x3d8#64) 6 ∗
  ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x500#64) 296 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ InitGapRest spF ∗
  RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
  ptsTo spkSigPtr .full spkSig ∗ VecU8Tail m.Block 64 spkSigPtr .full spkSig ∗ ptsTo kpkSigPtr .full kpkSig ∗ VecU8Tail m.Block 64 kpkSigPtr .full kpkSig ∗
  ptsTo kpkBoxPtr .full kpkRaw ∗ m.Block kpkBoxPtr kpkRaw.length ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
  RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ ptsToUninit callPtr 56 ∗
  ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa7 sa7 ∗ (if pan then abortEnv else emp)

set_option maxHeartbeats 400000 in
theorem run_init_1318_to_24ec_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortEnv abortPre Q : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (ops : CliProtocolModelOps) (ext : CliExtProtocol onExit pl ctx m F K ops abortPre)
    (pan : Bool) (rb0 rb5 : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr oPtr : BitVec 64)
    (lCap bCap rCap sCap kCap oCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile input tape : List (BitVec 8))
    (rDev : BitVec 8) (ik : IdentityKey) (regId spkId kpkId : BitVec 32) (st : StoresState) (pa5 sa5 physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb63 : bCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63) (hs_le : spkFile.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hs_ne : sPtr ≠ 0#64) (hs_bnd : sPtr.toNat + sCap ≤ 2 ^ 64)
    (hk_le : kpkFile.length ≤ kCap) (hk63 : kCap < 2 ^ 63) (hk_ne : kPtr ≠ 0#64) (hk_bnd : kPtr.toNat + kCap ≤ 2 ^ 64)
    (ho_le : opkFile.length ≤ oCap) (ho63 : oCap < 2 ^ 63) (ho_ne : oPtr ≠ 0#64) (ho_bnd : oPtr.toNat + oCap ≤ 2 ^ 64)
    (hstack : 128 + m.mallocStackNeed + m.freeStackNeed ≤ remCap) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs) (hidDec : decodeIdentityKey idBs = .ok ik)
    (hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs) (hru_ok : readU32LE regBs = some regId)
    (hspkRead : bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile) (hspkSplit : splitSigned spkFile = some (spkId, spkKeyRaw, spkSig))
    (hkpkRead : bundleReadFileOpt entries bundleDir kpkFileBytes = some kpkFile) (hkpkSplit : splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig))
    (hopkRead : bundleReadFileOpt entries bundleDir opkFileBytes = some opkFile)
    (hpa_in : mallocPhysCost 14 ≤ pa5) (hsa_in : mallocSlotsCost 14 ≤ sa5) (hpa_fl : physFloor ≤ pa5 - mallocPhysCost 14) (hsa_fl : slotsFloor ≤ sa5 - mallocSlotsCost 14)
    (hsp : rb5.sp = spF) (hx1 : rb5.x1 = BitVec.ofNat 64 oCap) (hx14 : rb5.x14 = oPtr) (hx19 : rb5.x19 = storesPtr) (hx20 : rb5.x20 = sretPtr)
    (hx21 : rb5.x21 = BitVec.ofNat 64 lCap) (hx22 : rb5.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16) (hx23 : rb5.x23 = kpkId.zeroExtend 64)
    (hx24 : rb5.x24 = 64#64) (hx25 : rb5.x25 = BitVec.ofNat 64 opkFile.length) (hx26 : rb5.x26 = kPtr) (hx27 : rb5.x27 = BitVec.ofNat 64 spkKeyRaw.length) (hsimd : RunSimdSaved rb0 rb5)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (optId : Option (BitVec 32)) (optPk : Option PublicKey) (pa6 sa6 : Nat) (rb6 : MachineRegs),
      (if opkFile.isEmpty then some (none, none) else do let (opkId, opkKeyRaw) ← splitId opkFile; let opkPk ← (PublicKey.deserialize opkKeyRaw).toOption; some (some opkId, some opkPk)) = some (optId, optPk) →
      optId.isSome = !opkFile.isEmpty → optPk.isSome = !opkFile.isEmpty → pa5 - mallocPhysCost 14 ≤ pa6 → sa5 - mallocSlotsCost 14 ≤ sa6 →
      rb6.sp = spF → rb6.x19 = storesPtr → rb6.x20 = sretPtr → rb6.x21 = BitVec.ofNat 64 lCap → rb6.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 →
      rb6.x23 = kpkId.zeroExtend 64 → rb6.x24 = spF + 0x380#64 → rb6.x25 = BitVec.ofNat 64 opkFile.length → rb6.x27 = BitVec.ofNat 64 spkKeyRaw.length → rb6.x28 = 64#64 → RunSimdSaved rb0 rb6 →
      Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub23f4Atom.id 0x23f4).atomAddr cliRunSub23f4Atom.id + 0x0f8#64)
        (StageBPre ctx abortEnv m pan rb6 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr lCap bCap rCap sCap kCap qTail dqIn dqFs dqTape entries rName lName spkFile spkKeyRaw kpkFile kpkKeyRaw input tape rDev ik regId spkId optId optPk st pa6 sa6 remCap)
        (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q)) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1318#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb5 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x130#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗ ptsToU64 (spF + 0x138#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
        ptsToU64 (spF + 0x140#64) .full (kPtr + 4#64) ∗ ptsToU64 (spF + 0x148#64) .full 64#64 ∗ ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (spF + 0x158#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗ ptsToUninit (spF + 0x160#64) 4 ∗ ptsToU32 (spF + 0x164#64) .full regId ∗
        ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 0x178#64) .full (sPtr + 4#64) ∗
        ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗ ptsToU64 (spF + 0x188#64) .full (spkId.zeroExtend 64) ∗
        ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
        ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsTo oPtr .full opkFile ∗ VecU8Tail m.Block oCap oPtr .full opkFile ∗ ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
        ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q := by
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have v13 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub1318Atom.id) (startOff := 0x1318) hpl.hrm.no_veneers
  have v020 := v13 cliRunSub1318Atom.id 0x020; have v044 := v13 cliRunSub1318Atom.id 0x044
  have v0f4 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub23f4Atom.id) (startOff := 0x23f4) hpl.hrm.no_veneers cliRunSub23f4Atom.id 0x0f4
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hstk_split : 96 + m.mallocStackNeed.max (32 + m.freeStackNeed) ≤ remCap := by clear * - hstack; dsimp only [Nat.max]; omega
  unfold ReachesAt; dsimp only [InitBundlePass]; sep_rw [carve_init_gap spF]; dsimp only [InitGapMidCarved]
  have hrb5 : rb5 = { rb5 with sp := spF, x1 := BitVec.ofNat 64 oCap, x14 := oPtr, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x22 := word64OfBytesLE ik.publicKey.bytes.toList 16, x23 := kpkId.zeroExtend 64, x24 := 64#64, x25 := BitVec.ofNat 64 opkFile.length, x26 := kPtr, x27 := BitVec.ofNat 64 spkKeyRaw.length } := by
    cases rb5; dsimp only at *; rw [hsp, hx1, hx14, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27]
  rw [hrb5]; refine reaches_enter_cliRunSub cliRunSub1318Atom 0x1318 0x000 cliRunSub1318Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x00c
  rcases opkFile with _ | ⟨b0, rest⟩
  · dsimp only [List.length_nil, BitVec.ofNat_eq_ofNat]; sym_branch hcbzX25
    refine reaches_exit_cliRunSub_bv cliRunSub1318Atom 0x1318 0x10dc#64 0x23f4#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
    have hp120 := (ptsToU64_pair_eq (spF + 0x120#64) oPtr kPtr).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp120; sep_rw [Entails.of_eq hp120]
    refine reaches_vecTail_to_raw m.Block oCap oPtr [] ho_le ho_ne ho_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_enter_cliRunSub cliRunSub23f4Atom 0x23f4 0x000 cliRunSub23f4Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x0e8; sym_branch hcbzO
    · have ho0 : oCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzO; subst ho0; rw [rawHeapBuf_zero, emp_sepConj]
      refine reaches_forget_u64 (spF + 0x120#64) oPtr (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rb6
      exact Reaches.mono_pre (by dsimp only [StageBPre, OpkHold]; sep_cancel) (hok none none pa5 sa5 rb6 rfl rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
    · have ho_nz : oCap ≠ 0 := fun h0 => by subst h0; simp at hcbzO
      refine reaches_raw_ne_zero m.Block oPtr ho_nz (by sep_frame; exact Entails.rfl) fun _ => ?_; sym_steps to 0x0f4
      sym_call (liftRunSymOk cliRunSub23f4Atom 0x23f4 (dealloc_no_refund_in_runtime_ctx m oPtr oCap pa5 sa5 hpl_d hrt hm)); have hcsD := ‹CalleeSavedPreserved _ _›
      refine reaches_forget_u64 (spF + 0x120#64) oPtr (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rb6
      exact Reaches.mono_pre (by dsimp only [StageBPre, OpkHold]; sep_cancel) (hok none none pa5 sa5 rb6 rfl rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcsD hsimd))
  · set opkNe := b0 :: rest
    have hopk_pos : 0 < opkNe.length := by simp [opkNe]
    have ho_ne_le : opkNe.length ≤ oCap := ho_le
    have hopk63 : opkNe.length < 2 ^ 63 := by omega
    have ho_len_bnd : oPtr.toNat + opkNe.length ≤ 2 ^ 64 := by omega
    have hopk_ne0 : BitVec.ofNat 64 opkNe.length ≠ 0#64 := by clear * - hopk_pos hopk63; bv_omega
    sym_branch hcbzX25
    · exfalso; exact hopk_ne0 (beq_iff_eq.mp hcbzX25)
    · have hp120 := (ptsToU64_pair_eq (spF + 0x120#64) oPtr kPtr).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp120; sep_rw [Entails.of_eq hp120]; sym_steps to 0x020
      sym_call (liftRunAtomOk cliRunSub1318Atom 0x1318 (split_id_atom_ok m (spF + 0x4d0#64) oPtr .full opkNe pa5 sa5 hpl.parse hpl_d (cliAllLoadedCtx_to_parse hctx) hctx_d hrt hm))
      have hcs1 := ‹CalleeSavedPreserved _ _›; have hsimd1 := runSimdSaved_step hcs1 hsimd
      cases hsplit : splitId opkNe with
      | none =>
        have hpan0 : pan = false := hb_panic (by rw [readBundleData_pre_opk hidRead hidDec hregRead hru_ok hspkRead hspkSplit hkpkRead hkpkSplit hopkRead]; simp only [show opkNe.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hsplit, opt_bind_none])
        dsimp only [SplitIdResultOwn]; rw [hsplit]; dsimp only; sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d0#64)]
        sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hw0_ne, _⟩; sep_rw [Entails.of_eq (ptsToU64_eq_u32_pair (spF + 0x4d8#64) .full w1)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hw0_add2 : w0 + 2#64 ≠ 0#64 := by dsimp [resultOkNeg2Word] at hw0_ne; clear * - hw0_ne; bv_omega
        sym_steps to 0x034; sym_branch hok_br
        · refine reaches_exit_cliRunSub_bv cliRunSub1318Atom 0x1318 0x1108#64 0x2420#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (spF + 0x158#64) (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64_2 (spF + 0x188#64) (spkId.zeroExtend 64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (spF + 0x1a8#64) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_enter_cliRunSub cliRunSub23f4Atom 0x23f4 0x02c cliRunSub23f4Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x068; sym_step; refine reaches_exit_cliRunSub_bv cliRunSub23f4Atom 0x23f4 0x06b4#64 0x2aa8#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
          sep_rw [Entails.of_eq (ptsToU64_eq_u32_pair (spF + 0x4d8#64) .full w1).symm]; refine reaches_forget_u64_6 (spF + 0x4d0#64) w0 w1 w2 w3 w4 w5 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          have hp188 := (ptsToU64_pair_eq (spF + 0x188#64) w3 (w2 >>> 56)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp188; sep_rw [Entails.of_eq hp188]
          refine reaches_forget_u64_2 (spF + 0x130#64) (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) (BitVec.ofNat 64 kpkKeyRaw.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64_2 (spF + 0x140#64) (kPtr + 4#64) 64#64 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 (spF + 0x164#64) regId (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x160#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64_2 (spF + 0x178#64) (sPtr + 4#64) (word64OfBytesLE ik.publicKey.bytes.toList 0) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_vecTail_to_raw m.Block oCap oPtr opkNe ho_le ho_ne ho_bnd (by sep_frame; exact Entails.rfl) ?_; refine reaches_vecTail_to_raw m.Block kCap kPtr kpkFile hk_le hk_ne hk_bnd (by sep_frame; exact Entails.rfl) ?_; refine reaches_vecTail_to_raw m.Block sCap sPtr spkFile hs_le hs_ne hs_bnd (by sep_frame; exact Entails.rfl) ?_
          dsimp only [Nat.reduceAdd]; have hunsplit_m := unsplit_init_gap_mid spF; dsimp only [InitGapMidCarved] at hunsplit_m; sep_rw [hunsplit_m]; sym_bind_regs rbE
          exact finish_mono (by dsimp only [InitGapMidLHS, Nat.reduceAdd, ptsToU64, ptsToU32]; sep_cancel) (herr hpan0)
            (reaches_finish_2aa8 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr oPtr kPtr sPtr rPtr lPtr bPtr oCap kCap sCap rCap lCap bCap qTail (w1.truncate 32) w3 (w2 >>> 56) (BitVec.zeroExtend 64 ((w1 >>> 32).truncate 32)) w0 w1 w2 w3 w4 w5 dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor (pa5 - mallocPhysCost 14) (sa5 - mallocSlotsCost 14) remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free ho63 hk63 hs63 hr63 hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl rfl rfl rfl rfl ⟨rfl, tr32_ze64_w32 ((w1 >>> 32).truncate 32), rfl, rfl, rfl, lsr_ze64_w8_tr24 w3, MainRunInit2.mov_lsr32_w_tr24 w3, rfl, rfl⟩ hsimd1)
        · exfalso; exact hw0_add2 (bne_eq_false_iff_eq.mp hok_br)
      | some idRest =>
        rcases idRest with ⟨opkId, opkKeyRaw⟩; rcases splitId_eq hsplit with ⟨hopk_cat, hopk_t4, hopk_sum⟩
        have hopk_sp : ptsTo oPtr .full opkNe = (ptsTo oPtr .full (opkNe.take 4) ∗ ptsTo (oPtr + 4#64) .full opkKeyRaw) := by conv_lhs => rw [hopk_cat]; rw [ptsTo_append (addr := oPtr) (by omega), hopk_t4]; rfl
        dsimp only [SplitIdResultOwn]; rw [hsplit]; dsimp only; sym_open_inv as ⟨padI4, tailI16, _, hpadI4, htailI16⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x034; sym_branch _herr_br; sym_steps to 0x044
        refine reaches_forget_u64 (spF + 0x4d0#64) resultOkNeg2Word (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x4d8#64) opkId (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (spF + 0x4dc#64) 4 (by sep_frame; exact Entails.rfl) hpadI4 ?_
        refine reaches_forget_u64_2 (spF + 0x4e0#64) (oPtr + 4#64) (BitVec.ofNat 64 opkKeyRaw.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (spF + 0x4f0#64) 16 (by sep_frame; exact Entails.rfl) htailI16 ?_
        refine reaches_merge_uninit (spF + 0x4d8#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        rw [ptsToUninit_add (addr := spF + 0x4f0#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; refine reaches_merge_uninit (spF + 0x4d0#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sep_rw [Entails.of_eq hopk_sp]
        have hpure_pk : opkKeyRaw.length < 2 ^ 63 ∧ (spF + 0x4d0#64).toNat + 40 ≤ 2 ^ 64 ∧ (oPtr + 4#64).toNat + opkKeyRaw.length ≤ 2 ^ 64 :=
          ⟨by omega, by omega, if h0 : opkKeyRaw.length = 0 then by rw [h0, Nat.add_zero]; exact Nat.le_of_lt (oPtr + 4#64).isLt else by rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]; omega⟩
        sym_call (liftRunSymOk cliRunSub1318Atom 0x1318 (ext.public_key_deserialize_ok (spF + 0x4d0#64) (oPtr + 4#64) .full opkKeyRaw))
        have hcs2 := ‹CalleeSavedPreserved _ _›; have hsimd2 := runSimdSaved_step hcs2 hsimd1; sep_rw [Entails.of_eq hopk_sp.symm]
        cases hopkDes : PublicKey.deserialize opkKeyRaw with
        | error err =>
          have hpan0 : pan = false := hb_panic (by rw [readBundleData_pre_opk hidRead hidDec hregRead hru_ok hspkRead hspkSplit hkpkRead hkpkSplit hopkRead]; simp only [show opkNe.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [hsplit, opt_bind_some]; change (do let opkPk ← (PublicKey.deserialize opkKeyRaw).toOption; _) >>= _ = none; rw [hopkDes]; rfl)
          have hjoin_2a8c : ∀ (tag : Nat) (rbJ : MachineRegs), isSpeCopyTag tag = true → rbJ.sp = spF → rbJ.x19 = storesPtr → rbJ.x20 = sretPtr → rbJ.x21 = BitVec.ofNat 64 lCap → RunSimdSaved rb0 rbJ →
              Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr cliRunSub2740Atom.id + 0x34c#64)
                (ctx ∗ CodeAtomLoaded cliRunSub2740Atom (shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740) ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbJ ∗ StackBelow spF remCap ∗
                  ptsToU64 (spF + 0x110#64) .full (BitVec.ofNat 64 oCap) ∗ ptsToUninit (spF + 0x118#64) 4 ∗ ptsToUninit (spF + 0x11c#64) 4 ∗ ptsToU64 (spF + 0x120#64) .full oPtr ∗ ptsToU64 (spF + 0x128#64) .full kPtr ∗
                  ptsToUninit (spF + 0x130#64) 0x20 ∗ ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (spF + 0x158#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsToUninit (spF + 0x160#64) 8 ∗
                  ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToUninit (spF + 0x178#64) 16 ∗ ptsToUninit (spF + 0x188#64) 8 ∗ ptsToUninit (spF + 0x190#64) 8 ∗
                  ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗ ptsToUninit (spF + 0x1b0#64) 8 ∗
                  ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗
                  CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ InitGapMidCarved spF ∗
                  RawHeapBuf m.Block oCap oPtr ∗ RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
                  RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
                  CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap (pa5 - mallocPhysCost 14) (sa5 - mallocSlotsCost 14) ∗ (if pan then abortEnv else emp))
                (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
            intro tag rbJ hcopy hspJ hx19J hx20J hx21J hsimdJ
            have hrbJ : rbJ = { rbJ with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap } := by cases rbJ; dsimp only at *; rw [hspJ, hx19J, hx20J, hx21J]
            rw [hrbJ]; sym_steps to 0x368; refine reaches_exit_cliRunSub_bv cliRunSub2740Atom 0x2740 0x368#64 0x2aa8#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
            sep_rw [unsplit_init_gap_mid spF]; sym_bind_regs rbE
            have hpack := pack_spe_copy_detached6 m.Block hcopy (copyW1 (rbE.x8.truncate 32) rbE.x10) (copyW2 rbE.x27 rbE.x8) (copyW3 rbE.x8 rbE.x23 rbE.x24 rbE.x28) rbE.x22 (word64OfBytesLE ik.publicKey.bytes.toList 8)
            refine Reaches.mono_pre (Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hpack)) ?_
            exact finish_mono (by dsimp only [rbE, InitGapMidLHS, Nat.reduceAdd, ptsToU64, ptsToU32]; simp only [tr32_ze64_w32]; sep_cancel) (herr hpan0)
              (reaches_finish_2aa8 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr oPtr kPtr sPtr rPtr lPtr bPtr oCap kCap sCap rCap lCap bCap qTail (rbE.x8.truncate 32) rbE.x8 rbE.x8 rbE.x10 (speTagBaseWord + BitVec.ofNat 64 tag) (copyW1 (rbE.x8.truncate 32) rbE.x10) (copyW2 rbE.x27 rbE.x8) (copyW3 rbE.x8 rbE.x23 rbE.x24 rbE.x28) rbE.x22 (word64OfBytesLE ik.publicKey.bytes.toList 8) dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor (pa5 - mallocPhysCost 14) (sa5 - mallocSlotsCost 14) remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free ho63 hk63 hs63 hr63 hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl rfl rfl rfl rfl (sroa2aa8_copy rbE (rbE.x8.truncate 32) rbE.x8 rbE.x8 rbE.x10) hsimdJ)
          refine reaches_vecTail_to_raw m.Block oCap oPtr opkNe ho_le ho_ne ho_bnd (by sep_frame; exact Entails.rfl) ?_; refine reaches_vecTail_to_raw m.Block kCap kPtr kpkFile hk_le hk_ne hk_bnd (by sep_frame; exact Entails.rfl) ?_; refine reaches_vecTail_to_raw m.Block sCap sPtr spkFile hs_le hs_ne hs_bnd (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 (spF + 0x11c#64) opkId (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64_2 (spF + 0x130#64) (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) (BitVec.ofNat 64 kpkKeyRaw.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64_2 (spF + 0x140#64) (kPtr + 4#64) 64#64 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (spF + 0x158#64) (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) (by try simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x164#64) regId (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x160#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64_2 (spF + 0x178#64) (sPtr + 4#64) (word64OfBytesLE ik.publicKey.bytes.toList 0) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x188#64) (spkId.zeroExtend 64) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (spF + 0x190#64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          cases err with
          | noKeyTypeIdentifier =>
            dsimp only [CurvePubKeyResultOwn]; sym_open_inv as ⟨pad7, tail24, _, hpad7, htail24⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            dsimp only [ptsToU64, leBytes64]; sym_steps to 0x068; sym_step
            refine reaches_exit_cliRunSub_bv cliRunSub1318Atom 0x1318 0x1770#64 0x2a88#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_forget_curve_noType (spF + 0x4d0#64) hpad7 htail24 (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_enter_cliRunSub cliRunSub2740Atom 0x2740 0x348 cliRunSub2740Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_step; sym_bind_regs rbJ
            exact Reaches.mono_pre (by dsimp only [InitGapMidCarved, ptsToU64, speTagBaseWord, Nat.reduceAdd]; simp only [BitVec.reduceAdd]; sep_cancel) (hjoin_2a8c 7 rbJ (by decide) rfl rfl rfl rfl hsimd2)
          | badKeyType t =>
            dsimp only [CurvePubKeyResultOwn]; sym_open_inv as ⟨pad7, tail30, _, hpad7, htail30⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_rw [Entails.of_eq (ptsTo_append (addr := spF + 0x4d8#64) (dq := .full) (bs1 := [1#8]) (bs2 := [t]) (by simp))]; simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
            sym_steps to 0x060; sym_step; refine reaches_exit_cliRunSub_bv cliRunSub1318Atom 0x1318 0x1748#64 0x2a60#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_enter_cliRunSub cliRunSub2740Atom 0x2740 0x320 cliRunSub2740Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x334; sym_step
            refine reaches_forget_curve_badType (spF + 0x4d0#64) t hpad7 htail30 (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbJ
            exact Reaches.mono_pre (by dsimp only [InitGapMidCarved, ptsToU64, speTagBaseWord, Nat.reduceAdd]; simp only [BitVec.reduceAdd]; sep_cancel) (hjoin_2a8c 8 rbJ (by decide) rfl rfl rfl rfl hsimd2)
          | badKeyLength n =>
            dsimp only [CurvePubKeyResultOwn]; sym_open_inv as ⟨pad7, tail16, _, hpad7, htail16⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            dsimp only [ptsToU64]; sep_rw [Entails.of_eq (ptsTo_append (addr := spF + 0x4d8#64) (dq := .full) (bs1 := [2#8]) (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (by simp))]
            simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x05c; sym_step
            refine reaches_exit_cliRunSub_bv cliRunSub1318Atom 0x1318 0x1390#64 0x26a8#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_enter_cliRunSub cliRunSub23f4Atom 0x23f4 0x2b4 cliRunSub23f4Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x2d4; sym_step
            refine reaches_exit_cliRunSub_bv cliRunSub23f4Atom 0x23f4 0x698#64 0x2a8c#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_forget_curve_badLen (spF + 0x4d0#64) n hpad7 htail16 (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_enter_cliRunSub cliRunSub2740Atom 0x2740 0x34c cliRunSub2740Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbJ
            exact Reaches.mono_pre (by dsimp only [InitGapMidCarved, ptsToU64, speTagBaseWord, Nat.reduceAdd]; simp only [BitVec.reduceAdd]; sep_cancel) (hjoin_2a8c 9 rbJ (by decide) rfl rfl rfl rfl hsimd2)
          | _ => dsimp only [CurvePubKeyResultOwn]; exact Reaches.assert_pure (φ := False) (by sep_cancel) False.elim
        | ok opkPk =>
          dsimp only [CurvePubKeyResultOwn, PublicKeyAt]; sym_open_inv as ⟨pad7, _, hpad7⟩
          rcases pk32_decomp (bs := opkPk.bytes.toList) (by simp) with ⟨pb0, pb1, pb2, pb3, pb4, pb5, pb6, pb7, pb8, pw9, ph13, pq15, pq23, pb31, hpk_eq⟩
          rw [hpk_eq]; sep_rw [Entails.of_eq (ptsTo_pk32_split (spF + 0x4d1#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pw9 ph13 pq15 pq23 pb31)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sym_steps to 0x050; sym_step; refine reaches_exit_cliRunSub_bv cliRunSub1318Atom 0x1318 0x1178#64 0x2490#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_enter_cliRunSub cliRunSub23f4Atom 0x23f4 0x09c cliRunSub23f4Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
          rw [ptsToUninit_add (addr := spF + 0x3b8#64) (m := 4) (n := 3) (by decide), ptsToUninit_add (addr := spF + 0x3d8#64) (m := 4) (n := 2) (by decide), ptsToUninit_add (addr := spF + 0x0e0#64) (m := 8) (n := 8) (by decide), ptsToUninit_add (addr := spF + 0x220#64) (m := 8) (n := 1) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_rw [Entails.of_eq (ptsTo7_hi (spF + 0x4d1#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0a8
          sep_rw [Entails.of_eq (ptsTo7_hi (spF + 0x4d1#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]; sep_rw [Entails.of_eq (ptsTo7_lo (spF + 0x4d1#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0c4
          refine reaches_prep_overlap7_fwd (spF + 0x3b8#64) pb0 pb1 pb2 pb3 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; sym_steps to 0x0e8
          sep_rw [Entails.of_eq (ptsTo7_hi (spF + 0x3b8#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]
          have he0 : ptsTo (spF + 0x0e0#64) .full (leBytes32 (pb8.zeroExtend 32) ++ leBytes32 (pb7.zeroExtend 32)) = (ptsToU32 (spF + 0x0e0#64) .full (pb8.zeroExtend 32) ∗ ptsToU32 (spF + 0x0e4#64) .full (pb7.zeroExtend 32)) := by
            simpa [ptsToU32, BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_append (addr := spF + 0x0e0#64) (dq := .full) (bs1 := leBytes32 (pb8.zeroExtend 32)) (bs2 := leBytes32 (pb7.zeroExtend 32)) (by simp)
          sep_rw [Entails.of_eq he0]; sep_rw [Entails.of_eq (ptsTo7_lo (spF + 0x4d1#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]; sep_rw [Entails.of_eq (ptsTo_pk32_split (spF + 0x4d1#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pw9 ph13 pq15 pq23 pb31).symm]
          refine reaches_forget_ptsTo (spF + 0x4d0#64) 1 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (spF + 0x4d1#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (spF + 0x4f1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
          refine reaches_merge_uninit (spF + 0x4d0#64) 1 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 33 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (spF + 0x110#64) (BitVec.ofNat 64 oCap) (by sep_frame; exact Entails.rfl) ?_; refine reaches_vecTail_to_raw m.Block oCap oPtr opkNe ho_le ho_ne ho_bnd (by sep_frame; exact Entails.rfl) ?_
          sym_branch hcbzO
          · exfalso; have ho0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzO; omega
          · have ho_nz : oCap ≠ 0 := by omega
            refine reaches_raw_ne_zero m.Block oPtr ho_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
            sym_steps to 0x0f4; sym_call (liftRunSymOk cliRunSub23f4Atom 0x23f4 (dealloc_no_refund_in_runtime_ctx m oPtr oCap (pa5 - mallocPhysCost 14) (sa5 - mallocSlotsCost 14) hpl_d hrt hm)); have hcs3 := ‹CalleeSavedPreserved _ _›
            refine reaches_forget_u64 (spF + 0x120#64) oPtr (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rb6
            have hpack_hold : (ptsToU32 (spF + 0x0e0#64) .full (pb8.zeroExtend 32) ∗ ptsToU32 (spF + 0x0e4#64) .full (pb7.zeroExtend 32) ∗ ptsToU64 (spF + 0x0e8#64) .full pq15 ∗ ptsToU32 (spF + 0x11c#64) .full opkId ∗ ptsToU64 (spF + 0x220#64) .full pq23 ∗ ptsToU8 (spF + 0x228#64) .full pb31 ∗ ptsTo (spF + 0x3b8#64) .full [pb0, pb1, pb2, pb3, pb4, pb5, pb6] ∗ ptsToU32 (spF + 0x3d8#64) .full pw9 ∗ ptsToU16 (spF + 0x3dc#64) .full ph13) ⊢ OpkHold spF (some opkId) (some opkPk) := by
              unfold OpkHold
              refine Entails.trans ?_ (sepExists_intro _ pb0); refine Entails.trans ?_ (sepExists_intro _ pb1); refine Entails.trans ?_ (sepExists_intro _ pb2); refine Entails.trans ?_ (sepExists_intro _ pb3)
              refine Entails.trans ?_ (sepExists_intro _ pb4); refine Entails.trans ?_ (sepExists_intro _ pb5); refine Entails.trans ?_ (sepExists_intro _ pb6); refine Entails.trans ?_ (sepExists_intro _ pb7)
              refine Entails.trans ?_ (sepExists_intro _ pb8); refine Entails.trans ?_ (sepExists_intro _ pw9); refine Entails.trans ?_ (sepExists_intro _ ph13); refine Entails.trans ?_ (sepExists_intro _ pq15)
              refine Entails.trans ?_ (sepExists_intro _ pq23); refine Entails.trans ?_ (sepExists_intro _ pb31); exact pure_sepConj_intro_left hpk_eq (by sep_cancel)
            have hopk_eval : (if opkNe.isEmpty then some (none, none) else do let (opkId, opkKeyRaw) ← splitId opkNe; let opkPk ← (PublicKey.deserialize opkKeyRaw).toOption; some (some opkId, some opkPk)) = some (some opkId, some opkPk) := by
              rw [show opkNe.isEmpty = false from rfl]; dsimp only; rw [hsplit, opt_bind_some]; dsimp only; rw [hopkDes, except_ok_toOpt, opt_bind_some]; rfl
            simp only [tr8_ze64_b8, tr16_ze64_h16, Nat.reduceAdd]
            exact Reaches.mono_pre (by dsimp only [StageBPre, Nat.reduceAdd, ptsToU8, ptsToU16, ptsToU32, ptsToU64] at hpack_hold ⊢; simp only [BitVec.add_assoc]; sep_rw [hpack_hold]; sep_cancel)
              (hok (some opkId) (some opkPk) (pa5 - mallocPhysCost 14) (sa5 - mallocSlotsCost 14) rb6 hopk_eval rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs3 hsimd2))

end LibsignalBinary.Proofs.Cli.MainRunInit5

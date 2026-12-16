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
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit5 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit4

/-!
# `libsignal_cli::run` `Call::Init` Stage B & Unified `+0x0654..+0x2744` Composition (`Cli.MainRunInit`)

Proves `signed-pre-key` + `kyber-pre-key` deserialization/signature allocation (`run_init_24ec_to_2584_at`,
`run_init_2584_to_2744_at`) and composes `MainRunInit1..5` into `run_init_to_2744_at` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent CalleeSavedPreserved Dfrac AbiCallOk Entails Reaches ReachesAt MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add fdCredit fsEntries emp_sepConj sepConj_mono_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey IdentityKey ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word speTagBaseWord isSpeCopyTag RustBoxSliceOwn PublicKeyAt ResultNeg2Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData CliAddressOwn StoresState CliCallOwn StoresOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (CurvePubKeyResultOwn decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_storesDrop cliRunAtom)
open LibsignalBinary.Proofs.Cli.ParseDefs (readU32LE splitId splitSigned kemPublicKeyDecode)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cliTryAllocateInFreshSpec_frameX16 cliTryAllocateInFreshSpec_frameX30 cli_try_allocate_in_fresh_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresDefs (regIdFileBytes)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_no_veneers)
open LibsignalBinary.Proofs.Cli.MainRunDefs (idKeyFileBytes spkFileBytes kpkFileBytes opkFileBytes bundleReadFileOpt readBundleData? BundleAllValidRead kemPublicKeyDeserializeSpec_frameX16 kemPublicKeyDeserializeSpec_frameX30 CliMainRunLeafDeps VecU8Tail speOwn_to_any)
open LibsignalBinary.Proofs.Cli.MainRunReloc (speAnyOwn_detach6)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (reaches_mat_uninit ptsToU64_pair_eq readSlice_leBytes64_pair splitIdSpec_frameX16 splitIdSpec_frameX30)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step RawHeapBuf reaches_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (sp_off_props hrm_to_memcpy reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 reaches_forget_u64_3 pack_spe_copy_detached6 liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsToU64_eq_u32_pair ptsTo_32_to_4u64 splitSigned_eq le128_w128_le128 InitBundlePass InitErrPost reaches_forget_u64_6 reaches_finish_2adc)
open LibsignalBinary.Proofs.Cli.MainRunInit3 (INIT_READ5_PHYS INIT_READ5_SLOTS w64_pair_0 w64_pair_8)
open LibsignalBinary.Proofs.Cli.MainRunInit4 (opt_bind_some opt_bind_none except_ok_toOpt run_init_to_1318_at)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (cliRunSub23f4Atom cliRunSub23f4Atom_ok cliRunSub2740Atom cliRunSub2740Atom_ok reaches_exit_cliRunSub_bv finish_mono copyW1 copyW2 copyW3 sroa2adc_copy kemPublicKeyDecode_len tr8_ze64_b8 tr16_ze64_h16 tr32_ze64_w32 tr8_ze64_ze32_b8 lsr_ze64_w8_tr24 ptsTo7_lo ptsTo7_hi reaches_prep_overlap7_fwd InitGapRest InitGapMidCarved unsplit_init_gap_full OpkHold reaches_forget_opkHold reaches_forget_curve_noType reaches_forget_curve_badType reaches_forget_curve_badLen ptsTo_signed_split vec64_tail readBundleData_step StageBPre StageCPre run_init_1318_to_24ec_at)
attribute [local irreducible] CliHwStorageInv

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 splitIdSpec_frameX16 splitIdSpec_frameX30 publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30 cliTryAllocateInFreshSpec_frameX16 cliTryAllocateInFreshSpec_frameX30 kemPublicKeyDeserializeSpec_frameX16 kemPublicKeyDeserializeSpec_frameX30 dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30 readSlice_leBytes64_pair le128_w128_le128 w64_pair_0 w64_pair_8 tr8_ze64_b8 tr16_ze64_h16 tr32_ze64_w32 tr8_ze64_ze32_b8

private abbrev StageB2Pre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (ctx abortEnv : SepProp) (m : MallocngIface onExit pl)
    (pan : Bool) (rbM1 : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr : BitVec 64)
    (lCap bCap rCap sCap kCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName lName spkKeyRaw spkSig kpkFile kpkKeyRaw input tape : List (BitVec 8)) (rDev : BitVec 8) (ik : IdentityKey) (spkPk : PublicKey)
    (regId spkId : BitVec 32) (optId : Option (BitVec 32)) (optPk : Option PublicKey) (st : StoresState) (paM saM remCap : Nat) : SepProp :=
  ctx ∗ CodeAtomLoaded cliRunSub23f4Atom (shiftAtomPl pl cliRunAtom.id cliRunSub23f4Atom.id 0x23f4) ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbM1 ∗ StackBelow spF remCap ∗
  ptsToUninit spF 4 ∗ OpkHold spF optId optPk ∗
  ptsToU64 (spF + 0x0f0#64) .full (BitVec.zeroExtend 64 ((word64OfBytesLE spkPk.bytes.toList 8).truncate 32)) ∗
  ptsToU64 (spF + 0x0f8#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗ ptsToU64 (spF + 0x100#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
  ptsToU64 (spF + 0x108#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗ ptsToUninit (spF + 0x110#64) 8 ∗ ptsToUninit (spF + 0x118#64) 4 ∗
  ptsToU64 (spF + 0x120#64) .full 64#64 ∗ ptsToU64 (spF + 0x128#64) .full kPtr ∗ ptsToU64 (spF + 0x130#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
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
  ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗ RawHeapBuf m.Block sCap sPtr ∗
  ptsTo spkSigPtr .full spkSig ∗ m.Block spkSigPtr 64 ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
  RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
  CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paM saM ∗ (if pan then abortEnv else emp)

set_option maxHeartbeats 400000 in
private theorem run_init_24ec_to_2584_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortEnv abortPre Q : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (ops : CliProtocolModelOps) (ext : CliExtProtocol onExit pl ctx m F K ops abortPre)
    (pan : Bool) (rb0 rb6 : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr : BitVec 64) (lCap bCap rCap sCap kCap : Nat)
    (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile input tape : List (BitVec 8))
    (rDev : BitVec 8) (ik : IdentityKey) (regId spkId kpkId : BitVec 32) (optId : Option (BitVec 32)) (optPk : Option PublicKey)
    (st : StoresState) (pa6 sa6 physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb63 : bCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63) (hs_le : spkFile.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hs_ne : sPtr ≠ 0#64) (hs_bnd : sPtr.toNat + sCap ≤ 2 ^ 64)
    (hk_le : kpkFile.length ≤ kCap) (hk63 : kCap < 2 ^ 63) (hk_ne : kPtr ≠ 0#64) (hk_bnd : kPtr.toNat + kCap ≤ 2 ^ 64)
    (hstack : 128 + m.mallocStackNeed + m.freeStackNeed ≤ remCap) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs) (hidDec : decodeIdentityKey idBs = .ok ik)
    (hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs) (hru_ok : readU32LE regBs = some regId)
    (hspkRead : bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile) (hspkSplit : splitSigned spkFile = some (spkId, spkKeyRaw, spkSig))
    (hkpkRead : bundleReadFileOpt entries bundleDir kpkFileBytes = some kpkFile) (hkpkSplit : splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig))
    (hopkRead : bundleReadFileOpt entries bundleDir opkFileBytes = some opkFile)
    (hopkEval : (if opkFile.isEmpty then some (none, none) else do let (opkId, opkKeyRaw) ← splitId opkFile; let opkPk ← (PublicKey.deserialize opkKeyRaw).toOption; some (some opkId, some opkPk)) = some (optId, optPk))
    (hpa_in : mallocPhysCost 64 ≤ pa6) (hsa_in : mallocSlotsCost 64 ≤ sa6) (hpa_fl : physFloor ≤ pa6) (hsa_fl : slotsFloor ≤ sa6)
    (hsp : rb6.sp = spF) (hx19 : rb6.x19 = storesPtr) (hx20 : rb6.x20 = sretPtr) (hx21 : rb6.x21 = BitVec.ofNat 64 lCap)
    (hx22 : rb6.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16) (hx23 : rb6.x23 = kpkId.zeroExtend 64) (hx24 : rb6.x24 = spF + 0x380#64)
    (hx25 : rb6.x25 = BitVec.ofNat 64 opkFile.length) (hx27 : rb6.x27 = BitVec.ofNat 64 spkKeyRaw.length) (hx28 : rb6.x28 = 64#64) (hsimd : RunSimdSaved rb0 rb6)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (spkPk : PublicKey) (spkSigPtr : BitVec 64) (rbM1 : MachineRegs),
      PublicKey.deserialize spkKeyRaw = .ok spkPk → spkSigPtr ≠ 0#64 → spkSigPtr.toNat + 64 ≤ 2 ^ 64 →
      rbM1.sp = spF → rbM1.x19 = storesPtr → rbM1.x20 = sretPtr → rbM1.x21 = BitVec.ofNat 64 lCap →
      rbM1.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 → rbM1.x23 = kpkId.zeroExtend 64 → rbM1.x24 = spF + 0x380#64 →
      rbM1.x25 = BitVec.ofNat 64 opkFile.length → rbM1.x26 = spkSigPtr →
      rbM1.x27 = BitVec.zeroExtend 64 ((word64OfBytesLE spkPk.bytes.toList 8 >>> 32).truncate 32) → rbM1.x28 = 64#64 → RunSimdSaved rb0 rbM1 →
      Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub23f4Atom.id 0x23f4).atomAddr cliRunSub23f4Atom.id + 0x190#64)
        (StageB2Pre ctx abortEnv m pan rbM1 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr lCap bCap rCap sCap kCap qTail dqIn dqFs dqTape entries rName lName spkKeyRaw spkSig kpkFile kpkKeyRaw input tape rDev ik spkPk regId spkId optId optPk st (pa6 - mallocPhysCost 64) (sa6 - mallocSlotsCost 64) remCap)
        (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q)) :
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub23f4Atom.id 0x23f4).atomAddr cliRunSub23f4Atom.id + 0x0f8#64)
      (StageBPre ctx abortEnv m pan rb6 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr lCap bCap rCap sCap kCap qTail dqIn dqFs dqTape entries rName lName spkFile spkKeyRaw kpkFile kpkKeyRaw input tape rDev ik regId spkId optId optPk st pa6 sa6 remCap)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  rcases splitSigned_eq hspkSplit with ⟨_, _, hspkSig64, hspkSum⟩
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx; have hctx_p := cliAllLoadedCtx_to_parse hctx
  have v23 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub23f4Atom.id) (startOff := 0x23f4) hpl.hrm.no_veneers
  have v104 := v23 cliRunSub23f4Atom.id 0x104; have v15c := v23 cliRunSub23f4Atom.id 0x15c; have v18c := v23 cliRunSub23f4Atom.id 0x18c
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hstk_split : 96 + m.mallocStackNeed.max (32 + m.freeStackNeed) ≤ remCap := by clear * - hstack; dsimp only [Nat.max]; omega
  have hrb6 : rb6 = { rb6 with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x22 := word64OfBytesLE ik.publicKey.bytes.toList 16, x23 := kpkId.zeroExtend 64, x24 := spF + 0x380#64, x25 := BitVec.ofNat 64 opkFile.length, x27 := BitVec.ofNat 64 spkKeyRaw.length, x28 := 64#64 } := by
    cases rb6; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx27, hx28]
  dsimp only [StageBPre]; rw [hrb6]
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 40) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hs_sp := ptsTo_signed_split sPtr hspkSplit (by omega); sep_rw [Entails.of_eq hs_sp]; sym_steps to 0x104
  have hpure_spk : spkKeyRaw.length < 2 ^ 63 ∧ (spF + 0x4d0#64).toNat + 40 ≤ 2 ^ 64 ∧ (sPtr + 4#64).toNat + spkKeyRaw.length ≤ 2 ^ 64 := ⟨by omega, by omega, by rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]; omega⟩
  sym_call (liftRunSymOk cliRunSub23f4Atom 0x23f4 (ext.public_key_deserialize_ok (spF + 0x4d0#64) (sPtr + 4#64) .full spkKeyRaw))
  have hcsS := ‹CalleeSavedPreserved _ _›; have hsimdS := runSimdSaved_step hcsS hsimd
  cases hspkDes : PublicKey.deserialize spkKeyRaw with
  | error err =>
    have hpan0 : pan = false := hb_panic (by rw [readBundleData_step hidRead hidDec hregRead hru_ok hspkRead hspkSplit hkpkRead hkpkSplit hopkRead hopkEval, hspkDes]; rfl)
    sep_rw [Entails.of_eq hs_sp.symm]; refine reaches_forget_opkHold spF optId optPk (by sep_frame; exact Entails.rfl) ?_
    refine reaches_vecTail_to_raw m.Block kCap kPtr kpkFile hk_le hk_ne hk_bnd (by sep_frame; exact Entails.rfl) ?_; refine reaches_vecTail_to_raw m.Block sCap sPtr spkFile hs_le hs_ne hs_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_2 (spF + 0x130#64) (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) (BitVec.ofNat 64 kpkKeyRaw.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_2 (spF + 0x140#64) (kPtr + 4#64) 64#64 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x158#64) (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x164#64) regId (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x160#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_2 (spF + 0x178#64) (sPtr + 4#64) (word64OfBytesLE ik.publicKey.bytes.toList 0) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    rw [ptsToUninit_add (addr := spF + 0x178#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_u64 (spF + 0x190#64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x1a8#64) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hjoin_26f0 : ∀ (tag : Nat) (rbJ : MachineRegs), isSpeCopyTag tag = true → rbJ.sp = spF → rbJ.x12 = speTagBaseWord + BitVec.ofNat 64 tag → rbJ.x19 = storesPtr → rbJ.x20 = sretPtr → rbJ.x21 = BitVec.ofNat 64 lCap → RunSimdSaved rb0 rbJ →
        Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub23f4Atom.id 0x23f4).atomAddr cliRunSub23f4Atom.id + 0x2fc#64)
          (ctx ∗ CodeAtomLoaded cliRunSub23f4Atom (shiftAtomPl pl cliRunAtom.id cliRunSub23f4Atom.id 0x23f4) ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbJ ∗ StackBelow spF remCap ∗
            ptsToUninit (spF + 0x110#64) 8 ∗ ptsToUninit (spF + 0x118#64) 4 ∗ ptsToUninit (spF + 0x11c#64) 4 ∗ ptsToUninit (spF + 0x120#64) 8 ∗ ptsToU64 (spF + 0x128#64) .full kPtr ∗
            ptsToUninit (spF + 0x130#64) 32 ∗ ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗ ptsToUninit (spF + 0x158#64) 16 ∗ ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗
            ptsToUninit (spF + 0x178#64) 8 ∗ ptsToUninit (spF + 0x180#64) 8 ∗ ptsToU64 (spF + 0x188#64) .full (spkId.zeroExtend 64) ∗ ptsToUninit (spF + 0x190#64) 8 ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToUninit (spF + 0x1a8#64) 16 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
            ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗
            ptsToUninit (spF + 0x23b0#64) 48 ∗ InitGapMidCarved spF ∗ RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
            RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa6 sa6 ∗ (if pan then abortEnv else emp))
          (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
      intro tag rbJ hcopy hspJ hx12J hx19J hx20J hx21J hsimdJ
      have hrbJ : rbJ = { rbJ with sp := spF, x12 := speTagBaseWord + BitVec.ofNat 64 tag, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap } := by cases rbJ; dsimp only at *; rw [hspJ, hx12J, hx19J, hx20J, hx21J]
      rw [hrbJ]; sym_steps to 0x314; sym_step; refine reaches_exit_cliRunSub_bv cliRunSub23f4Atom 0x23f4 0x6e8#64 0x2adc#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x128#64) kPtr (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x120#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x150#64) (BitVec.ofNat 64 kCap) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 40 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      dsimp only [Nat.reduceAdd]; sep_rw [unsplit_init_gap_full spF]; sym_bind_regs rbE
      have hpack := pack_spe_copy_detached6 m.Block hcopy (copyW1 (rbE.x10.truncate 32) rbE.x23) (copyW2 rbE.x27 rbE.x16) (copyW3 rbJ.x8 rbE.x15 rbE.x14 rbE.x28) rbE.x11 rbE.x13
      refine Reaches.mono_pre (Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hpack)) ?_
      have hx12E : rbE.x12 = speTagBaseWord + BitVec.ofNat 64 tag := rfl
      rw [← hx12E]
      exact finish_mono (by dsimp only [InitBundlePass, Nat.reduceAdd, ptsToU64]; sep_cancel) (herr hpan0)
        (reaches_finish_2adc (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr kPtr sPtr rPtr lPtr bPtr kCap sCap rCap lCap bCap qTail rbJ.x8 rbE.x12 (copyW1 (rbE.x10.truncate 32) rbE.x23) (copyW2 rbE.x27 rbE.x16) (copyW3 rbJ.x8 rbE.x15 rbE.x14 rbE.x28) rbE.x11 rbE.x13 dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor pa6 sa6 remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hk63 hs63 hr63 hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl rfl rfl rfl rfl rfl rfl (sroa2adc_copy rbE rbJ.x8) hsimdJ)
    refine reaches_merge_uninit (spF + 0x130#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x158#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    cases err with
    | noKeyTypeIdentifier =>
      dsimp only [CurvePubKeyResultOwn]; sym_open_inv as ⟨pad7, tail24, _, hpad7, htail24⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      dsimp only [ptsToU64, leBytes64]; sym_steps to 0x124; sym_step
      refine reaches_forget_curve_noType (spF + 0x4d0#64) hpad7 htail24 (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbJ
      exact Reaches.mono_pre (by dsimp only [InitGapMidCarved, ptsToU64, Nat.reduceAdd]; sep_cancel) (hjoin_26f0 7 rbJ (by decide) rfl rfl rfl rfl rfl hsimdS)
    | badKeyType t =>
      dsimp only [CurvePubKeyResultOwn]; sym_open_inv as ⟨pad7, tail30, _, hpad7, htail30⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq (ptsTo_append (addr := spF + 0x4d8#64) (dq := .full) (bs1 := [1#8]) (bs2 := [t]) (by simp))]; simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x2e8; sym_step
      refine reaches_forget_curve_badType (spF + 0x4d0#64) t hpad7 htail30 (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbJ
      exact Reaches.mono_pre (by dsimp only [InitGapMidCarved, ptsToU64, Nat.reduceAdd]; sep_cancel) (hjoin_26f0 8 rbJ (by decide) rfl rfl rfl rfl rfl hsimdS)
    | badKeyLength n =>
      dsimp only [CurvePubKeyResultOwn]; sym_open_inv as ⟨pad7, tail16, _, hpad7, htail16⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      dsimp only [ptsToU64]; sep_rw [Entails.of_eq (ptsTo_append (addr := spF + 0x4d8#64) (dq := .full) (bs1 := [2#8]) (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (by simp))]
      simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x25c; sym_step
      refine reaches_forget_curve_badLen (spF + 0x4d0#64) n hpad7 htail16 (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbJ
      exact Reaches.mono_pre (by dsimp only [InitGapMidCarved, ptsToU64, Nat.reduceAdd]; sep_cancel) (hjoin_26f0 9 rbJ (by decide) rfl rfl rfl rfl rfl hsimdS)
    | _ => dsimp only [CurvePubKeyResultOwn]; exact Reaches.assert_pure (φ := False) (by sep_cancel) False.elim
  | ok spkPk =>
    dsimp only [CurvePubKeyResultOwn, PublicKeyAt]; sym_open_inv as ⟨padS7, _, hpadS7⟩
    sep_rw [Entails.of_eq (ptsTo_32_to_4u64 (spF + 0x4d1#64) (by simp : spkPk.bytes.toList.length = 32))]
    sep_rw [Entails.of_eq (ptsToU64_eq_u32_pair ((spF + 0x4d1#64) + 8#64) .full (word64OfBytesLE spkPk.bytes.toList 8))]
    rw [ptsToUninit_add (addr := spF + 0x0f0#64) (m := 8) (n := 24) (by decide), ptsToUninit_add (addr := (spF + 0x0f0#64) + 8#64) (m := 8) (n := 16) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x15c
    have hp100 := (ptsToU64_pair_eq (spF + 0x100#64) (word64OfBytesLE spkPk.bytes.toList 16) (word64OfBytesLE spkPk.bytes.toList 0)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp100; sep_rw [Entails.of_eq hp100]
    sep_rw [Entails.of_eq (ptsToU64_eq_u32_pair (spF + 0x4d9#64) .full (word64OfBytesLE spkPk.bytes.toList 8)).symm]
    have h4d9 : (spF + 0x4d1#64) + 8#64 = spF + 0x4d9#64 := by bv_omega
    have h4e1 : (spF + 0x4d1#64) + 16#64 = spF + 0x4e1#64 := by bv_omega
    have h4e9 : (spF + 0x4d1#64) + 24#64 = spF + 0x4e9#64 := by bv_omega
    have hpk_re := (ptsTo_32_to_4u64 (spF + 0x4d1#64) (by simp : spkPk.bytes.toList.length = 32)).symm
    rw [h4d9, h4e1, h4e9] at hpk_re; sep_rw [Entails.of_eq hpk_re]
    refine reaches_forget_ptsTo (spF + 0x4d0#64) 1 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (spF + 0x4d1#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (spF + 0x4f1#64) 7 (by sep_frame; exact Entails.rfl) hpadS7 ?_
    refine reaches_merge_uninit (spF + 0x4d0#64) 1 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 33 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 24) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpure_a1 : (spF + 0x4d0#64).toNat + 24 ≤ 2 ^ 64 ∧ (64 : Nat) < 2 ^ 63 ∧ (1 : Nat) < 2 ^ 63 ∧ ((1 : Nat) = 1 ∨ 1 = 2 ∨ 1 = 4 ∨ 1 = 8 ∨ 1 = 16) ∧ 1 ≤ 1 * 64 ∧ 1 ≤ 1 * 64 ∧ 1 * 64 ≤ MAX_MALLOC_REQ ∧ mallocPhysCost (1 * 64) ≤ pa6 ∧ mallocSlotsCost (1 * 64) ≤ sa6 :=
      ⟨by omega, by decide, by decide, Or.inl rfl, by decide, by decide, by decide, by change mallocPhysCost 64 ≤ pa6; omega, by change mallocSlotsCost 64 ≤ sa6; omega⟩
    sym_call (liftRunAtomOk cliRunSub23f4Atom 0x23f4 (cli_try_allocate_in_fresh_atom_ok m (spF + 0x4d0#64) 64 1 1 pa6 sa6 hpl.parse hctx_p hrt hm))
    have hcsA1 := ‹CalleeSavedPreserved _ _›; have hsimdA1 := runSimdSaved_step hcsA1 hsimdS
    sym_open_inv as ⟨spkSigPtr, hspk_ne, _, _, hspk_bnd⟩
    sym_steps to 0x170; sym_branch hoom1
    sym_steps to 0x17c; sym_branch hz64
    sym_steps to 0x18c
    refine reaches_forget_u64_3 (spF + 0x4d0#64) 0#64 64#64 spkSigPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hpure_mc1 : spkSig.length = (64#64 : BitVec 64).toNat ∧ spkSigPtr.toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧ (sPtr + (4#64 + BitVec.ofNat 64 spkKeyRaw.length)).toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
      rw [show (64#64 : BitVec 64).toNat = 64 from rfl]; refine ⟨hspkSig64, by omega, ?_⟩
      rw [BitVec.toNat_add, BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    sym_call (liftRunSymOk cliRunSub23f4Atom 0x23f4 (AbiCallOk.mono_ctx (hrm_to_memcpy hctx) (memcpy_uninit_sym_ok .full spkSig hpl.hrm.sym_memcpy)))
    have hcsM1 := ‹CalleeSavedPreserved _ _›; have hsimdM1 := runSimdSaved_step hcsM1 hsimdA1
    sep_rw [Entails.of_eq hs_sp.symm]; refine reaches_vecTail_to_raw m.Block sCap sPtr spkFile hs_le hs_ne hs_bnd (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbM1
    exact Reaches.mono_pre (by dsimp only [StageB2Pre, Nat.one_mul, Nat.reduceAdd, ptsToU32, ptsToU64]; simp only [BitVec.add_assoc]; sep_cancel)
      (hok spkPk spkSigPtr rbM1 hspkDes hspk_ne (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdM1)

set_option maxHeartbeats 400000 in
private theorem run_init_2584_to_2744_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortEnv Q : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m) (pan : Bool) (rb0 rbM1 : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr : BitVec 64) (lCap bCap rCap sCap kCap : Nat)
    (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile input tape : List (BitVec 8))
    (rDev : BitVec 8) (ik : IdentityKey) (spkPk : PublicKey) (regId spkId kpkId : BitVec 32) (optId : Option (BitVec 32)) (optPk : Option PublicKey)
    (st : StoresState) (paM saM physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb63 : bCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63)
    (hk_le : kpkFile.length ≤ kCap) (hk63 : kCap < 2 ^ 63) (hk_ne : kPtr ≠ 0#64) (hk_bnd : kPtr.toNat + kCap ≤ 2 ^ 64) (ho63 : opkFile.length < 2 ^ 63)
    (hspk_ne : spkSigPtr ≠ 0#64) (_hspk_bnd : spkSigPtr.toNat + 64 ≤ 2 ^ 64) (hspkSig64 : spkSig.length = 64)
    (hstack : 128 + m.mallocStackNeed + m.freeStackNeed ≤ remCap) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs) (hidDec : decodeIdentityKey idBs = .ok ik)
    (hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs) (hru_ok : readU32LE regBs = some regId)
    (hspkRead : bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile) (hspkSplit : splitSigned spkFile = some (spkId, spkKeyRaw, spkSig))
    (hspkDes : PublicKey.deserialize spkKeyRaw = .ok spkPk)
    (hkpkRead : bundleReadFileOpt entries bundleDir kpkFileBytes = some kpkFile) (hkpkSplit : splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig))
    (hopkRead : bundleReadFileOpt entries bundleDir opkFileBytes = some opkFile)
    (hopkEval : (if opkFile.isEmpty then some (none, none) else do let (opkId, opkKeyRaw) ← splitId opkFile; let opkPk ← (PublicKey.deserialize opkKeyRaw).toOption; some (some opkId, some opkPk)) = some (optId, optPk))
    (hpa_in : mallocPhysCost 1568 + mallocPhysCost 64 ≤ paM) (hsa_in : mallocSlotsCost 1568 + mallocSlotsCost 64 ≤ saM)
    (hpa_fl : physFloor ≤ paM - (mallocPhysCost 1568 + mallocPhysCost 64)) (hsa_fl : slotsFloor ≤ saM - (mallocSlotsCost 1568 + mallocSlotsCost 64))
    (hsp : rbM1.sp = spF) (hx19 : rbM1.x19 = storesPtr) (hx20 : rbM1.x20 = sretPtr) (hx21 : rbM1.x21 = BitVec.ofNat 64 lCap)
    (hx22 : rbM1.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16) (hx23 : rbM1.x23 = kpkId.zeroExtend 64) (hx24 : rbM1.x24 = spF + 0x380#64)
    (hx25 : rbM1.x25 = BitVec.ofNat 64 opkFile.length) (hx26 : rbM1.x26 = spkSigPtr)
    (hx27 : rbM1.x27 = BitVec.zeroExtend 64 ((word64OfBytesLE spkPk.bytes.toList 8 >>> 32).truncate 32)) (hx28 : rbM1.x28 = 64#64) (hsimdM1 : RunSimdSaved rb0 rbM1)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (kpkRaw : List (BitVec 8)) (kpkSigPtr kpkBoxPtr : BitVec 64)
      (opkIdWord e0 e4 pw9 : BitVec 32) (ph13 : BitVec 16) (pq15 pq23 : BitVec 64) (pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pb31 : BitVec 8) (rb7 : MachineRegs),
      kemPublicKeyDecode kpkKeyRaw = .ok kpkRaw → kpkRaw.length = 1568 →
      kpkSigPtr ≠ 0#64 → kpkSigPtr.toNat + 64 ≤ 2 ^ 64 → kpkBoxPtr ≠ 0#64 → kpkBoxPtr.toNat + kpkRaw.length ≤ 2 ^ 64 →
      e0.truncate 8 = pb8 → e4.truncate 8 = pb7 → (∀ id, optId = some id → opkIdWord = id) →
      (∀ pk, optPk = some pk → [pb0, pb1, pb2, pb3, pb4, pb5, pb6] ++ [pb7] ++ [pb8] ++ leBytes32 pw9 ++ leBytes16 ph13 ++ leBytes64 pq15 ++ leBytes64 pq23 ++ [pb31] = pk.bytes.toList) →
      rb7.sp = spF → rb7.x19 = storesPtr → rb7.x20 = sretPtr → rb7.x21 = BitVec.ofNat 64 lCap → rb7.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 →
      rb7.x23 = kpkId.zeroExtend 64 → rb7.x24 = spF + 0x380#64 → rb7.x25 = (if optPk.isSome then 1#64 else 0#64) → rb7.x26 = (if optId.isSome then 1#64 else 0#64) →
      rb7.x27 = BitVec.zeroExtend 64 ((word64OfBytesLE spkPk.bytes.toList 8 >>> 32).truncate 32) → rb7.x28 = 64#64 → RunSimdSaved rb0 rbM1 → RunSimdSaved rb0 rb7 →
      Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr cliRunSub2740Atom.id + 0x004#64)
        (StageCPre ctx abortEnv m pan rb7 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr lCap bCap rCap sCap kCap qTail dqIn dqFs dqTape entries rName lName spkSig kpkKeyRaw kpkSig kpkRaw input tape rDev ik spkPk regId spkId opkIdWord e0 e4 pw9 ph13 pq15 pq23 pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb31 st (paM - (mallocPhysCost 1568 + mallocPhysCost 64)) (saM - (mallocSlotsCost 1568 + mallocSlotsCost 64)) remCap)
        (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q)) :
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub23f4Atom.id 0x23f4).atomAddr cliRunSub23f4Atom.id + 0x190#64)
      (StageB2Pre ctx abortEnv m pan rbM1 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr lCap bCap rCap sCap kCap qTail dqIn dqFs dqTape entries rName lName spkKeyRaw spkSig kpkFile kpkKeyRaw input tape rDev ik spkPk regId spkId optId optPk st paM saM remCap)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  rcases splitSigned_eq hkpkSplit with ⟨_, _, hkpkSig64, hkpkSum⟩
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx; have hctx_p := cliAllLoadedCtx_to_parse hctx
  have v23 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub23f4Atom.id) (startOff := 0x23f4) hpl.hrm.no_veneers
  have v19c := v23 cliRunSub23f4Atom.id 0x19c; have v1d0 := v23 cliRunSub23f4Atom.id 0x1d0; have v1fc := v23 cliRunSub23f4Atom.id 0x1fc; have v2a8 := v23 cliRunSub23f4Atom.id 0x2a8
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hstk_split : 96 + m.mallocStackNeed.max (32 + m.freeStackNeed) ≤ remCap := by clear * - hstack; dsimp only [Nat.max]; omega
  have hrbM1 : rbM1 = { rbM1 with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x22 := word64OfBytesLE ik.publicKey.bytes.toList 16, x23 := kpkId.zeroExtend 64, x24 := spF + 0x380#64, x25 := BitVec.ofNat 64 opkFile.length, x26 := spkSigPtr, x27 := BitVec.zeroExtend 64 ((word64OfBytesLE spkPk.bytes.toList 8 >>> 32).truncate 32), x28 := 64#64 } := by
    cases rbM1; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28]
  dsimp only [StageB2Pre]; rw [hrbM1]; simp only [BitVec.add_assoc]
  have hp138 := ptsToU64_pair_eq (spF + 0x138#64) (BitVec.ofNat 64 kpkKeyRaw.length) (kPtr + 4#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp138; sep_rw [Entails.of_eq hp138]
  sym_steps to 0x19c; sep_rw [Entails.of_eq hp138.symm]
  have hk_sp := ptsTo_signed_split kPtr hkpkSplit (by omega); sep_rw [Entails.of_eq hk_sp]
  have hpure_kem : kpkKeyRaw.length < 2 ^ 63 ∧ (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64 ∧ (kPtr + 4#64).toNat + kpkKeyRaw.length ≤ 2 ^ 64 ∧ mallocPhysCost 1568 ≤ paM ∧ mallocSlotsCost 1568 ≤ saM :=
    ⟨by omega, h4d0_bnd, by rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]; omega, by omega, by omega⟩
  sym_call (liftRunAtomOk cliRunSub23f4Atom 0x23f4 (deps.kem_pub_deserialize_ok (spF + 0x4d0#64) (kPtr + 4#64) .full kpkKeyRaw paM saM))
  have hcsK := ‹CalleeSavedPreserved _ _›; have hsimdK := runSimdSaved_step hcsK hsimdM1
  cases hkpkDes : kemPublicKeyDecode kpkKeyRaw with
  | error err =>
    have hpan0 : pan = false := hb_panic (by rw [readBundleData_step hidRead hidDec hregRead hru_ok hspkRead hspkSplit hkpkRead hkpkSplit hopkRead hopkEval, hspkDes, except_ok_toOpt, opt_bind_some, hkpkDes]; rfl)
    dsimp only [ResultNeg2Own]; sep_rw [speOwn_to_any m.Block (spF + 0x4d0#64) .full err]; sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d0#64)]
    sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hw0_ne, _⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hw0_add2 : w0 + 2#64 ≠ 0#64 := by dsimp [resultOkNeg2Word] at hw0_ne; clear * - hw0_ne; bv_omega
    sep_rw [Entails.of_eq hk_sp.symm]; refine reaches_vecTail_to_raw m.Block kCap kPtr kpkFile hk_le hk_ne hk_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_opkHold spF optId optPk (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_3 (spF + 0x0f0#64) (BitVec.zeroExtend 64 ((word64OfBytesLE spkPk.bytes.toList 8).truncate 32)) (word64OfBytesLE spkPk.bytes.toList 24) (word64OfBytesLE spkPk.bytes.toList 16) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x108#64) (word64OfBytesLE spkPk.bytes.toList 0) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x0f0#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1bc; sym_branch hkem_ok
    · sym_steps to 0x290; sym_branch hz64
      refine reaches_forget_ptsTo spkSigPtr 64 (by sep_frame; exact Entails.rfl) hspkSig64 ?_
      sym_steps to 0x2a8; sym_bind_regs rbPreD
      sym_call (liftRunSymOk cliRunSub23f4Atom 0x23f4 (dealloc_no_refund_in_runtime_ctx m spkSigPtr 64 (paM - mallocPhysCost 1568) (saM - mallocSlotsCost 1568) hpl_d hrt hm))
      have hcsKD := ‹CalleeSavedPreserved rbPreD _›; have hsimdKD := runSimdSaved_step hcsKD hsimdK
      have hp150 := ptsToU64_pair_eq (spF + 0x150#64) (BitVec.ofNat 64 kCap) w0; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp150; sep_rw [Entails.of_eq hp150]
      sym_steps to 0x2b0; sym_step; sym_steps to 0x348; sym_step
      refine reaches_exit_cliRunSub_bv cliRunSub23f4Atom 0x23f4 0x6e8#64 0x2adc#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_6 (spF + 0x4d0#64) w0 w1 w2 w3 w4 w5 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x110#64) spkSigPtr (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64_2 (spF + 0x120#64) 64#64 kPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_2 (spF + 0x130#64) (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) (BitVec.ofNat 64 kpkKeyRaw.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_2 (spF + 0x140#64) w2 64#64 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (spF + 0x150#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      refine reaches_forget_u32 (spF + 0x164#64) regId (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x160#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x130#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 32 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 48 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_2 (spF + 0x178#64) w1 (word64OfBytesLE ik.publicKey.bytes.toList 0) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; rw [ptsToUninit_add (addr := spF + 0x178#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_u64 (spF + 0x190#64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x1a8#64) w5 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      dsimp only [Nat.reduceAdd]; have hunsplit_f := unsplit_init_gap_full spF; dsimp only [InitGapMidCarved] at hunsplit_f; sep_rw [hunsplit_f]; sym_bind_regs rbE
      exact finish_mono (by dsimp only [InitBundlePass, Nat.reduceAdd, ptsToU64]; sep_cancel) (herr hpan0)
        (reaches_finish_2adc (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr kPtr sPtr rPtr lPtr bPtr kCap sCap rCap lCap bCap qTail w3 w0 w1 w2 w3 w4 w5 dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor (paM - mallocPhysCost 1568) (saM - mallocSlotsCost 1568) remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hk63 hs63 hr63 hl_le hl63 hl_ne hl_bnd hb63 hpan0 (by omega) (by omega) rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, lsr_ze64_w8_tr24 w3, rfl, rfl, rfl, rfl⟩ hsimdKD)
    · exfalso; exact hw0_add2 (bne_eq_false_iff_eq.mp hkem_ok)
  | ok kpkRaw =>
    have hk1568 : kpkRaw.length = 1568 := kemPublicKeyDecode_len hkpkDes
    have hk_ne0 : kpkRaw.length ≠ 0 := by omega
    dsimp only [ResultNeg2Own]; sym_open_inv as ⟨padK24, _, _, hpadK24⟩
    dsimp only [RustBoxSliceOwn]; sym_open_inv as ⟨kpkBoxPtr, _, _, hkbox_ne, hkbox_bnd⟩
    simp only [hk_ne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x1bc; sym_branch _hkem_err; sym_steps to 0x1d0
    refine reaches_forget_u64_3 (spF + 0x4d0#64) resultOkNeg2Word kpkBoxPtr (BitVec.ofNat 64 kpkRaw.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x4e8#64) 24 (by sep_frame; exact Entails.rfl) hpadK24 ?_
    have hpure_a2 : (spF + 0x4d0#64).toNat + 24 ≤ 2 ^ 64 ∧ (64 : Nat) < 2 ^ 63 ∧ (1 : Nat) < 2 ^ 63 ∧ ((1 : Nat) = 1 ∨ 1 = 2 ∨ 1 = 4 ∨ 1 = 8 ∨ 1 = 16) ∧ 1 ≤ 1 * 64 ∧ 1 ≤ 1 * 64 ∧ 1 * 64 ≤ MAX_MALLOC_REQ ∧ mallocPhysCost (1 * 64) ≤ paM - mallocPhysCost 1568 ∧ mallocSlotsCost (1 * 64) ≤ saM - mallocSlotsCost 1568 :=
      ⟨by omega, by decide, by decide, Or.inl rfl, by decide, by decide, by decide, by change mallocPhysCost 64 ≤ _; omega, by change mallocSlotsCost 64 ≤ _; omega⟩
    sym_call (liftRunAtomOk cliRunSub23f4Atom 0x23f4 (cli_try_allocate_in_fresh_atom_ok m (spF + 0x4d0#64) 64 1 1 (paM - mallocPhysCost 1568) (saM - mallocSlotsCost 1568) hpl.parse hctx_p hrt hm))
    have hcsA2 := ‹CalleeSavedPreserved _ _›; have hsimdA2 := runSimdSaved_step hcsA2 hsimdK
    sym_open_inv as ⟨kpkSigPtr, hkpk_ne, _, _, hkpk_bnd⟩
    sym_steps to 0x1e4; sym_branch hoom2
    sym_steps to 0x1f0; sym_branch hz28
    have hp130 := ptsToU64_pair_eq (spF + 0x130#64) (kPtr + (4#64 + BitVec.ofNat 64 kpkKeyRaw.length)) kpkSigPtr; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp130; sep_rw [Entails.of_eq hp130]
    sym_steps to 0x1fc; sep_rw [Entails.of_eq hp130.symm]
    refine reaches_forget_u64_3 (spF + 0x4d0#64) 0#64 64#64 kpkSigPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hpure_mc2 : kpkSig.length = (64#64 : BitVec 64).toNat ∧ kpkSigPtr.toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧ (kPtr + (4#64 + BitVec.ofNat 64 kpkKeyRaw.length)).toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
      rw [show (64#64 : BitVec 64).toNat = 64 from rfl]; refine ⟨hkpkSig64, by omega, ?_⟩
      rw [BitVec.toNat_add, BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    sym_call (liftRunSymOk cliRunSub23f4Atom 0x23f4 (AbiCallOk.mono_ctx (hrm_to_memcpy hctx) (memcpy_uninit_sym_ok .full kpkSig hpl.hrm.sym_memcpy)))
    have hcsM2 := ‹CalleeSavedPreserved _ _›; have hsimdM2 := runSimdSaved_step hcsM2 hsimdA2
    sep_rw [Entails.of_eq hk_sp.symm]; refine reaches_vecTail_to_raw m.Block kCap kPtr kpkFile hk_le hk_ne hk_bnd (by sep_frame; exact Entails.rfl) ?_
    sep_rw [vec64_tail (block := m.Block) (ptr := spkSigPtr) hspkSig64]; sep_rw [vec64_tail (block := m.Block) (ptr := kpkSigPtr) hkpkSig64]
    have hpa_eq : paM - mallocPhysCost 1568 - mallocPhysCost (1 * 64) = paM - (mallocPhysCost 1568 + mallocPhysCost 64) := by change paM - mallocPhysCost 1568 - mallocPhysCost 64 = _; omega
    have hsa_eq : saM - mallocSlotsCost 1568 - mallocSlotsCost (1 * 64) = saM - (mallocSlotsCost 1568 + mallocSlotsCost 64) := by change saM - mallocSlotsCost 1568 - mallocSlotsCost 64 = _; omega
    rw [hpa_eq, hsa_eq]
    cases hopkNil : opkFile with
    | nil =>
      have hopt_nn : optId = none ∧ optPk = none := by rw [hopkNil] at hopkEval; dsimp at hopkEval; injection hopkEval with h; exact ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩
      rcases hopt_nn with ⟨rfl, rfl⟩; dsimp only [OpkHold, List.length_nil, BitVec.ofNat_eq_ofNat]; sym_branch hcbz25
      refine reaches_exit_cliRunSub_bv cliRunSub23f4Atom 0x23f4 0x34c#64 0x2740#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_enter_cliRunSub cliRunSub2740Atom 0x2740 0x000 cliRunSub2740Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_; sym_step
      rw [ptsToUninit_add (addr := spF + 0x0e0#64) (m := 4) (n := 12) (by decide), ptsToUninit_add (addr := (spF + 0x0e0#64) + 4#64) (m := 4) (n := 8) (by decide), ptsToUninit_add (addr := spF + 0x300#64) (m := 4) (n := 2) (by decide), ptsToUninit_add (addr := spF + 0x320#64) (m := 8) (n := 24) (by decide), ptsToUninit_add (addr := (spF + 0x320#64) + 8#64) (m := 1) (n := 23) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_mat_uninit (spF + 0x0e0#64) 4 (by sep_frame; exact Entails.rfl) fun bsE0 hE0 => ?_; refine reaches_mat_uninit (spF + 0x0e4#64) 4 (by sep_frame; exact Entails.rfl) fun bsE4 hE4 => ?_
      refine reaches_mat_uninit (spF + 0x0e8#64) 8 (by sep_frame; exact Entails.rfl) fun bsQ15 hQ15 => ?_; refine reaches_mat_uninit (spF + 0x11c#64) 4 (by sep_frame; exact Entails.rfl) fun bsId hId => ?_
      refine reaches_mat_uninit (spF + 0x300#64) 4 (by sep_frame; exact Entails.rfl) fun bsW9 hW9 => ?_; refine reaches_mat_uninit (spF + 0x304#64) 2 (by sep_frame; exact Entails.rfl) fun bsH13 hH13 => ?_
      refine reaches_mat_uninit (spF + 0x320#64) 8 (by sep_frame; exact Entails.rfl) fun bsQ23 hQ23 => ?_; refine reaches_mat_uninit (spF + 0x328#64) 1 (by sep_frame; exact Entails.rfl) fun bsB31 hB31 => ?_
      refine reaches_mat_uninit (spF + 0x380#64) 7 (by sep_frame; exact Entails.rfl) fun bs7 h7 => ?_
      rcases bsB31 with _ | ⟨pb31, _ | _⟩ <;> try (exfalso; simp at hB31; done)
      rcases bs7 with _ | ⟨pb0, _ | ⟨pb1, _ | ⟨pb2, _ | ⟨pb3, _ | ⟨pb4, _ | ⟨pb5, _ | ⟨pb6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h7; done)
      have r32 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 4) : ptsTo p .full bs = ptsToU32 p .full (word32OfBytesLE bs 0) := by dsimp only [ptsToU32]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega), List.drop_zero, List.take_of_length_le (by omega)]
      have r16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 2) : ptsTo p .full bs = ptsToU16 p .full (word16OfBytesLE bs 0) := by dsimp only [ptsToU16]; rw [AtomSep.Pure.leBytes16_word16OfBytesLE (xs := bs) (off := 0) (by omega), List.drop_zero, List.take_of_length_le (by omega)]
      have r64 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) : ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by dsimp only [ptsToU64]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega), List.drop_zero, List.take_of_length_le (by omega)]
      sep_rw [Entails.of_eq (r32 (spF + 0x0e0#64) bsE0 hE0)]; sep_rw [Entails.of_eq (r32 (spF + 0x0e4#64) bsE4 hE4)]; sep_rw [Entails.of_eq (r64 (spF + 0x0e8#64) bsQ15 hQ15)]; sep_rw [Entails.of_eq (r32 (spF + 0x11c#64) bsId hId)]
      sep_rw [Entails.of_eq (r32 (spF + 0x300#64) bsW9 hW9)]; sep_rw [Entails.of_eq (r16 (spF + 0x304#64) bsH13 hH13)]; sep_rw [Entails.of_eq (r64 (spF + 0x320#64) bsQ23 hQ23)]; sym_bind_regs rb7
      exact Reaches.mono_pre (by dsimp only [StageCPre, Nat.reduceAdd, ptsToU8, ptsToU16, ptsToU32, ptsToU64]; simp only [BitVec.add_assoc]; sep_cancel)
        (hok kpkRaw kpkSigPtr kpkBoxPtr (word32OfBytesLE bsId 0) (word32OfBytesLE bsE0 0) (word32OfBytesLE bsE4 0) (word32OfBytesLE bsW9 0) (word16OfBytesLE bsH13 0) (word64OfBytesLE bsQ15 0) (word64OfBytesLE bsQ23 0) pb0 pb1 pb2 pb3 pb4 pb5 pb6 ((word32OfBytesLE bsE4 0).truncate 8) ((word32OfBytesLE bsE0 0).truncate 8) pb31 rb7 hkpkDes hk1568 hkpk_ne (by omega) hkbox_ne hkbox_bnd rfl rfl nofun nofun rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdM1 hsimdM2)
    | cons b0 rest =>
      have hopt_ss : ∃ opkId opkPk, optId = some opkId ∧ optPk = some opkPk := by
        rw [hopkNil, show (b0 :: rest).isEmpty = false from rfl] at hopkEval; dsimp only at hopkEval
        cases hs' : splitId (b0 :: rest) <;> rw [hs'] at hopkEval
        · simp [opt_bind_none] at hopkEval
        · rename_i idRest; rcases idRest with ⟨id', raw'⟩; rw [opt_bind_some] at hopkEval; dsimp only at hopkEval
          cases hd' : (PublicKey.deserialize raw').toOption <;> rw [hd'] at hopkEval
          · simp [opt_bind_none] at hopkEval
          · rename_i pk'; rw [opt_bind_some] at hopkEval; injection hopkEval with h; exact ⟨id', pk', congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩
      rcases hopt_ss with ⟨opkId, opkPk, rfl, rfl⟩
      have hopk_ne0 : BitVec.ofNat 64 (b0 :: rest).length ≠ 0#64 := by
        have ho63' : (b0 :: rest).length < 2 ^ 63 := hopkNil ▸ ho63
        simp only [List.length_cons] at ho63' ⊢; clear * - ho63'; bv_omega
      sym_branch hcbz25
      · exfalso; exact hopk_ne0 (beq_iff_eq.mp hcbz25)
      · dsimp only [OpkHold]; sym_open_inv as ⟨pb0, pb1, pb2, pb3, pb4, pb5, pb6, pb7, pb8, pw9, ph13, pq15, pq23, pb31, hpk_eq⟩
        rw [ptsToUninit_add (addr := spF + 0x380#64) (m := 4) (n := 3) (by decide), ptsToUninit_add (addr := spF + 0x300#64) (m := 4) (n := 2) (by decide), ptsToUninit_add (addr := spF + 0x320#64) (m := 8) (n := 24) (by decide), ptsToUninit_add (addr := (spF + 0x320#64) + 8#64) (m := 1) (n := 23) (by decide)]
        sep_rw [Entails.of_eq (ptsTo7_lo (spF + 0x3b8#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x208
        sep_rw [Entails.of_eq (ptsTo7_lo (spF + 0x3b8#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]; sep_rw [Entails.of_eq (ptsTo7_hi (spF + 0x3b8#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps to 0x220; refine reaches_prep_overlap7_fwd (spF + 0x380#64) pb0 pb1 pb2 pb3 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x23c; sym_step
        sep_rw [Entails.of_eq (ptsTo7_hi (spF + 0x380#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]; sep_rw [Entails.of_eq (ptsTo7_hi (spF + 0x3b8#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]
        refine reaches_forget_ptsTo (spF + 0x3b8#64) 7 (by sep_frame; exact Entails.rfl) rfl ?_; dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64]
        refine reaches_forget_ptsTo (spF + 0x3d8#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (spF + 0x3dc#64) 2 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (spF + 0x3d8#64) 4 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (spF + 0x220#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (spF + 0x228#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (spF + 0x220#64) 8 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_exit_cliRunSub_bv cliRunSub23f4Atom 0x23f4 0x350#64 0x2744#64 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_enter_cliRunSub cliRunSub2740Atom 0x2740 0x004 cliRunSub2740Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rb7
        have he0_tr : (pb8.zeroExtend 32).truncate 8 = pb8 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
        have he4_tr : (pb7.zeroExtend 32).truncate 8 = pb7 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
        simp only [tr8_ze64_b8, tr16_ze64_h16, Nat.reduceAdd]
        exact Reaches.mono_pre (by dsimp only [StageCPre, Nat.reduceAdd, ptsToU8, ptsToU16, ptsToU32, ptsToU64]; simp only [BitVec.add_assoc]; sep_cancel)
          (hok kpkRaw kpkSigPtr kpkBoxPtr opkId (pb8.zeroExtend 32) (pb7.zeroExtend 32) pw9 ph13 pq15 pq23 pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pb31 rb7 hkpkDes hk1568 hkpk_ne (by omega) hkbox_ne hkbox_bnd he0_tr he4_tr (fun _ h => Option.some.inj h) (fun _ h => Option.some.inj h ▸ hpk_eq.symm) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdM1 hsimdM2)

set_option maxHeartbeats 400000 in
theorem run_init_to_2744_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortEnv abortPre Q : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (ops : CliProtocolModelOps) (ext : CliExtProtocol onExit pl ctx m F K ops abortPre)
    (deps : CliMainRunLeafDeps onExit pl ctx m) (pan : Bool) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64) (lCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry) (rName bundleDir lName input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (paCur saCur physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hstack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hbv : BundleAllValidRead entries bundleDir) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hpa_in : INIT_READ5_PHYS + (mallocPhysCost 14 + 2 * mallocPhysCost 64 + mallocPhysCost 1568) ≤ paCur)
    (hsa_in : INIT_READ5_SLOTS + (mallocSlotsCost 14 + 2 * mallocSlotsCost 64 + mallocSlotsCost 1568) ≤ saCur)
    (hpa_fl : physFloor ≤ paCur - INIT_READ5_PHYS - (mallocPhysCost 14 + 2 * mallocPhysCost 64 + mallocPhysCost 1568))
    (hsa_fl : slotsFloor ≤ saCur - INIT_READ5_SLOTS - (mallocSlotsCost 14 + 2 * mallocSlotsCost 64 + mallocSlotsCost 1568))
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx25 : rb.x25 = callPtr) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (bCap rCap sCap kCap : Nat) (bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr : BitVec 64)
      (b : PreKeyBundleData) (kpkKeyRaw : List (BitVec 8)) (opkIdWord e0 e4 pw9 : BitVec 32) (ph13 : BitVec 16) (pq15 pq23 : BitVec 64)
      (pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pb31 : BitVec 8) (pa7 sa7 : Nat) (rb7 : MachineRegs),
      readBundleData? entries bundleDir rDev = some b → b.deviceId = rDev → b.signedPreKeySig.length = 64 → b.kyberPreKeySig.length = 64 → b.kyberPreKeyPublicRaw.length = 1568 →
      bCap < 2 ^ 63 → rCap < 2 ^ 63 → 0 < sCap → sCap < 2 ^ 63 → 0 < kCap → kCap < 2 ^ 63 →
      spkSigPtr ≠ 0#64 → spkSigPtr.toNat + 64 ≤ 2 ^ 64 → kpkSigPtr ≠ 0#64 → kpkSigPtr.toNat + 64 ≤ 2 ^ 64 → kpkBoxPtr ≠ 0#64 → kpkBoxPtr.toNat + b.kyberPreKeyPublicRaw.length ≤ 2 ^ 64 →
      e0.truncate 8 = pb8 → e4.truncate 8 = pb7 → (∀ id, b.preKeyId = some id → opkIdWord = id) →
      (∀ pk, b.preKeyPublic = some pk → [pb0, pb1, pb2, pb3, pb4, pb5, pb6] ++ [pb7] ++ [pb8] ++ leBytes32 pw9 ++ leBytes16 ph13 ++ leBytes64 pq15 ++ leBytes64 pq23 ++ [pb31] = pk.bytes.toList) →
      paCur - INIT_READ5_PHYS - (mallocPhysCost 14 + 2 * mallocPhysCost 64 + mallocPhysCost 1568) ≤ pa7 →
      saCur - INIT_READ5_SLOTS - (mallocSlotsCost 14 + 2 * mallocSlotsCost 64 + mallocSlotsCost 1568) ≤ sa7 →
      rb7.sp = spF → rb7.x19 = storesPtr → rb7.x20 = sretPtr → rb7.x21 = BitVec.ofNat 64 lCap → rb7.x22 = word64OfBytesLE b.identityKey.publicKey.bytes.toList 16 →
      rb7.x23 = b.kyberPreKeyId.zeroExtend 64 → rb7.x24 = spF + 0x380#64 → rb7.x25 = (if b.preKeyPublic.isSome then 1#64 else 0#64) → rb7.x26 = (if b.preKeyId.isSome then 1#64 else 0#64) →
      rb7.x27 = BitVec.zeroExtend 64 ((word64OfBytesLE b.signedPreKeyPublic.bytes.toList 8 >>> 32).truncate 32) → rb7.x28 = 64#64 → RunSimdSaved rb0 rb7 →
      Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr cliRunSub2740Atom.id + 0x004#64)
        (StageCPre ctx abortEnv m pan rb7 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr lCap bCap rCap sCap kCap qTail dqIn dqFs dqTape entries rName lName b.signedPreKeySig kpkKeyRaw b.kyberPreKeySig b.kyberPreKeyPublicRaw input tape rDev b.identityKey b.signedPreKeyPublic b.registrationId b.signedPreKeyId opkIdWord e0 e4 pw9 ph13 pq15 pq23 pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb31 st pa7 sa7 remCap)
        (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q)) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0654#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗ StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur ∗ (if pan then abortEnv else emp)) Q := by
  refine run_init_to_1318_at m F K ops ext deps pan rb0 rb spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap qTail dqIn dqFs dqTape entries rName bundleDir lName input tape rDev st paCur saCur physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hstack hbv hb_panic (by omega) (by omega) (by omega) (by omega) hsp hx19 hx20 hx21 hx25 hx28 hsimd herr ?_
  intro bCap rCap sCap kCap oCap bPtr rPtr sPtr kPtr oPtr idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile ik regId spkId kpkId pa5 sa5 rb5 hidRead hidDec hregRead hru_ok hspkRead hspkSplit hkpkRead hkpkSplit hopkRead hb63 hr63 hs_le hs63 hs_ne hs_bnd hk_le hk63 hk_ne hk_bnd ho_le ho63 ho_ne ho_bnd hpa5 hsa5 hsp5 hx1_5 hx14_5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx25_5 hx26_5 hx27_5 hsimd5
  refine run_init_1318_to_24ec_at m F K ops ext pan rb0 rb5 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr oPtr lCap bCap rCap sCap kCap oCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile input tape rDev ik regId spkId kpkId st pa5 sa5 physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb63 hr63 hs_le hs63 hs_ne hs_bnd hk_le hk63 hk_ne hk_bnd ho_le ho63 ho_ne ho_bnd (by omega) hb_panic hidRead hidDec hregRead hru_ok hspkRead hspkSplit hkpkRead hkpkSplit hopkRead (by omega) (by omega) (by omega) (by omega) hsp5 hx1_5 hx14_5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx25_5 hx26_5 hx27_5 hsimd5 herr ?_
  intro optId optPk pa6 sa6 rb6 hopkEval _ _ hpa6 hsa6 hsp6 hx19_6 hx20_6 hx21_6 hx22_6 hx23_6 hx24_6 hx25_6 hx27_6 hx28_6 hsimd6
  rcases splitSigned_eq hspkSplit with ⟨_, _, hspkSig64, hspkSum⟩
  rcases splitSigned_eq hkpkSplit with ⟨_, _, hkpkSig64, hkpkSum⟩
  refine run_init_24ec_to_2584_at m F K ops ext pan rb0 rb6 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr lCap bCap rCap sCap kCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile input tape rDev ik regId spkId kpkId optId optPk st pa6 sa6 physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb63 hr63 hs_le hs63 hs_ne hs_bnd hk_le hk63 hk_ne hk_bnd (by omega) hb_panic hidRead hidDec hregRead hru_ok hspkRead hspkSplit hkpkRead hkpkSplit hopkRead hopkEval (by omega) (by omega) (by omega) (by omega) hsp6 hx19_6 hx20_6 hx21_6 hx22_6 hx23_6 hx24_6 hx25_6 hx27_6 hx28_6 hsimd6 herr ?_
  intro spkPk spkSigPtr rbM1 hspkDes hspk_ne hspk_bnd hspM hx19M hx20M hx21M hx22M hx23M hx24M hx25M hx26M hx27M hx28M hsimdM1
  refine run_init_2584_to_2744_at m deps pan rb0 rbM1 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr lCap bCap rCap sCap kCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile input tape rDev ik spkPk regId spkId kpkId optId optPk st (pa6 - mallocPhysCost 64) (sa6 - mallocSlotsCost 64) physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb63 hr63 hs63 hk_le hk63 hk_ne hk_bnd (by omega) hspk_ne hspk_bnd hspkSig64 (by omega) hb_panic hidRead hidDec hregRead hru_ok hspkRead hspkSplit hspkDes hkpkRead hkpkSplit hopkRead hopkEval (by omega) (by omega) (by omega) (by omega) hspM hx19M hx20M hx21M hx22M hx23M hx24M hx25M hx26M hx27M hx28M hsimdM1 herr ?_
  intro kpkRaw kpkSigPtr kpkBoxPtr opkIdWord e0 e4 pw9 ph13 pq15 pq23 pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pb31 rb7 hkpkDes hk1568 hkpk_ne hkpk_bnd hkbox_ne hkbox_bnd he0 he4 hid_eq hpk_eq hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx24_7 hx25_7 hx26_7 hx27_7 hx28_7 _ hsimd7
  let b : PreKeyBundleData := { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk, signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig, kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig, identityKey := ik }
  have hb_eq : readBundleData? entries bundleDir rDev = some b := by
    rw [readBundleData_step hidRead hidDec hregRead hru_ok hspkRead hspkSplit hkpkRead hkpkSplit hopkRead hopkEval, hspkDes, except_ok_toOpt, opt_bind_some, hkpkDes, except_ok_toOpt, opt_bind_some]
  exact hok bCap rCap sCap kCap bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr b kpkKeyRaw opkIdWord e0 e4 pw9 ph13 pq15 pq23 pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pb31 (pa6 - mallocPhysCost 64 - (mallocPhysCost 1568 + mallocPhysCost 64)) (sa6 - mallocSlotsCost 64 - (mallocSlotsCost 1568 + mallocSlotsCost 64)) rb7 hb_eq rfl hspkSig64 hkpkSig64 hk1568 hb63 hr63 (by omega) hs63 (by omega) hk63 hspk_ne hspk_bnd hkpk_ne hkpk_bnd hkbox_ne hkbox_bnd he0 he4 hid_eq hpk_eq (by omega) (by omega) hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx24_7 hx25_7 hx26_7 hx27_7 hx28_7 hsimd7

end LibsignalBinary.Proofs.Cli.MainRunInit


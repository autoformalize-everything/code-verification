/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetDecrypt2
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3

/-!
# `libsignal_cli_ratchet::decrypt_signal` Sub-Atoms, `SessionNotFound`, & Loaded Dispatch (`Cli.RatchetDecrypt4a`)

Proves `decWin0000Atom_ok`, `decWin0690Atom_ok`, `DecSignalPost`, `dec_load_copy_and_drop_from_0090`,
`dec_session_not_found_at_0298`, `dec_try_and_tail_from_0690`, and `dec_loaded_some_from_013c`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt4a

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent
  SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8
  ptsToUninit ptsTo_append pure_sepConj_elim_left regsOwn sepConj_assoc sepConj_comm sepConj_emp
  sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepImp_intro)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open CryptoGames.LibsignalSession (IdentityKey ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (OptBoxSliceOwn OptSessionStructureOwn
  ProtocolAddressOwn ProtoSessionData PublicKeyAt RustBoxSliceOwn RustVecU8Own RustVecU8SliceOwn
  RustVecVecU8Own SessionStructureOwn SignalMessageOwn SignalProtocolErrorAnyOwn
  resultOkNeg2Word vecNoneNicheWord)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliRatchetDecryptLoadedCtx CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliAddressRef DirOwn
  PollReadyVecResultOwn addressTextBytes CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture24AddrOwn DirValidRead
  DynFutureVtableLoaded dirUpsert evalPeerIdentity identitiesDirBytes loadSessionFutVtAtom
  noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl
  shiftAtomPl_atomAddr_self shiftAtomPl_symAddr_apply)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetDefs (SessionStructureCloneBounded
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost decryptSignalAtom
  evalTryDecryptWithState tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ite_true_of memcpy_in_rd ptsToU64_pair_eq
  pure_eq_emp reaches_contradict_false)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_hrm_ctx
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (IsVecCapWord reaches_blr_call
  reaches_materialize_uninit relocHead_vecU8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_boxed24 reaches_forget_ptsTo_len
  reaches_forget_u64 spe_sessionNotFound_some_own stringCloneVecSpec_frameX16
  stringCloneVecSpec_frameX30 string_clone_vec_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (cliAddressOwn_as_ref reaches_clean_ctx
  reaches_pers_extract)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (TryDecryptWithStateBounded
  cliAddressOwn_as_protocolAddr evalTryDecryptWithStateGen_whisper_eq
  evalTryDecryptWithState_ok_trExtract tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  tryDecryptWithStateSpec tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecArgSlots DecClosureEnv DecSavedRegs
  DecWakerCtx RatchetSmallPool SimdV10To15Eq decWin0200Atom decWin0200Atom_ok liftDecAtomOk
  liftDecSymOk ptsToU32_pair_u64 readSlice16_leBytes64_pair reaches_exit_decSub
  reaches_with_decSub sepImp_mp_swap simdV10To15Eq_step simdV10To15Eq_upd split_ptsTo_word32
  word64_leBytes64_pair_0 word64_leBytes64_pair_8)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2 (dec_inline_session_clone)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (DecExitPost DecSpeVecOwn DecSpillSlots
  Words36At decSub_ret_eq dec_exit_at_2344 dec_fail_from_0858 dec_try_err_at_1774
  dec_ubfm_lsr8_word32 dec_ver_mismatch_at_07e0 evalBfiW32 evalBfiW32_ubfm_lsr8
  peek_speAny_word0 ptsTo_eq_words36 reaches_forget_words36)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3 (decArgSlots_u64 dec_store_tail_from_07bc)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125AtomId
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  noopRetSpec_frameX16 noopRetSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30

local macro "split_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             rw [hseg]))

local macro "merge_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_))

/-! ## 1. Sub-Atom Windows (`0x0000`, `0x0690`), Post Bundle, & Peek Lemmas -/

@[expose] def decWin0000Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x0000 }, align := 4,
    bytes := [
      0x6db923e9#32, 0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32, 0xa9045ff8#32, 0xa90557f6#32, 0xa9064ff4#32, 0x910043fd#32, 0xd13a83ff#32, 0x90000009#32, 0x91000129#32, 0xf90003ff#32,
      0xf90183e9#32, 0xaa0803fb#32, 0xd10087a8#32, 0xf90187e9#32, 0xf9400c89#32, 0xa90c07e0#32, 0xa91007e0#32, 0xaa0303e0#32, 0xa90d0fe2#32, 0xa90e17e4#32, 0xa90f23e6#32, 0x390ba3ff#32,
      0xf9018bff#32, 0xa9110fe2#32, 0xa91217e4#32, 0xa91323e6#32, 0xd63f0120#32, 0xf9017be0#32, 0x911843e8#32, 0x911843f3#32, 0xf9017fe1#32, 0xf9400c29#32, 0x910c03e1#32, 0xd63f0120#32,
      0xf9430bf4#32, 0xb1000e9f#32, 0x54000221#32, 0x52800068#32, 0xf9417ff4#32, 0xf9417bf3#32, 0x390ba3e8#32, 0x92800049#32, 0xf9400288#32, 0xf9000369#32, 0xb4000068#32, 0xaa1303e0#32,
      0xd63f0100#32, 0xf9400681#32, 0xb4012321#32, 0xf9400a82#32, 0xaa1303e0#32, 0x94000000#32, 0x14000915#32, 0x911843f7#32, 0xb94647e8#32, 0xb94623f5#32, 0x3cc142e0#32, 0x3cc242e1#32,
      0x910d23e0#32, 0xf9430ff9#32, 0x9100e261#32, 0x52802702#32, 0x3d8123e0#32, 0x3d8127e1#32, 0xb904a3e8#32, 0x94000000#32, 0xf9417ff6#32, 0xf9417bf3#32, 0xf94002c8#32, 0xb4000068#32,
      0xaa1303e0#32, 0xd63f0100#32, 0xf94006c1#32, 0xb4000081#32, 0xf9400ac2#32, 0xaa1303e0#32, 0x94000000#32, 0xb1000a9f#32, 0x54000121#32, 0x3dc123e0#32, 0x3dc127e1#32, 0x53087eb4#32,
      0xb944a3e8#32, 0x3d816be0#32, 0x3d816fe1#32, 0xb905c3e8#32, 0x14000879#32, 0xf94087f3#32, 0xb100069f#32, 0x54000960#32, 0x3dc123e0#32, 0x3dc127e1#32, 0x910303e9#32, 0xb944a3e8#32,
      0x910d23e1#32, 0x52802702#32, 0x3c894120#32, 0x3c8a4121#32, 0x910303e9#32, 0x9102e120#32, 0xa91467f4#32, 0xb90153f5#32, 0xb90177e8#32, 0x94000000#32, 0x52800048#32, 0x911773e9#32,
      0xf94083ea#32, 0x391773e8#32, 0x911743e8#32, 0xf9408beb#32, 0xf902f3e9#32, 0xf940afe9#32, 0xf902fbe8#32, 0x52800108#32, 0xf90303e8#32, 0x3941c148#32, 0xb100053f#32, 0xf902ebf3#32,
      0xf902ffff#32, 0xf9003feb#32, 0xb900a7e8#32, 0xf9004fea#32, 0xf902f7ea#32, 0xf90307ff#32, 0xf9002ffb#32, 0x540032e0#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x24, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId 0, addend := 0 },
      { offset := 0x28, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId 0, addend := 0 },
      { offset := 0xd4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x10c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x138, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x1a4, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    ] }
#derive_code_word_tree decWin0000Atom

@[expose] def decWin0690Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x0690 }, align := 4,
    bytes := [
      0xf942ebe2#32, 0x395773e5#32, 0x911343e0#32, 0xf9403fe3#32, 0xf9404fe4#32, 0x913303e1#32, 0x2a1f03e6#32, 0x94000000#32, 0xf9426be8#32, 0xb100091f#32, 0x540085e1#32, 0x90000008#32,
      0x910303fc#32, 0xf9400108#32, 0xf9402ffb#32, 0xf1000d1f#32, 0x54000763#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x1c, kind := .call26, target := .atom rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId 0, addend := 0 },
      { offset := 0x2c, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x34, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }

set_option maxRecDepth 200000 in
theorem decWin0000Atom_ok : checkSubCodeAtom decryptSignalAtom decWin0000Atom 0x0000 = true := by decide
set_option maxRecDepth 200000 in
theorem decWin0690Atom_ok : checkSubCodeAtom decryptSignalAtom decWin0690Atom 0x0690 = true := by decide

@[expose] def DecSignalPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (paOrig saOrig : Nat)
    (res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)) : SepProp :=
  match res with
  | .panic => ⌜False⌝
  | .err =>
    ∃ₛ (pa sa : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜paOrig ≤ pa ∧ saOrig ≤ sa⌝ ∗
      PollReadyVecResultOwn m.Block sretPtr none ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa
  | .ok (pt, c1, c2, c3) =>
    ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜paOrig ≤ pa ∧ saOrig ≤ sa⌝ ∗
      PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def ratchetDecAfterTryEval (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (tryRes : HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges) :=
  match tryRes with
  | .panic => .panic
  | .err => .err
  | .ok (pt, sd'', remoteIk) =>
    match evalPeerIdentity entries chIdPeers rName with
    | none => .err
    | some peerOpt =>
      let trusted := match peerOpt with | none => true | some known => known == remoteIk
      if !trusted then .err
      else match sops.sessEnc [] (some sd'') with
        | none => .err
        | some serBs =>
          .ok (pt, chIdOwn, dirUpsert chIdPeers rName remoteIk.publicKey.serialize,
               dirUpsert chSess (addressTextBytes rName rDev) serBs)

@[expose] def ratchetDecLoadedEval (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (curr : Option ProtoSessionData) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges) :=
  match curr with
  | none => .err
  | some sd =>
    let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
    if sessVer != sm.messageVersion.zeroExtend 32 then .err
    else ratchetDecAfterTryEval sops entries rName rDev chIdOwn chIdPeers chSess
      (evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape)

private theorem ratchetDecAfterTryEval_isPanic (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (tryRes : HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey)) :
    (ratchetDecAfterTryEval sops entries rName rDev chIdOwn chIdPeers chSess tryRes).isPanic =
      tryRes.isPanic := by
  cases tryRes with
  | panic => rfl
  | err => rfl
  | ok v =>
    rcases v with ⟨_, _, _⟩; dsimp only [ratchetDecAfterTryEval]
    cases evalPeerIdentity entries chIdPeers rName with
    | none => rfl
    | some po =>
      dsimp only; cases (!(match po with | none => true | some known => known == _)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> (try rfl); cases sops.sessEnc [] _ <;> rfl

private theorem signalMessage_peek_ver (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sm : SignalMessage) (addrs : Option (List (BitVec 8))) :
    SignalMessageOwn block ptr dq sm addrs ⊢
      ⌜ptr.toNat + 120 ≤ 2 ^ 64⌝ ∗ ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗
      (ptsToU8 (ptr + 0x70#64) dq sm.messageVersion -∗ SignalMessageOwn block ptr dq sm addrs) := by
  unfold SignalMessageOwn; refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hbnd, hpad⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Rest := RustVecU8Own block ptr dq sm.pqRatchet ∗
    RustBoxSliceOwn block (ptr + 0x18#64) dq sm.ciphertext ∗ RustBoxSliceOwn block (ptr + 0x28#64) dq sm.serialized ∗
    PublicKeyAt (ptr + 0x38#64) dq sm.senderRatchetKey ∗ OptBoxSliceOwn block (ptr + 0x58#64) dq addrs ∗
    ptsToU32 (ptr + 0x68#64) dq sm.counter ∗ ptsToU32 (ptr + 0x6c#64) dq sm.previousCounter ∗ ptsTo (ptr + 0x71#64) dq pad
  refine Entails.trans (by dsimp only [Rest]; sep_perm : _ ⊢ ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗ Rest)
    (sepConj_mono_right _ (sepImp_intro ?_))
  dsimp only [Rest]; refine Entails.trans ?_ (sepExists_intro _ pad)
  rw [pure_eq_emp ⟨hbnd, hpad⟩, emp_sepConj]; sep_perm

private theorem peek_pollReadyVec_some (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (pt : List (BitVec 8)) :
    PollReadyVecResultOwn block p (some pt) ⊢
      ptsToU64 p .full resultOkNeg2Word ∗
      (ptsToU64 p .full resultOkNeg2Word -∗ PollReadyVecResultOwn block p (some pt)) := by
  unfold PollReadyVecResultOwn; refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨hbnd, htl⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 p .full resultOkNeg2Word ∗
      (RustVecU8Own block (p + 8#64) .full pt ∗ ptsTo (p + 32#64) .full tail16))
    (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  rw [pure_eq_emp ⟨hbnd, htl⟩, emp_sepConj]; sep_perm

theorem split_u64_zero_u32_pair (p : BitVec 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) :=
  (ptsToU32_pair_u64 p 0#64).symm

private theorem isVecCapWord_ne_neg123 {w : BitVec 64} (hw : IsVecCapWord w) :
    w ≠ (-3#64 : BitVec 64) ∧ w ≠ resultOkNeg2Word ∧ w + 1#64 ≠ 0#64 := by
  rcases hw with ⟨hne1, hne2, hne3⟩; refine ⟨hne3, hne2, fun h1 => hne1 ?_⟩
  dsimp only [vecNoneNicheWord]; bv_omega

private theorem opt_drop_at_011c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat}
    {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0128#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x011c#64) P post := by
  refine Reaches.mono_pre hpre ?_
  refine reaches_with_decSub decWin0000Atom 0x0000 0x011c hpl hctx decWin0000Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
  rw [hr]; sym_branch _hdz
  · exit_dec_sub pl ctx 0x0128#64; sym_bind_regs r0; exact hcont r0 (by constructor <;> rfl)
  · sym_steps 1; sym_step; sym_bind_regs rC
    refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr decryptSignalAtom.id + 0x0128#64) hdrop hsp
      (by dsimp only [rC]; exact decSub_ret_eq pl decWin0000Atom 0x0000 0x0128 0x0128) (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_cancel)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
        (hcont rb' (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs))

private theorem pack_empty_vecVec_from_parts (block : BitVec 64 → Nat → SepProp)
    (p prevBuf : BitVec 64) (prevCap : Nat)
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63)
    (hpv_ne : prevBuf ≠ 0#64) (hpv_al : prevBuf.toNat % 8 = 0)
    (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 prevCap) ++ leBytes64 prevBuf) ∗
      ptsToU32 (p + 0x10#64) .full 0#32 ∗ ptsToU32 (p + 0x14#64) .full 0#32 ∗
      (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ block prevBuf (24 * prevCap))) ⊢
      RustVecVecU8Own block p .full [] := by
  rw [← ptsToU64_pair_eq p, show p + 0x14#64 = (p + 0x10#64) + 4#64 by bv_omega,
      ← sepConj_assoc (ptsToU32 (p + 0x10#64) _ _), ← split_u64_zero_u32_pair (p + 0x10#64)]
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ prevCap); refine Entails.trans ?_ (sepExists_intro _ prevBuf)
  rw [pure_eq_emp ⟨hp24, Nat.zero_le _, hpv_lt, hpv_24, hpv_ne, hpv_al, hpv_bnd⟩, emp_sepConj]
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  by_cases hc0 : prevCap = 0 <;> simp only [hc0, ↓reduceIte, emp_sepConj] <;> dsimp only [ptsToU64] <;> sep_perm

private theorem optSessionStructure_some_eq (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    OptSessionStructureOwn block p dq (some sd) = SessionStructureOwn block p dq sd := rfl

/-! ## 2. Shared `load_session` Copy/Drop (`+0x0090..+0x013c`) & `SessionNotFound` (`+0x0298`) -/

section
attribute [local irreducible] RustVecU8Own SessionStructureOwn OptSessionStructureOwn CliHwStorageInv
  SignalMessageOwn ProtocolAddressOwn CliAddressOwn CoinsState SignalProtocolErrorAnyOwn
  PollReadyVecResultOwn DecSpeVecOwn

theorem decSignalPost_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {c1 c2 c3 : DirChanges} {tp' : List (BitVec 8)} {paOrig saOrig pa sa : Nat}
    {res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)}
    (herr : res = .err) (hpa : paOrig ≤ pa) (hsa : saOrig ≤ sa) :
    PollReadyVecResultOwn m.Block sretPtr none ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ⊢
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig res := by
  dsimp only [DecSignalPost]; rw [herr]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
  refine Entails.trans ?_ (sepExists_intro _ c3); refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; sep_perm

private theorem decSignalPost_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {pt : List (BitVec 8)} {c1 c2 c3 : DirChanges} {tp' : List (BitVec 8)} {paOrig saOrig pa sa : Nat}
    {res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)}
    (hok : res = .ok (pt, c1, c2, c3)) (hpa : paOrig ≤ pa) (hsa : saOrig ≤ sa) :
    PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ⊢
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig res := by
  dsimp only [DecSignalPost]; rw [hok]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; sep_perm

set_option maxHeartbeats 400000 in
theorem dec_load_copy_and_drop_from_0090 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {spF futPtr sessPtr remotePtr sretPtr w610 w618 : BitVec 64}
    {w620 : BitVec 32} {rem pa sa : Nat} {mid36 tail312 : List (BitVec 8)}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64)
    (hrem : 32 + m.freeStackNeed ≤ rem) (hne3 : w610 ≠ (-3#64 : BitVec 64))
    (hmid : mid36.length = 36) (htl : tail312.length = 312)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x610#64) (hx27 : rb.x27 = sretPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x20 = w610 →
      rOut.x21 = w620.zeroExtend 64 → rOut.x23 = spF + 0x610#64 → rOut.x25 = w618 →
      rOut.x27 = sretPtr → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x013c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x2f0#64) 16 ∗
          ptsToUninit (spF + 0x320#64) 0x28 ∗ ptsTo (spF + 0x348#64) .full tail312 ∗
          Words36At (spF + 0x480#64) mid36 ∗ ptsToUninit (spF + 0x4a4#64) 0x16c ∗
          ptsToUninit (spF + 0x610#64) 368 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0090#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x2f0#64) .full futPtr ∗
        ptsToU64 (spF + 0x2f8#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
        ptsToUninit (spF + 0x320#64) 0x2f0 ∗
        ptsToU64 (spF + 0x610#64) .full w610 ∗ ptsToU64 (spF + 0x618#64) .full w618 ∗
        ptsToU32 (spF + 0x620#64) .full w620 ∗ Words36At (spF + 0x624#64) mid36 ∗
        ptsTo (spF + 0x648#64) .full tail312 ∗
        BoxedFuture24AddrOwn m.Block futPtr sessPtr remotePtr 1#8 ∗ m.Heap pa sa ∗ Frame) post := by
  have _ := hf_bnd; have _ := hrem
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  split_seg (spF + 0x320#64) [0x28, 312, 16, 16, 4, 0x16c]
  dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_decSub decWin0000Atom 0x0000 0x0090 hpl hctx decWin0000Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin0000Atom.id 0x10c
  have hr : rb = { rb with sp := spF, x19 := spF + 0x610#64, x27 := sretPtr } := by
    cases rb; dsimp only at hsp hx19 hx27 ⊢; rw [hsp, hx19, hx27]
  rw [hr]; sym_steps 2; sym_branch hbr3
  · sym_steps 12
    have _ : spF + 0x348#64 ≠ 0#64 := by bv_omega
    have _ : spF + 0x648#64 ≠ 0#64 := by bv_omega
    have _ : (spF + 0x348#64).toNat + 312 ≤ (spF + 0x648#64).toNat := by bv_omega
    have _ := hsp_al
    sym_call (liftDecSymOk decWin0000Atom 0x0000 (memcpy_in_rd .full tail312 hpl hctx))
    have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
    sym_steps 3; exit_dec_sub pl ctx 0x011c#64; sym_bind_regs rPreD
    refine opt_drop_at_011c (rb := rPreD) (rem := rem) hpl hctx hs.fut_drop_noop_ok hsp_al rfl
      (by rw [show rPreD.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
    rw [show rPreD.sp = spF from rfl]
    refine reaches_forget_boxed24 futPtr sessPtr remotePtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
    have _ := hfut_ne
    refine reaches_with_decSub decWin0000Atom 0x0000 0x0128 hpl hctx decWin0000Atom_ok rfl fun hsub2 hven2 => ?_
    have _ := hsub2; have _ := hven2 decWin0000Atom.id 0x138
    have hrD : rD = { rD with
        sp := spF, x19 := futPtr, x20 := w610, x21 := w620.zeroExtend 64,
        x22 := pl.atomAddr loadSessionFutVtAtom.id, x23 := spF + 0x610#64, x25 := w618, x27 := sretPtr } := by
      have p0 := hcsD.sp_eq; have p19 := hcsD.x19_eq; have p20 := hcsD.x20_eq; have p21 := hcsD.x21_eq
      have p22 := hcsD.x22_eq; have p23 := hcsD.x23_eq; have p25 := hcsD.x25_eq; have p27 := hcsD.x27_eq
      cases rD; dsimp only [rPreD] at p0 p19 p20 p21 p22 p23 p25 p27 ⊢; rw [p0, p19, p20, p21, p22, p23, p25, p27]
    rw [hrD]; sym_steps 1; sym_branch _hsz24; sym_steps 2
    sym_call (liftDecSymOk decWin0000Atom 0x0000 (dealloc_no_refund_in_hrm_ctx m futPtr 24 pa sa hpl hs.runtimeCtx hm))
    have hs2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step hs1 hcsD)) ‹CalleeSavedPreserved _ _›
    exit_dec_sub pl ctx 0x013c#64; sym_bind_regs rOut
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    refine reaches_forget_u64 (spF + 0x2f0#64) futPtr (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spF + 0x610#64) w610 (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 (spF + 0x618#64) w618 (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x620#64) 4 (bs := leBytes32 w620) rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
              (reaches_forget_words36 (spF + 0x624#64) (bs := mid36) hmid
                (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (spF + 0x648#64) 312 htl (by sep_frame; exact Entails.rfl) ?_))))))
    merge_seg (spF + 0x2f0#64) [8, 8]
    merge_seg (spF + 0x610#64) [8, 8, 4, 36, 312]
    exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (hk rOut rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs2))
  · exfalso; apply hne3; have heq : w610 + 3#64 = 0#64 := bne_eq_false_iff_eq.mp hbr3; bv_omega

set_option maxHeartbeats 400000 in
theorem dec_session_not_found_at_0298 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {dqR : Dfrac}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat) (hrem : 48 + m.mallocStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrName_le : rName.length ≤ 8180)
    (hpa : mallocPhysCost rName.length ≤ pa) (hsa : mallocSlotsCost rName.length ≤ sa)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx19 : rb.x19 = remotePtr)
    (hx23 : rb.x23 = (rb0.sp - 3856#64) + 0x610#64) (hx27 : rb.x27 = sretPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - mallocPhysCost rName.length ≤ pa' → sa - mallocSlotsCost rName.length ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0298#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs610_ne : spF + 0x610#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hs610_al : (spF + 0x610#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs610_24 : (spF + 0x610#64).toNat + 24 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hrName_max : rName.length ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
  have _ := hspF_al; have _ := hs610_ne; have _ := hs610_al; have _ := hs610_24; have _ := hrName_max; have _ := hrem
  have _ := hrem_ne; have _ := hrem_al
  split_seg (spF + 0x320#64) [0x280, 16, 16, 4, 0x4c, 24, 1, 7, 8, 8, 0x860]
  refine reaches_materialize_uninit (spF + 0x629#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  dsimp only [CliAddressRef]; sym_open_inv as ⟨hrem_32⟩
  have _ : (remotePtr + 24#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
  refine reaches_with_decSub decWin0200Atom 0x0200 0x098 hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin0200Atom.id 0xa0
  have hr : rb = { rb with sp := spF, x19 := remotePtr, x23 := spF + 0x610#64, x27 := sretPtr } := by
    cases rb; dsimp only at hsp hx19 hx23 hx27 ⊢; rw [hsp, hx19, hx23, hx27]
  rw [hr]; sym_steps 2
  sym_call (liftDecSymOk decWin0200Atom 0x0200 (string_clone_vec_ok m remotePtr (spF + 0x610#64) dqR rName pa sa hs.runtime hs.runtimeCtx hm))
  have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  sep_rw [relocHead_vecU8 m.Block rName (spF + 0x610#64) sretPtr (by bv_omega)]
  sym_open_inv as ⟨wVec, bsVec16, hwVec, hlVec16⟩
  have h618_sp : ptsTo ((spF + 0x610#64) + 8#64) .full bsVec16 =
      (ptsToU32 (spF + 0x618#64) .full (word32OfBytesLE bsVec16 0) ∗ ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_word32 (spF + 0x618#64) (n := 12) hlVec16
  rw [h618_sp]; sym_steps 10
  let w630 := (shiftAtomPl pl decryptSignalAtom.id decWin0200Atom.id 0x0200).atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125AtomId
  let tail24 := (rDev :: pad7) ++ leBytes64 w630 ++ leBytes64 22#64
  have htl24 : tail24.length = 24 := by dsimp only [tail24]; simp [hpad7]
  let bs40 := bsVec16 ++ tail24
  have hl40 : bs40.length = 40 := by dsimp only [bs40]; simp [hlVec16, htl24]
  have h61c_pack : (ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4) ∗
      ptsToU8 (spF + 0x628#64) .full ((BitVec.zeroExtend 64 rDev).truncate 8) ∗ ptsTo (spF + 0x629#64) .full pad7 ∗
      ptsToU64 (spF + 0x630#64) .full w630 ∗ ptsToU64 (spF + 0x638#64) .full 22#64) =
      Words36At (spF + 0x61c#64) (bs40.drop 4) := by
    have htr : (BitVec.zeroExtend 64 rDev).truncate 8 = rDev := by bv_omega
    dsimp only [ptsToU8, ptsToU64]; rw [htr]
    have ha1 := (ptsTo_append (addr := spF + 0x628#64) (dq := .full) (bs1 := [rDev]) (bs2 := pad7) (by simp [hpad7])).symm
    have ha2 := (ptsTo_append (addr := spF + 0x630#64) (dq := .full) (bs1 := leBytes64 w630) (bs2 := leBytes64 22#64) (by simp)).symm
    simp only [List.singleton_append, List.length_singleton, show (leBytes64 w630).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
    have ha3 := (ptsTo_append (addr := spF + 0x628#64) (dq := .full) (bs1 := rDev :: pad7) (bs2 := leBytes64 w630 ++ leBytes64 22#64) (by simp [hpad7])).symm
    simp only [List.length_cons, hpad7, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, ← List.append_assoc] at ha3
    have ha4 := (ptsTo_append (addr := spF + 0x61c#64) (dq := .full) (bs1 := bsVec16.drop 4) (bs2 := tail24) (by simp [hlVec16, htl24])).symm
    simp only [List.length_drop, hlVec16, Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd] at ha4
    have hd4 : bs40.drop 4 = bsVec16.drop 4 ++ tail24 := by dsimp only [bs40]; rw [List.drop_append_of_le_length (by simp [hlVec16])]
    trans (ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4) ∗ (ptsTo (spF + 0x628#64) .full [rDev] ∗ ptsTo (spF + 0x629#64) .full pad7) ∗
      (ptsTo (spF + 0x630#64) .full (leBytes64 w630) ∗ ptsTo (spF + 0x638#64) .full (leBytes64 22#64)))
    · sep_perm
    · rw [ha1, ha2, show (ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4) ∗ ptsTo (spF + 0x628#64) .full (rDev :: pad7) ∗ ptsTo (spF + 0x630#64) .full (leBytes64 w630 ++ leBytes64 22#64)) =
          (ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4) ∗ (ptsTo (spF + 0x628#64) .full (rDev :: pad7) ∗ ptsTo (spF + 0x630#64) .full (leBytes64 w630 ++ leBytes64 22#64))) by sep_perm,
        ha3]; change ptsTo (spF + 0x61c#64) .full (bsVec16.drop 4) ∗ ptsTo (spF + 0x628#64) .full tail24 = _
      rw [ha4, ← hd4, ptsTo_eq_words36 (spF + 0x61c#64) (by simp [hl40])]
  refine reaches_apply_sub (Entails.of_eq h61c_pack) (by dsimp only [ptsToU8, ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 6; exit_dec_sub pl ctx 0x2344#64; sym_bind_regs rExit
  have hw5c0 : (0#32 : BitVec 32) = word32OfBytesLE ((bs40.drop 4).drop 32) 0 := by
    have hd36 : (bs40.drop 4).drop 32 = (leBytes64 22#64).drop 4 := by
      rw [List.drop_drop]; dsimp only [bs40, tail24]
      have hpre : (bsVec16 ++ (rDev :: pad7) ++ leBytes64 w630).length = 32 := by simp [hlVec16, hpad7]
      have hdl : (bsVec16 ++ (rDev :: pad7) ++ leBytes64 w630).drop 36 = [] := List.drop_eq_nil_of_le (by omega)
      rw [show bsVec16 ++ ((rDev :: pad7) ++ leBytes64 w630 ++ leBytes64 22#64) =
          (bsVec16 ++ (rDev :: pad7) ++ leBytes64 w630) ++ leBytes64 22#64 by simp [List.append_assoc],
        List.drop_append, hdl, hpre]; rfl
    rw [hd36]; decide
  conv in (ptsTo (spF + 1472#64) .full _) => arg 3; change leBytes32 0#32; rw [hw5c0]
  refine reaches_forget_u64 (spF + 0x610#64) wVec (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (spF + 0x618#64) 4 (bs := leBytes32 (word32OfBytesLE bsVec16 0)) rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
      (reaches_forget_words36 (spF + 0x61c#64) (bs := bs40.drop 4) (by simp [hl40])
        (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))
  merge_seg (spF + 0x5c4#64) [0x4c, 8, 4, 36, 0x860]
  have hrem_fold : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev) ⊢ CliAddressRef m.Block remotePtr dqR rName rDev := by
    dsimp only [CliAddressRef]; rw [pure_eq_emp hrem_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hrem_fold (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  have hw0_bs40 : word32OfBytesLE bsVec16 0 = word32OfBytesLE bs40 0 := by
    have hle : leBytes32 (word32OfBytesLE bsVec16 0) = leBytes32 (word32OfBytesLE bs40 0) := by
      dsimp only [bs40]
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hlVec16]), AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hlVec16, htl24])]
      simp [List.take_append_of_le_length (by simp [hlVec16] : 4 ≤ bsVec16.length)]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
  have hbfi : evalBfiW32 rExit.x21 rExit.x20 = word32OfBytesLE bs40 0 := by
    rw [← hw0_bs40]; refine evalBfiW32_ubfm_lsr8 (word32OfBytesLE bsVec16 0) rfl ?_
    dsimp only [rExit]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_true_of rfl]
    exact dec_ubfm_lsr8_word32 (word32OfBytesLE bsVec16 0)
  exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (dec_exit_at_2344 (rb := rExit) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (bs40 := bs40)
      (Frame := ((ptsToU64 sretPtr .full wVec ∗ ptsTo (sretPtr + 8#64) .full bsVec16) -∗ RustVecU8Own m.Block sretPtr .full rName) ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame)
      hpl hctx hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hwVec.2.2 hbfi (simdV10To15Eq_upd hs1)
      (by rw [show rExit.x25 = wVec from rfl]
          have happ := ptsTo_append (addr := sretPtr + 8#64) (dq := .full) (bs1 := bsVec16) (bs2 := tail24) (by simp [hlVec16, htl24])
          rw [show (bsVec16 : List (BitVec 8)).length = 16 from hlVec16, show (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 by bv_omega] at happ
          change (ptsToU64 sretPtr .full wVec ∗ ptsTo (sretPtr + 8#64) .full (bsVec16 ++ tail24)) ∗ _ ⊢ Out; rw [happ]
          let rest := CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame
          refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
            (((ptsToU64 sretPtr .full wVec ∗ ptsTo (sretPtr + 8#64) .full bsVec16) ∗
              ((ptsToU64 sretPtr .full wVec ∗ ptsTo (sretPtr + 8#64) .full bsVec16) -∗
                RustVecU8Own m.Block sretPtr .full rName)) ∗ ptsTo (sretPtr + 24#64) .full tail24) ∗ rest) ?_
          refine Entails.trans (sepConj_mono_left rest (Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _))
            (spe_sessionNotFound_some_own m.Block sretPtr rName tail24 hsret_48 htl24))) ?_
          have hw := hwand pa1 sa1 hpa1 hsa1; unfold PollReadyVecResultOwn at hw
          exact Entails.trans (by dsimp only [rest]; sep_perm) hw))

end

/-! ## 3. `try_decrypt_with_state` Call (`+0x0690`) & Loaded Session Record (`+0x013c`) -/

section
attribute [local irreducible] RustVecU8Own RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn CliHwStorageInv
  SignalMessageOwn ProtocolAddressOwn CliAddressOwn CliAddressRef DirOwn CoinsState
  SignalProtocolErrorAnyOwn PollReadyVecResultOwn DecSignalPost

private theorem nat_rem_try_err {a b c d e rem : Nat} (h : max a (max 384 (max b (max c (d + e)))) ≤ rem) : max 384 (max c d) ≤ rem := by omega
private theorem nat_rem_store_tail {a b c d e rem : Nat} (h : max a (max 384 (max b (max c (d + e)))) ≤ rem) : max b (max c (d + e)) ≤ rem := by omega
private theorem nat_le_after_sub_max_l {t u v pa pa1 : Nat} (hpa : t + max u v ≤ pa) (h1 : pa - t ≤ pa1) : u ≤ pa1 := by omega
private theorem nat_le_after_sub_max_r {t u v pa pa1 : Nat} (hpa : t + max u v ≤ pa) (h1 : pa - t ≤ pa1) : v ≤ pa1 := by omega
private theorem nat_orig_after_sub_max_l {orig t u v pa pa1 pa2 : Nat} (ho : orig ≤ pa - (t + max u v)) (h1 : pa - t ≤ pa1) (h2 : pa1 - u ≤ pa2) : orig ≤ pa2 := by omega
private theorem nat_orig_after_sub_max_r {orig t u v pa pa1 : Nat} (ho : orig ≤ pa - (t + max u v)) (h1 : pa - t ≤ pa1) : orig ≤ pa1 - v := by omega
private theorem nat_rem16_of_loaded {x a b c d e rem : Nat} (h : max x (max a (max 384 (max b (max c (d + e))))) ≤ rem) : 16 ≤ rem := by omega
private theorem nat_rem_fail_of_loaded {x a b c d e rem : Nat} (h : max x (max a (max 384 (max b (max c (d + e))))) ≤ rem) : d ≤ rem := by omega
private theorem nat_m17_le_loaded {s c0 t u0 m17 v pa : Nat} (hpa : s + c0 + t + max (u0 + m17) v ≤ pa) : m17 ≤ pa := by omega
private theorem nat_orig_m17_loaded {orig s c0 t u0 m17 v pa pa' : Nat} (ho : orig ≤ pa - (s + c0 + t + max (u0 + m17) v)) (h' : pa - m17 ≤ pa') : orig ≤ pa' := by omega
private theorem nat_clone_le_loaded {s c0 c1 t u v pa : Nat} (hpa : s + c0 + t + max u v ≤ pa) (hc : c1 ≤ c0) : s + c1 ≤ pa := by omega
private theorem nat_vm_le_loaded {s c0 c1 t u v pa : Nat} (hpa : s + c0 + t + max u v ≤ pa) (hc : c1 ≤ c0) : u ≤ pa - s - c1 := by omega
private theorem nat_orig_vm_loaded {orig s c0 c1 t u v pa pa' : Nat} (ho : orig ≤ pa - (s + c0 + t + max u v)) (hc : c1 ≤ c0) (h' : pa - s - c1 - u ≤ pa') : orig ≤ pa' := by omega
private theorem nat_try_le_loaded {s c0 c1 t u v pa : Nat} (hpa : s + c0 + t + max u v ≤ pa) (hc : c1 ≤ c0) : t + max u v ≤ pa - s - c1 := by omega
private theorem nat_orig_try_loaded {orig s c0 c1 t u v pa : Nat} (ho : orig ≤ pa - (s + c0 + t + max u v)) (hc : c1 ≤ c0) : orig ≤ pa - s - c1 - (t + max u v) := by omega

private theorem dec_restore_remote_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {c1 c2 c3 : DirChanges} {tp' : List (BitVec 8)} {paOrig saOrig pa2 sa2 : Nat}
    {res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)}
    (herr : res = .err) (hpa2 : paOrig ≤ pa2) (hsa2 : saOrig ≤ sa2) :
    PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗
      (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ⊢
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig res := by
  let rest := PollReadyVecResultOwn m.Block sretPtr none ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗
    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
    CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2
  refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
    (CliAddressRef m.Block remotePtr dqR rName rDev ∗
      (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev)) ∗ rest) ?_
  exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _))
    (Entails.trans (by dsimp only [rest]; sep_perm)
      (decSignalPost_err (c1 := c1) (c2 := c2) (c3 := c3) (np' := np') (tp' := tp') herr hpa2 hsa2))

set_option maxHeartbeats 400000 in
private theorem dec_try_and_tail_from_0690 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortEnv abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP smP nextP
          dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64} {msgVer32 : BitVec 32}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max (tryDecryptStackNeed m pops)
      (max 384 (max (160 + m.freeStackNeed) (max pops.callStack (96 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack)))) ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsm_ne : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm_addrs : smAddrs = sm.addresses)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hloc_ne : localPtr ≠ 0#64) (hloc_al : localPtr.toNat % 8 = 0)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_all : ∀ pt sd'' rik, evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape = .ok (pt, sd'', rik) → sops.sessSerBounded [] (some sd''))
    (htry_bnd : TryDecryptWithStateBounded F K pops sd sm rName lName tape)
    (htd_pred : pops.tryDecryptPred sd sm .whisper rName rDev lName lDev tape)
    (hset : pops.allowSetSessionState)
    (hrik_all : ∀ selfS tr, pops.trExtract sd selfS = .ok tr → ¬ sd.remoteIdentityPublic.isEmpty ∧ decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey)
    (hpanic_fs : (evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape).isPanic = true → dqFs = .full)
    (hpa : tryDecryptPhysCost pops sm.ciphertext.length + max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa)
    (hsa : tryDecryptSlotsCost pops sm.ciphertext.length + max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa)
    (hpa_orig : paOrig ≤ pa - (tryDecryptPhysCost pops sm.ciphertext.length + max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys)))
    (hsa_orig : saOrig ≤ sa - (tryDecryptSlotsCost pops sm.ciphertext.length + max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots)))
    (hsp : rb.sp = rb0.sp - 3856#64) (hsimd : SimdV10To15Eq rb0 rb) :
    let spF := rb0.sp - 3856#64
    let tryRes := evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape
    let subRes := ratchetDecAfterTryEval sops entries rName rDev chIdOwn chIdPeers chSess tryRes
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0690#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd) ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap pa sa ∗ (if tryRes.isPanic then abortEnv else emp))
      (DecExitPost rb0 rem (DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig subRes)) := by
  intro spF tryRes subRes
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs4d0_ne : spF + 0x4d0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hs4d0_al : (spF + 0x4d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs4d0_48 : (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hscc0_ne : spF + 0xcc0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hscc0_al : (spF + 0xcc0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := hs4d0_ne; have _ := hs4d0_al; have _ := hs4d0_48
  have _ := hscc0_ne; have _ := hscc0_al; have _ := hsm_ne; have _ := hsm_al; have _ := hsm_addrs
  have _ := hrem_ne; have _ := hrem_al; have _ := hloc_ne; have _ := hloc_al
  have _ : tryDecryptStackNeed m pops ≤ rem := Nat.le_trans (Nat.le_max_left _ _) hrem
  have _ : tryDecryptPhysCost pops sm.ciphertext.length ≤ pa := Nat.le_trans (Nat.le_add_right _ _) hpa
  have _ : tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa := Nat.le_trans (Nat.le_add_right _ _) hsa
  refine reaches_pers_extract hproto.maxLogOff ?_; dsimp only [MaxLogOffCtx]
  split_seg (spF + 0x320#64) [0x1b0, 48, 0xd0]
  sep_rw [cliAddressOwn_as_protocolAddr m.Block remotePtr dqR rName rDev]; sym_open_inv as ⟨rDev32, hrDev32⟩
  sep_rw [cliAddressOwn_as_protocolAddr m.Block localPtr dqL lName lDev]; sym_open_inv as ⟨lDev32, hlDev32⟩
  have hgen_eq := evalTryDecryptWithStateGen_whisper_eq F K pops sd sm rName rDev32 rDev lName lDev32 lDev tape hrDev32 hlDev32
  have _ : pops.tryDecryptPred sd sm .whisper rName (rDev32.truncate 8) lName (lDev32.truncate 8) tape := by
    rw [hrDev32, hlDev32]; exact htd_pred
  have hfold_abort : (fsEntries dqFs entries ∗ (if tryRes.isPanic then abortEnv else emp)) ⊢
      ((if tryRes.isPanic then abortPre else emp) ∗ (if tryRes.isPanic then emp else fsEntries dqFs entries)) := by
    cases hp : tryRes.isPanic
    · simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp, emp_sepConj]; exact Entails.rfl
    · simp only [↓reduceIte, sepConj_emp]; rw [hpanic_fs hp, sepConj_comm]; exact habort entries
  refine reaches_apply_sub hfold_abort (by sep_frame; exact Entails.rfl) ?_
  dsimp only [tryRes]; rw [congrArg HrmEval.isPanic hgen_eq.symm]
  dsimp only [DecSpillSlots, DecClosureEnv]
  refine reaches_with_decSub decWin0690Atom 0x0690 0x000 hpl hctx decWin0690Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin0690Atom.id 0x1c
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  rw [hr]; sym_steps 7
  sym_call (liftDecAtomOk decWin0690Atom 0x0690
    (htry (spF + 0x4d0#64) (spF + 0xcc0#64) remotePtr localPtr smPtr nextPtr dqR dqL dqSm dqTape sd sm smAddrs .whisper 0#64 rName rDev32 lName lDev32 tape pa sa))
  have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
  simp only [hgen_eq]
  cases htd : evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape with
  | panic => dsimp only; exact reaches_contradict_false (by sep_cancel)
  | err =>
    have hsub_err : subRes = .err := by dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd]
    simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte]
    sym_open_inv as ⟨pa1, sa1, sdErr, np', tp', hpa1, hsa1⟩
    sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block remotePtr dqR rName rDev32) (CliAddressOwn m.Block remotePtr dqR rName rDev)]
    sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block localPtr dqL lName lDev32) (CliAddressOwn m.Block localPtr dqL lName lDev)]
    conv in (PollReadyVecResultOwn m.Block (spF + 0x4d0#64) none) => unfold PollReadyVecResultOwn; dsimp only
    sep_rw [peek_speAny_word0 m.Block (spF + 0x4d0#64) hs4d0_48]; sym_open_inv as ⟨w0, bs40, hw0, hl40⟩
    sym_steps 2; sym_branch hne2
    · exit_dec_sub pl ctx 0x1774#64; sym_bind_regs r1774
      (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
      exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [DecSpillSlots, DecClosureEnv, spF]; sep_perm)
        (dec_try_err_at_1774 m hproto (rb := r1774) (pa := pa1) (sa := sa1)
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (w0 := w0) (msgVer32 := msgVer32) (curr := some sd) (sdErr := sdErr) (bs40 := bs40)
          (Frame := SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries)
          hpl hctx hs.runtimeCtx hm hsp0 hf_le (nat_rem_try_err hrem) hsret_al hsret_48
          (nat_le_after_sub_max_l hpa hpa1) (nat_le_after_sub_max_l hsa hsa1) hw0 hl40 rfl rfl (simdV10To15Eq_upd hs1)
          fun pa2 sa2 hpa2 hsa2 => Entails.trans (by sep_perm)
            (decSignalPost_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess) (np' := np') (tp' := tp') (pa := pa2) (sa := sa2) hsub_err
              (nat_orig_after_sub_max_l hpa_orig hpa1 hpa2) (nat_orig_after_sub_max_l hsa_orig hsa1 hsa2)))
    · exfalso; apply hw0.1; have heq : w0 + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hne2; dsimp only [resultOkNeg2Word]; bv_omega
  | ok val =>
    rcases val with ⟨pt, sd'', remoteIk⟩
    simp only [show (HrmEval.ok (pt, sd'', remoteIk)).isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte]
    sym_open_inv as ⟨pa1, sa1, np', tp', hpa1, hsa1⟩
    obtain ⟨tr, htr_ok, rfl, hrik_eq⟩ := evalTryDecryptWithState_ok_trExtract htd
    obtain ⟨hrik_ne0, hrik_dec0⟩ := hrik_all _ _ htr_ok
    have hrik_ne : ¬ sd''.remoteIdentityPublic.isEmpty := by rw [hrik_eq]; exact hrik_ne0
    have hrik_dec : decodeIdentityKey sd''.remoteIdentityPublic = .ok tr.remoteIdentityKey := by rw [hrik_eq]; exact hrik_dec0
    have hrik_63 : sd''.remoteIdentityPublic.length < 2 ^ 63 := by rw [hrik_eq]; exact htry_bnd.2.1
    sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block remotePtr dqR rName rDev32) (CliAddressOwn m.Block remotePtr dqR rName rDev)]
    sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block localPtr dqL lName lDev32) (CliAddressOwn m.Block localPtr dqL lName lDev)]
    sep_rw [cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev]
    sep_rw [peek_pollReadyVec_some m.Block (spF + 0x4d0#64) pt]
    rw [← shiftAtomPl_symAddr_apply (pl := pl) (parentId := decryptSignalAtom.id) (subId := decWin0690Atom.id) (startOff := 0x0690) (sym := maxLogLevelFilterSym)]
    dsimp only [maxLogLevelFilterSym]; sym_steps 2; sym_branch _hne2; sym_steps 5; sym_branch _hlog_lo
    exit_dec_sub pl ctx 0x07bc#64; sym_bind_regs r07bc
    sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x4d0#64) .full resultOkNeg2Word) (PollReadyVecResultOwn m.Block (spF + 0x4d0#64) (some pt))]
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    exact Reaches.mono_pre (by dsimp only [DecSpillSlots, DecClosureEnv, spF]; sep_perm)
      (dec_store_tail_from_07bc m hproto hs (rb := r07bc) (pa := pa1) (sa := sa1) (paOrig := paOrig) (saOrig := saOrig)
        (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (msgVer32 := msgVer32) (dqR := dqR) (dqFs := dqFs) (entries := entries)
        (rName := rName) (rDev := rDev) (chIdOwn := chIdOwn) (chIdPeers := chIdPeers) (chSess := chSess)
        (sd := sd) (sd'' := sd'') (pt := pt) (remoteIk := tr.remoteIdentityKey)
        (Frame := (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl)
        hpl hctx hm hsp0 hf_le (nat_rem_store_tail hrem) hsret_al hsret_48 hrem_ne hrem_al hid_80 hrName_le
        hdvr_id hch_peers hch_sess (hser_all pt sd'' _ htd) hrik_ne hrik_dec hrik_63 hset
        (nat_le_after_sub_max_r hpa hpa1) (nat_le_after_sub_max_r hsa hsa1)
        (nat_orig_after_sub_max_r hpa_orig hpa1) (nat_orig_after_sub_max_r hsa_orig hsa1)
        rfl rfl rfl (simdV10To15Eq_upd hs1)
        (by cases hpeer : evalPeerIdentity entries chIdPeers rName with
            | none =>
              have hsub_err : subRes = .err := by dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]
              intro pa2 sa2 hpa2 hsa2; exact dec_restore_remote_err hsub_err hpa2 hsa2
            | some peerOpt =>
              let trusted := match peerOpt with | none => true | some known => known == tr.remoteIdentityKey
              change (if (!trusted) = true then _ else _)
              cases htr : trusted with
              | false =>
                have hnt : (!trusted) = true := by rw [htr]; rfl
                have hsub_err : subRes = .err := by
                  dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]; dsimp only
                  change (if (!trusted) = true then _ else _) = _; rw [hnt]; rfl
                simp only [Bool.not_false, ↓reduceIte]
                intro pa2 sa2 hpa2 hsa2; exact dec_restore_remote_err hsub_err hpa2 hsa2
              | true =>
                have hnt : (!trusted) = false := by rw [htr]; rfl
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hsess : sops.sessEnc [] (some sd'') with
                | none =>
                  have hsub_err : subRes = .err := by
                    dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]; dsimp only
                    change (if (!trusted) = true then _ else _) = _; rw [hnt]; simp only [Bool.false_eq_true, ↓reduceIte, hsess]
                  intro pa2 sa2 _ _ hpa2 hsa2; exact dec_restore_remote_err hsub_err hpa2 hsa2
                | some serBs =>
                  have hsub_ok : subRes = .ok (pt, chIdOwn, dirUpsert chIdPeers rName tr.remoteIdentityKey.publicKey.serialize,
                      dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
                    dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]; dsimp only
                    change (if (!trusted) = true then _ else _) = _; rw [hnt]; simp only [Bool.false_eq_true, ↓reduceIte, hsess]
                  intro pa2 sa2 hpa2 hsa2
                  let rest := PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                    CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                      (dirUpsert chIdPeers rName tr.remoteIdentityKey.publicKey.serialize) ∗
                    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
                    CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2
                  refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
                    (CliAddressRef m.Block remotePtr dqR rName rDev ∗
                      (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev)) ∗ rest) ?_
                  exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _))
                    (Entails.trans (by dsimp only [rest]; sep_perm)
                      (decSignalPost_ok (np' := np') (tp' := tp') (pa := pa2) (sa := sa2) hsub_ok hpa2 hsa2))))

set_option maxHeartbeats 400000 in
private theorem dec_loaded_step_to_branch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {rem prevCap : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr prevBuf wOpt0 : BitVec 64}
    {dqSm : Dfrac} {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {bs336 : List (BitVec 8)} {curr : Option ProtoSessionData}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64) (hrem : 16 ≤ rem) (hsm_ne : smPtr ≠ 0#64)
    (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63) (hpv_ne : prevBuf ≠ 0#64)
    (hpv_al : prevBuf.toNat % 8 = 0) (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64) (hl336 : bs336.length = 336)
    (hsp : rb.sp = spF) (hx20 : rb.x20 = BitVec.ofNat 64 prevCap) (hx21 : rb.x21 = 0#64)
    (hx23 : rb.x23 = spF + 0x610#64) (hx25 : rb.x25 = prevBuf) (hx27 : rb.x27 = sretPtr) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ (isNone : Bool) (rOut : MachineRegs),
      ((wOpt0 + 1#64 == 0#64) = isNone) → rOut.sp = spF → rOut.x23 = spF + 0x610#64 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if isNone then 0x0858#64 else 0x0200#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
          DecSpillSlots spF sretPtr localPtr smPtr (sm.messageVersion.zeroExtend 32) ∗
          DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
          ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
          DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x890 ∗
          DecSavedRegs (spF + 0xea0#64) rb0 ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) post) :
    let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x013c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x28 ∗ ptsTo (spF + 0x348#64) .full (bs348.drop 36) ∗
        Words36At (spF + 0x480#64) (bs348.take 36) ∗ ptsToUninit (spF + 0x4a4#64) 0x16c ∗
        ptsToUninit (spF + 0x610#64) 0x890 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
        ((ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) -∗
          OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) post := by
  intro bs348; have _ := hsp_al; have _ := hf_bnd; have _ := hrem; have _ := hsm_ne
  have hpv_cap : IsVecCapWord (BitVec.ofNat 64 prevCap) := by
    have htn : (BitVec.ofNat 64 prevCap).toNat = prevCap := Nat.mod_eq_of_lt (by omega)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have ht := congrArg BitVec.toNat h <;> rw [htn] at ht
    · rw [show vecNoneNicheWord.toNat = 2 ^ 64 - 1 by decide] at ht; omega
    · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at ht; omega
    · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
  have hpv_ne123 := isVecCapWord_ne_neg123 hpv_cap
  split_seg spF [0x58, 8, 0x18, 8, 0x18, 8, 4, 4, 0x18]
  split_seg (spF + 0x140#64) [16, 4, 16, 16, 4, 312, 0x50]
  split_seg (spF + 0x4a4#64) [0x12c, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8]
  rw [decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
  sep_rw [signalMessage_peek_ver m.Block smPtr dqSm sm smAddrs]; sym_open_inv as ⟨hsm_120⟩
  have _ : (smPtr + 0x70#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
  dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_decSub decWin0000Atom 0x0000 0x013c hpl hctx decWin0000Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin0000Atom.id 0x1a4
  have hr : rb = { rb with sp := spF, x20 := BitVec.ofNat 64 prevCap, x21 := 0#64, x23 := spF + 0x610#64, x25 := prevBuf, x27 := sretPtr } := by
    cases rb; dsimp only at hsp hx20 hx21 hx23 hx25 hx27 ⊢; rw [hsp, hx20, hx21, hx23, hx25, hx27]
  rw [hr]; sym_steps 1; sym_branch hbr2
  · sym_steps 2; sym_branch hbr1
    · exfalso; exact hpv_ne123.2.2 (beq_iff_eq.mp hbr1)
    · sym_steps 13
      have _ : spF + 0x178#64 ≠ 0#64 := by bv_omega
      have _ : spF + 0x348#64 ≠ 0#64 := by bv_omega
      have _ : (spF + 0x178#64).toNat + 312 ≤ (spF + 0x348#64).toNat := by bv_omega
      have hl348 : bs348.length = 348 := by dsimp only [bs348]; simp [hl336]
      have _ : (bs348.drop 36).length = 312 := by simp [hl348]
      sym_call (liftDecSymOk decWin0000Atom 0x0000 (memcpy_in_rd .full (bs348.drop 36) hpl hctx))
      have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
      have h154_pack : (ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
          ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
          ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0) ∗
          ptsTo (spF + 0x178#64) .full (bs348.drop 36)) =
          (ptsToU32 (spF + 0x154#64) .full 0#32 ∗ ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) := by
        have hw36 := (ptsTo_eq_words36 (spF + 0x154#64) (bs := bs348.take 36) (by simp [hl348])).symm
        dsimp only [Words36At] at hw36; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw36
        rw [← sepConj_assoc, ← sepConj_assoc,
            show ((ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
              ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0)) ∗
              ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0)) =
              (ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
                ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
                ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0)) by sep_perm, hw36]
        have happ := (ptsTo_append (addr := spF + 0x154#64) (dq := .full) (bs1 := bs348.take 36) (bs2 := bs348.drop 36) (by simp [hl348])).symm
        rw [show (bs348.take 36).length = 36 by simp [hl348], List.take_append_drop] at happ
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at happ; rw [happ]; dsimp only [bs348]
        rw [List.append_assoc, ptsTo_append (addr := spF + 0x154#64) (dq := .full) (by simp [hl336]),
            ptsTo_append (addr := (spF + 0x154#64) + BitVec.ofNat 64 (leBytes32 0#32).length) (dq := .full) (by simp [hl336])]
        simp only [show (leBytes32 0#32).length = 4 by simp, show (leBytes64 wOpt0).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd]; rfl
      refine reaches_apply_sub (Entails.of_eq h154_pack) (by dsimp only [ptsToU32, ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
      sym_steps 21
      have hjoin : ∀ (isNone : Bool) (rOut : MachineRegs),
          ((wOpt0 + 1#64 == 0#64) = isNone) → rOut.sp = spF → rOut.x23 = spF + 0x610#64 → SimdV10To15Eq rb0 rOut →
          Reaches onExit (pl.atomAddr decryptSignalAtom.id + if isNone then 0x0858#64 else 0x0200#64)
            (ctx ∗ regsOwn rOut ∗
              ptsTo (spF + 88#64) .full (leBytes64 sretPtr) ∗ ptsTo (spF + 1544#64) .full (leBytes64 0#64) ∗
              ptsTo (spF + 1512#64) .full (leBytes64 smPtr) ∗ ptsTo (spF + 152#64) .full (leBytes64 smPtr) ∗
              ptsTo (spF + 164#64) .full (leBytes32 (sm.messageVersion.zeroExtend 32)) ∗ ptsTo (spF + 120#64) .full (leBytes64 localPtr) ∗
              ptsTo (spF + 1528#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 1488#64) .full (leBytes64 remotePtr) ∗
              ptsTo (spF + 1536#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64))) ∗
              ptsTo (spF + 1520#64) .full (leBytes64 (spF + 1488#64)) ∗ ptsTo (spF + 1504#64) .full (leBytes64 (spF + 1500#64)) ∗
              ptsTo (spF + 1500#64) .full [(BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).truncate 8] ∗
              ptsTo (spF + 320#64) .full (leBytes64 (BitVec.ofNat 64 prevCap) ++ leBytes64 prevBuf) ∗
              ptsTo (spF + 336#64) .full (leBytes32 0#32) ∗ ptsToU32 (spF + 340#64) .full 0#32 ∗
              ptsToU64 (spF + 344#64) .full wOpt0 ∗ ptsTo (spF + 352#64) .full bs336 ∗
              ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion ∗ ptsTo (spF + 840#64) .full (bs348.drop 36) ∗
              ptsToU128 (spF + 1152#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
              ptsToU128 (spF + 1168#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
              ptsToU32 (spF + 1184#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0) ∗
              ptsTo (spF + 192#64) .full (leBytes64 smPtr ++ leBytes64 remotePtr) ∗
              ptsTo (spF + 208#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
              ptsTo (spF + 224#64) .full (leBytes64 (pl.atomAddr ExtDepsStoresLayout.sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
              ptsTo (spF + 240#64) .full (leBytes64 (pl.atomAddr ExtDepsStoresLayout.identityStoreVtAtom.id) ++ leBytes64 (spF + 0xe8f#64)) ∗
              ptsToU64 (spF + 256#64) .full smPtr ∗ ptsToU64 (spF + 264#64) .full remotePtr ∗
              ptsToU64 (spF + 272#64) .full localPtr ∗ ptsToU64 (spF + 280#64) .full sessPtr ∗
              ptsToU64 (spF + 288#64) .full (pl.atomAddr ExtDepsStoresLayout.sessionStoreVtAtom.id) ∗
              ptsToU64 (spF + 296#64) .full idPtr ∗ ptsToU64 (spF + 304#64) .full (pl.atomAddr ExtDepsStoresLayout.identityStoreVtAtom.id) ∗
              ptsToU64 (spF + 312#64) .full (spF + 0xe8f#64) ∗
              (ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion -∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs) ∗
              StackBelow spF rem ∗ ptsToUninit spF 88 ∗ ptsToUninit (spF + 96#64) 24 ∗ ptsToUninit (spF + 128#64) 24 ∗
              ptsToUninit (spF + 160#64) 4 ∗ ptsToUninit (spF + 168#64) 24 ∗ ptsToUninit (spF + 688#64) 80 ∗
              DecWakerCtx spF pl ∗ ptsToUninit (spF + 792#64) 8 ∗ ptsToUninit (spF + 800#64) 40 ∗
              ptsToUninit (spF + 1188#64) 300 ∗ ptsToUninit (spF + 1496#64) 4 ∗ ptsToUninit (spF + 1501#64) 3 ∗
              ptsToUninit (spF + 1552#64) 2192 ∗ DecSavedRegs (spF + 3744#64) rb0 ∗
              (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
              ((ptsToU64 (spF + 344#64) .full wOpt0 ∗ ptsTo (spF + 352#64) .full bs336) -∗ OptSessionStructureOwn m.Block (spF + 344#64) .full curr) ∗
              Frame) post := by
        intro isNone rOut hopt q_sp q_23 hsO
        sep_rw [sepImp_mp_swap (ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion) (SignalMessageOwn m.Block smPtr dqSm sm smAddrs)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) (OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr)]
        refine reaches_apply_sub (Entails.of_eq (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm)
          (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
          (reaches_apply_sub (pack_empty_vecVec_from_parts m.Block (spF + 0x140#64) prevBuf prevCap (by bv_omega) hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd)
            (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x348#64) 312 (bs := bs348.drop 36) (by simp [hl348]) (by sep_frame; exact Entails.rfl)
              (reaches_forget_words36 (spF + 0x480#64) (bs := bs348.take 36) (by simp [hl348])
                (by dsimp only [Words36At, ptsToU32, ptsToU128]; sep_frame; exact Entails.rfl) ?_)))
        merge_seg (spF + 0x320#64) [0x28, 312, 36, 0x12c]
        have htr8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).truncate 8 = 2#8 := rfl
        have htr8_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
        exact Reaches.mono_pre (by dsimp only [DecSpillSlots, DecClosureEnv, DecSpeVecOwn, ptsToU8, ptsToU32, ptsToU64]; rw [htr8, htr8_64]; sep_perm)
          (hk isNone rOut hopt q_sp q_23 hsO)
      sym_branch hopt_none
      · exit_dec_sub pl ctx 0x0858#64; sym_bind_regs r0858
        exact Reaches.mono_pre (by sep_perm) (hjoin true r0858 hopt_none rfl rfl (simdV10To15Eq_upd hs1))
      · exit_dec_sub pl ctx 0x0200#64; sym_bind_regs r0200
        exact Reaches.mono_pre (by sep_perm) (hjoin false r0200 hopt_none rfl rfl (simdV10To15Eq_upd hs1))
  · exfalso; apply hpv_ne123.2.1; have heq : BitVec.ofNat 64 prevCap + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hbr2
    dsimp only [resultOkNeg2Word]; bv_omega

set_option maxHeartbeats 400000 in
theorem dec_loaded_some_from_013c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpool : RatchetSmallPool onExit pl ctx m)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortEnv abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP smP nextP
          dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig prevCap : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr prevBuf wOpt0 : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape bs336 : List (BitVec 8)} {curr : Option ProtoSessionData}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max (208 + m.mallocStackNeed) (max (tryDecryptStackNeed m pops)
      (max 384 (max (160 + m.freeStackNeed) (max pops.callStack (96 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack))))) ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsm_ne : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm_addrs : smAddrs = sm.addresses)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hloc_ne : localPtr ≠ 0#64) (hloc_al : localPtr.toNat % 8 = 0)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63)
    (hpv_ne : prevBuf ≠ 0#64) (hpv_al : prevBuf.toNat % 8 = 0)
    (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64) (hl336 : bs336.length = 336)
    (hwOpt : match curr with | none => wOpt0 = vecNoneNicheWord | some _ => IsVecCapWord wOpt0)
    (hdom_curr : ∀ sd, curr = some sd →
      SessionStructureCloneBounded sd ∧ amortizedSessionClonePhysCost sd ≤ 33554432 ∧
      amortizedSessionCloneSlotsCost sd ≤ 16384 ∧
      (∀ pt sd'' rik, evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape = .ok (pt, sd'', rik) → sops.sessSerBounded [] (some sd'')) ∧
      TryDecryptWithStateBounded F K pops sd sm rName lName tape ∧
      pops.tryDecryptPred sd sm .whisper rName rDev lName lDev tape ∧
      pops.allowSetSessionState ∧
      (∀ selfS tr, pops.trExtract sd selfS = .ok tr → ¬ sd.remoteIdentityPublic.isEmpty ∧ decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey))
    (hpanic_fs : (ratchetDecLoadedEval F K pops sops entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape curr).isPanic = true → dqFs = .full)
    (hpa : SMALL_POOL_ENTRY_PHYS + 33554432 + tryDecryptPhysCost pops sm.ciphertext.length +
      max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa)
    (hsa : SMALL_POOL_ENTRY_SLOTS + 16384 + tryDecryptSlotsCost pops sm.ciphertext.length +
      max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa)
    (hpa_orig : paOrig ≤ pa - (SMALL_POOL_ENTRY_PHYS + 33554432 + tryDecryptPhysCost pops sm.ciphertext.length +
      max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys)))
    (hsa_orig : saOrig ≤ sa - (SMALL_POOL_ENTRY_SLOTS + 16384 + tryDecryptSlotsCost pops sm.ciphertext.length +
      max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots)))
    (hsp : rb.sp = rb0.sp - 3856#64) (hx20 : rb.x20 = BitVec.ofNat 64 prevCap)
    (hx21 : rb.x21 = 0#64) (hx23 : rb.x23 = (rb0.sp - 3856#64) + 0x610#64)
    (hx25 : rb.x25 = prevBuf) (hx27 : rb.x27 = sretPtr) (hsimd : SimdV10To15Eq rb0 rb) :
    let spF := rb0.sp - 3856#64
    let loadedRes := ratchetDecLoadedEval F K pops sops entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape curr
    let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x013c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x28 ∗ ptsTo (spF + 0x348#64) .full (bs348.drop 36) ∗
        Words36At (spF + 0x480#64) (bs348.take 36) ∗ ptsToUninit (spF + 0x4a4#64) 0x16c ∗
        ptsToUninit (spF + 0x610#64) 0x890 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
        ((ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) -∗
          OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap pa sa ∗ (if loadedRes.isPanic then abortEnv else emp))
      (DecExitPost rb0 rem (DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig loadedRes)) := by
  intro spF loadedRes bs348
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine Reaches.mono_pre (by dsimp only [spF, bs348]; sep_perm)
    (dec_loaded_step_to_branch m (rb0 := rb0) (rb := rb) (spF := spF) (rem := rem) (prevCap := prevCap)
      (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (prevBuf := prevBuf) (wOpt0 := wOpt0)
      (dqSm := dqSm) (sm := sm) (smAddrs := smAddrs) (bs336 := bs336) (curr := curr)
      (Frame := ptsToUninit sretPtr 48 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap pa sa ∗ (if loadedRes.isPanic then abortEnv else emp))
      hpl hctx hspF_al hf_bnd (nat_rem16_of_loaded hrem) hsm_ne hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd hl336 hsp hx20 hx21 hx23 hx25 hx27 hsimd
      fun isNone rOut hopt q_sp q_23 hsO => ?_)
  let msgVer32 := sm.messageVersion.zeroExtend 32
  cases isNone with
  | true =>
    cases curr with
    | some sd => exfalso; exact (isVecCapWord_ne_neg123 hwOpt).2.2 (beq_iff_eq.mp hopt)
    | none =>
      have hld_err : loadedRes = .err := rfl
      rw [hld_err]; simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
      exact Reaches.mono_pre (by dsimp only [msgVer32, spF]; sep_perm)
        (dec_fail_from_0858 m (rb := rOut) (pa := pa) (sa := sa) (hasErr := false)
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (msgVer32 := msgVer32) (curr := none)
          (Frame := SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries)
          hpl hctx hproto.maxLogOff hs.runtimeCtx hm hsp0 hf_le (nat_rem_fail_of_loaded hrem) hsret_al hsret_48
          (nat_m17_le_loaded hpa) (nat_m17_le_loaded hsa) q_sp hsO
          fun pa' sa' hpa' hsa' => Entails.trans (by sep_perm)
            (decSignalPost_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess) (np' := nextPtr) (tp' := tape) (pa := pa') (sa := sa') rfl
              (nat_orig_m17_loaded hpa_orig hpa') (nat_orig_m17_loaded hsa_orig hsa')))
  | false =>
    cases curr with
    | none =>
      exfalso
      have hw1 : wOpt0 + 1#64 = 0#64 := by rw [hwOpt]; decide
      exact beq_eq_false_iff_ne.mp hopt hw1
    | some sd =>
      obtain ⟨hcl_bnd, hcl_pa, hcl_sa, hser_all, htry_bnd, htd_pred, hset, hrik_all⟩ := hdom_curr sd rfl
      have hsd_eq := optSessionStructure_some_eq m.Block (spF + 0x158#64) .full sd
      rw [hsd_eq]; dsimp only [DecSpillSlots]
      split_seg spF [8, 0x50]; split_seg (spF + 0x60#64) [8, 0x10]
      split_seg (spF + 0x80#64) [8, 0x10]; split_seg (spF + 0xa8#64) [16, 8]
      split_seg (spF + 0x610#64) [104, 0x4e8, 96, 0x100, 344, 0x88]
      refine Reaches.mono_pre (by dsimp only [msgVer32]; sep_perm)
        (dec_inline_session_clone m hpool hpl hctx hs.runtimeCtx rb0 rOut spF msgVer32 rem pa sa sd
          (ptsToUninit sretPtr 48 ∗ ptsToUninit spF 8 ∗ ptsToU64 (spF + 0x58#64) .full sretPtr ∗
            ptsToUninit (spF + 0x68#64) 0x10 ∗ ptsToU64 (spF + 0x78#64) .full localPtr ∗
            ptsToUninit (spF + 0x88#64) 0x10 ∗ ptsToU64 (spF + 0x98#64) .full smPtr ∗
            ptsToUninit (spF + 0xa0#64) 4 ∗ ptsToUninit (spF + 0xb8#64) 8 ∗
            DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
            RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
            ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
            ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
            DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x678#64) 0x4e8 ∗
            ptsToUninit (spF + 0xbc0#64) 0x100 ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
            fsEntries dqFs entries ∗ (if loadedRes.isPanic then abortEnv else emp))
          (DecExitPost rb0 rem (DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
            dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig loadedRes))
          hspF_al hf_bnd (Nat.le_trans (Nat.le_max_left _ _) hrem) hcl_bnd
          (nat_clone_le_loaded hpa hcl_pa) (nat_clone_le_loaded hsa hcl_sa) q_sp q_23 hsO fun rbCl hcl_sp _ hcl_simd => ?_)
      intro sessVer
      merge_seg spF [8, 0x50]; merge_seg (spF + 0x60#64) [8, 0x10]
      merge_seg (spF + 0x80#64) [8, 0x10]; merge_seg (spF + 0xa8#64) [16, 8]
      merge_seg (spF + 0x610#64) [104, 0x4e8, 96, 0x100]
      rw [← hsd_eq]
      let paCl := pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd
      let saCl := sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd
      cases hver : (sessVer == msgVer32) with
      | false =>
        have hld_err : loadedRes = .err := by
          dsimp only [loadedRes, ratchetDecLoadedEval]
          have hne : ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) != sm.messageVersion.zeroExtend 32) = true := by
            dsimp only [sessVer, msgVer32] at hver; rw [bne, hver]; rfl
          rw [hne]; rfl
        rw [hld_err]; simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
        exact Reaches.mono_pre (by dsimp only [DecSpillSlots, paCl, saCl, spF]; sep_perm)
          (dec_ver_mismatch_at_07e0 m hproto (rb := rbCl) (pa := paCl) (sa := saCl)
            (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
            (msgVer32 := msgVer32) (curr := some sd) (sd' := sd)
            (Frame := SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
              CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
              DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries)
            hpl hctx hs.runtimeCtx hm hsp0 hf_le (nat_rem_try_err (Nat.le_trans (Nat.le_max_right _ _) hrem)) hsret_al hsret_48
            (nat_vm_le_loaded hpa hcl_pa)
            (nat_vm_le_loaded hsa hcl_sa) hcl_sp hcl_simd
            fun pa' sa' hpa' hsa' => Entails.trans (by sep_perm)
              (decSignalPost_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess) (np' := nextPtr) (tp' := tape) (pa := pa') (sa := sa') rfl
                (nat_orig_vm_loaded hpa_orig hcl_pa hpa')
                (nat_orig_vm_loaded hsa_orig hcl_sa hsa')))
      | true =>
        have hld_eq : loadedRes = ratchetDecAfterTryEval sops entries rName rDev chIdOwn chIdPeers chSess
            (evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape) := by
          dsimp only [loadedRes, ratchetDecLoadedEval]
          have hne : ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) != sm.messageVersion.zeroExtend 32) = false := by
            dsimp only [sessVer, msgVer32] at hver; rw [bne, hver]; rfl
          rw [hne]; rfl
        rw [hld_eq, ratchetDecAfterTryEval_isPanic]
        exact Reaches.mono_pre (by dsimp only [DecSpillSlots, paCl, saCl, spF]; sep_perm)
          (dec_try_and_tail_from_0690 m hproto hs habort htry (rb := rbCl) (pa := paCl) (sa := saCl)
            (paOrig := paOrig) (saOrig := saOrig) (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr)
            (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (nextPtr := nextPtr) (msgVer32 := msgVer32)
            (dqSm := dqSm) (dqR := dqR) (dqL := dqL) (dqFs := dqFs) (dqTape := dqTape) (entries := entries)
            (sm := sm) (smAddrs := smAddrs) (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev)
            (chIdOwn := chIdOwn) (chIdPeers := chIdPeers) (chSess := chSess) (tape := tape) (sd := sd)
            hpl hctx hm hsp0 hf_le (Nat.le_trans (Nat.le_max_right _ _) hrem) hsret_al hsret_48 hsm_ne hsm_al hsm_addrs hrem_ne hrem_al
            hloc_ne hloc_al hid_80 hrName_le hdvr_id hch_peers hch_sess hser_all htry_bnd htd_pred hset hrik_all
            (fun hp => hpanic_fs (by change loadedRes.isPanic = true; rw [hld_eq, ratchetDecAfterTryEval_isPanic]; exact hp))
            (nat_try_le_loaded hpa hcl_pa) (nat_try_le_loaded hsa hcl_sa)
            (nat_orig_try_loaded hpa_orig hcl_pa) (nat_orig_try_loaded hsa_orig hcl_sa) hcl_sp hcl_simd)

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt4a

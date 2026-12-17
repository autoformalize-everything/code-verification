/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
import ProofLib.VDec.V2
import ProofLib.IPM
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import GeneratedLean.VDec.CliHandshakeTryDecryptDecomp

/-!
# MAC-Failure `try_decrypt_with_state<Coins>` V2 Contract (`WeakStateTryDecryptErr`)

Proves `try_decrypt_with_state_mac_fail_ok`: on the `Historical/WeakState`
first-attempt decryption path (where `verifyMac` returns `false`),
`try_decrypt_with_state<Coins>` (`tryDecryptWithStateAtom`) returns
`MacFailSpeOwn` (`tag = 24 ≠ 23 DuplicatedMessage`), enabling
`message_decrypt_prekey` to fall back to archived sessions.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeyGenerator
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem Recv spqrDeps spqrHkdfWith recv recvKeyToSalt?)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_5Atom lanon_f338034f43cf1bed19add95adef97012_5AtomId
  lanon_f338034f43cf1bed19add95adef97012_115Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsFillUninitSpec coins_fill_uninit_sym_ok)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (td_ctx_coins td_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero reloc_optChainKey
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len evalIsSelfSend evalDhRatchetStep
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  serializeProtocolAddresses_isSome dhRatchetStep_seed_len_lt
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx td_ctx_code leBytes64_word64_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (serviceIdParse_length_le_1048576)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok)
open GeneratedLean.VDec.CliHandshakeTryDecryptDecomp
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
open scoped BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1

/-! ## Stage 2b: DH Ratchet (`rcs.length < 5`, `create_chain` succeeds) -/

private structure Td2bCtx where
  msgType32 : BitVec 32
  smPtr : BitVec 64
  sretPtr : BitVec 64
  statePtr : BitVec 64
  tr : TripleRatchet (List (BitVec 8))
  sm : SignalMessage
  newPub : PublicKey
  newPriv : PrivateKey
  rk2 : List (BitVec 8)
  sendCk : ChainKey
  recvCk : ChainKey
  prevCtr : BitVec 32
  hrcs_lt5 : tr.ratchet.receiverChains.length < 5

private abbrev Td2bCtx.oldChs (C : Td2bCtx) : List ProtoChainData :=
  C.tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain

private abbrev Td2bCtx.newRc (C : Td2bCtx) : ReceiverChain :=
  ⟨C.sm.senderRatchetKey, some C.recvCk, []⟩

private abbrev Td2bCtx.appendedRcs (C : Td2bCtx) : List ReceiverChain :=
  C.tr.ratchet.receiverChains ++ [C.newRc]

private abbrev Td2bCtx.newRcs (C : Td2bCtx) : List ReceiverChain :=
  C.appendedRcs.drop (C.appendedRcs.length - 5)

private abbrev Td2bCtx.rs' (C : Td2bCtx) : RatchetState :=
  { C.tr.ratchet with
    rootKey := bytesToKey32 C.rk2
    senderChain := some ⟨⟨C.newPub, C.newPriv⟩, C.sendCk⟩
    receiverChains := C.newRcs
    previousCounter := C.prevCtr }

private abbrev Td2bCtx.rckD20 (C : Td2bCtx) : List (BitVec 8) :=
  (keyToBytes32 C.recvCk.key).drop 20 ++ leBytes32 C.recvCk.index

private abbrev Td2bCtx.rckT16 (C : Td2bCtx) : List (BitVec 8) :=
  (keyToBytes32 C.recvCk.key).take 16

private abbrev Td2bCtx.rckMid4 (C : Td2bCtx) : BitVec 32 :=
  word32OfBytesLE (((keyToBytes32 C.recvCk.key).drop 16).take 4) 0

private abbrev Td2bCtx.sckD20 (C : Td2bCtx) : List (BitVec 8) :=
  (keyToBytes32 C.sendCk.key).drop 20 ++ leBytes32 C.sendCk.index

private abbrev Td2bCtx.sckT16 (C : Td2bCtx) : List (BitVec 8) :=
  (keyToBytes32 C.sendCk.key).take 16

private abbrev Td2bCtx.sckMid4 (C : Td2bCtx) : BitVec 32 :=
  word32OfBytesLE (((keyToBytes32 C.sendCk.key).drop 16).take 4) 0

section Stage2b
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
variable {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
variable {pops : CliProtocolModelOps} {abortPre : SepProp}
variable (E : TdEnv (ctx := ctx) m F K pops abortPre)
variable (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
variable (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
  cliHandshakeTryDecryptHints.layout.allocaOffs ab)
include E hab

/-- Shared TR + keypair + chain-key stack slots for `blk 79`, `blk 73`, `blk 72`. -/
private abbrev td2bTrMid (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (C : Td2bCtx) : SepProp :=
  ptsToU32 (ab 0) .full C.msgType32 ∗ ptsToUninit (ab 0 + 52#64) 104 ∗
  ptsTo (ab 0 + 156#64) .full C.rk2 ∗
  ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 C.tr.ratchet.maxForwardJumps) ∗
  ptsToU32 (ab 0 + 196#64) .full C.prevCtr ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
  RustVecU8Own m.Block (ab 0 + 204#64) .full C.tr.pqrState ∗
  IdentityKeyAt (ab 0 + 228#64) .full C.tr.localIdentityKey ∗
  IdentityKeyAt (ab 0 + 260#64) .full C.tr.remoteIdentityKey

private abbrev td2bKeySlots (ab : AllocaId → BitVec 64) (C : Td2bCtx) : SepProp :=
  ptsTo (ab 0 + 996#64) .full C.newPub.bytes.toList ∗
  ptsTo (ab 0 + 1028#64) .full C.newPriv.bytes.toList ∗
  ptsToUninit (ab 0 + 1060#64) 128 ∗
  ptsTo (ab 0 + 1188#64) .full C.rckD20 ∗ ptsTo (ab 0 + 1204#64) .full C.rckT16 ∗
  ptsTo (ab 0 + 1220#64) .full C.sckD20 ∗ ptsTo (ab 0 + 1236#64) .full C.sckT16 ∗
  ptsToUninit (ab 0 + 1252#64) 128

private abbrev td2bOut24 (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (C : Td2bCtx) : SepProp :=
  ptsToUninit (ab 0) 4 ∗
  TripleRatchetOwn m.Block (ab 0 + 28#64) .full { C.tr with ratchet := C.rs' } ∗
  ptsToUninit (ab 0 + 292#64) 368 ∗
  ptsTo (ab 0 + 660#64) .full C.rckD20 ∗ ptsTo (ab 0 + 676#64) .full C.rckT16 ∗
  ptsToUninit (ab 0 + 692#64) 688

private abbrev td2bWp24 (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps) (ab : AllocaId → BitVec 64)
    (retPost tailPost : List VDec.IR.Val → SepProp) (C : Td2bCtx) : SepProp :=
  tdWp pl m pops ab retPost tailPost 24
    [.i64 (BitVec.zeroExtend 64 C.rckMid4), .i64 C.smPtr,
     .i64 (BitVec.zeroExtend 64 C.msgType32), .i64 C.sretPtr, .i64 C.statePtr]

omit E in
private theorem td_blk79_ok (C : Td2bCtx) (hrk2 : C.rk2.length = 32) :
    (ctx ∗ VecProtoChainOwn m.Block (ab 0 + 28#64) .full (C.newRcs.map .ofReceiverChain) ∗
      td2bTrMid m ab C ∗ ptsToUninit (ab 0 + 292#64) 704 ∗ td2bKeySlots ab C ∗
      (td2bOut24 m ab C -∗ td2bWp24 pl m pops ab retPost tailPost C)) ⊢
    tdWp pl m pops ab retPost tailPost 79
      [.i32 C.sckMid4, .i64 (BitVec.zeroExtend 64 C.rckMid4),
       .i64 C.smPtr, .i64 C.sretPtr, .i64 C.statePtr] := by
  dsimp only [td2bTrMid, td2bKeySlots]
  iStart as [#hctx hrcs [hmt hu52 hrk2p hmfj hpc hu200 hpqr hlik hrik] hu292
    [hnp hns hu1060 hrck0 hrck1 hsck0 hsck1 hu1252] hk24]
  let npb := C.newPub.bytes.toList; let nsb := C.newPriv.bytes.toList
  let sckb := keyToBytes32 C.sendCk.key; let rckb := keyToBytes32 C.recvCk.key
  have hnp32 : npb.length = 32 := C.newPub.bytes.toList_length
  have hns32 : nsb.length = 32 := C.newPriv.bytes.toList_length
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  have hnp_t : (npb.take 16).length = 16 := by simp [hnp32]
  have hnp_d : (npb.drop 16).length = 16 := by simp [hnp32]
  have hns_t : (nsb.take 16).length = 16 := by simp [hns32]
  have hns_d : (nsb.drop 16).length = 16 := by simp [hns32]
  have hs0l : C.sckD20.length = 16 := by simp [Td2bCtx.sckD20, keyToBytes32, leBytes32]
  have hs1l : C.sckT16.length = 16 := by simp [Td2bCtx.sckT16, keyToBytes32]
  have hr0l : C.rckD20.length = 16 := by simp [Td2bCtx.rckD20, keyToBytes32, leBytes32]
  have hr1l : C.rckT16.length = 16 := by simp [Td2bCtx.rckT16, keyToBytes32]
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 996#64) (bs := npb) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 996) (b := 16) (c := 1012) rfl])) with [hnp] as [hnp0 hnp1]
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 1028#64) (bs := nsb) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 1028) (b := 16) (c := 1044) rfl])) with [hns] as [hns0 hns1]
  iDestruct (u_split_l (ab 0), 52, [4, 16, 16, 16, 16, 16, 4, 16]) with [hu52] as
    [hu52a hu56 hu72 hu88 hu104 hu120 hu136 hu140]
  iDestruct (u_split_l (ab 0), 292, [368, 16, 16, 304]) with [hu292] as [hu292a hu660 hu676 hu692a]
  iDestruct (u_split_l (ab 0), 1060, [16, 16, 16, 16, 16, 16, 32]) with [hu1060] as
    [hu1060a hu1076 hu1092 hu1108 hu1124 hu1140 hu1156]
  td_hide hS79 [hrcs hrk2p hmfj hpc hu200 hpqr hlik hrik hu292a hu692a hu1060a hu1156 hu1252 hk24]
  dsimp only [ptsToU32]; wp_steps
  td_ldq 1220, 1236, hs0l, hs1l, [hsck0 hsck1]
  td_ldq 996, 1012, hnp_t, hnp_d, [hnp0 hnp1]
  td_ldq 1028, 1044, hns_t, hns_d, [hns0 hns1]
  td_stq 1076, 1092, [hu1076 hu1092]
  td_ldq 1188, 1204, hr0l, hr1l, [hrck0 hrck1]
  td_stq 1108, 1124, [hu1108 hu1124]
  td_jump cliHandshakeTryDecrypt_ir_79
  td_unhide hS79 [hrcs hrk2p hmfj hpc hu200 hpqr hlik hrik hu292a hu692a hu1060a hu1156 hu1252 hk24]
  td_w128 hu56, hnp_t; td_w128 hu72, hnp_d
  td_w128 hu88, hns_t; td_w128 hu104, hns_d
  td_w128 hu120, hs1l; td_w128 hu140, hs0l
  td_w128 hu660, hr0l; td_w128 hu676, hr1l
  td_rec 4, hmt, hu0_4
  td_recl 16, hnp_t, hnp0, r996; td_recl 16, hnp_d, hnp1, r1012
  td_recl 16, hns_t, hns0, r1028; td_recl 16, hns_d, hns1, r1044
  td_rec 16, hu1076, r1076; td_rec 16, hu1092, r1092
  td_rec 16, hu1108, r1108; td_rec 16, hu1124, r1124; td_rec 16, hu1140, r1140
  td_recl 16, hr0l, hrck0, r1188; td_recl 16, hr1l, hrck1, r1204
  td_recl 16, hs0l, hsck0, r1220; td_recl 16, hs1l, hsck1, r1236
  td_merge 692, [304, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 32, 16, 16, 16, 16, 128],
    [hu692a r996 r1012 r1028 r1044 hu1060a r1076 r1092 r1108 r1124 r1140 hu1156 r1188 r1204 r1220 r1236 hu1252],
    hu692_688
  iMaterialize hu200 as ⟨%pad4, %hpad4, hpad4p⟩
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (28 + 28)) (off2 := 56#64) rfl) with [hu56] as hu56
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (28 + 44)) (off2 := 72#64) rfl) with [hu72] as hu72
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (28 + 60)) (off2 := 88#64) rfl) with [hu88] as hu88
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (28 + 76)) (off2 := 104#64) rfl) with [hu104] as hu104
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (28 + 92)) (off2 := 120#64) rfl) with [hu120] as hu120
  iCombine hu56 hu72 as hpkAll
  iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hnp_t]; bv_omega) (by rw [hnp_t, hnp_d]; omega), List.take_append_drop])) with [hpkAll] as hpkAll
  iCombine hu88 hu104 as hskAll
  iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hns_t]; bv_omega) (by rw [hns_t, hns_d]; omega), List.take_append_drop])) with [hskAll] as hskAll
  iCombine hu120 hu136 hu140 as hckIn
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 120) (b := 16) (c := 136) rfl,
        ← ab_add (ab 0) (a := 120) (b := 20) (c := 140) rfl])) with [hckIn] as hckIn
  iDestruct (pack_ck36_at (ab 0 + 120#64) C.sendCk (ab0_off_bound hab (off := 120) (len := 36) (by omega))) with [hckIn] as hckAll
  iApply hk24; dsimp only [td2bOut24]
  iSplitL [hu0_4]; · iExact hu0_4
  iSplitR [hu292a hu660 hu676 hu692_688]
  · iApply (pack_tripleRatchet_ab0 m.Block ab hab C.tr C.newPub C.newPriv C.rk2 C.sendCk C.newRcs
      C.prevCtr pad4 hrk2 hpad4); iFrame
  · iFrame

private theorem td_blk73_ok (C : Td2bCtx) (hrk2 : C.rk2.length = 32) (newBuf serPtr rcBuf : BitVec 64)
    (rcCap pa4 sa4 : Nat) (hserNz : serPtr ≠ 0#64) (hnb_nz : newBuf ≠ 0#64)
    (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64) (hlt_cap : C.tr.ratchet.receiverChains.length < rcCap)
    (hc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hbnz : rcBuf ≠ 0#64) (hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) :
    (ctx ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (ab 0 + 36#64) .full rcBuf ∗ ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 C.oldChs.length) ∗
      ProtoChainSliceOwn m.Block rcBuf .full C.oldChs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * C.oldChs.length)) (104 * (rcCap - C.oldChs.length)) ∗
      m.Block rcBuf (104 * rcCap) ∗
      OptProtoChainKeyOwn m.Block (ab 0 + 372#64) .full (some (.ofChainKey C.recvCk)) ∗
      ptsTo newBuf .full C.sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
      ptsTo serPtr .full C.sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
      td2bTrMid m ab C ∗ ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 404#64) 592 ∗
      td2bKeySlots ab C ∗ m.Heap pa4 sa4 ∗
      ((td2bOut24 m ab C ∗ m.Heap pa4 sa4) -∗ td2bWp24 pl m pops ab retPost tailPost C)) ⊢
    tdWp pl m pops ab retPost tailPost 73
      [.i64 (BitVec.ofNat 64 C.oldChs.length), .i64 newBuf, .i64 33#64, .i64 serPtr,
       .i32 C.sckMid4, .i64 (BitVec.zeroExtend 64 C.rckMid4),
       .i64 C.smPtr, .i64 C.sretPtr, .i64 C.statePtr] := by
  iStart as [#hctx hcap hbuf hlen hsl hun hblk hckPb hnbBs hnbBlk hserBs hserBlk
    htrMid hu292 hu404 hkeys hheap hk24]
  have hold_len : C.oldChs.length = C.tr.ratchet.receiverChains.length := List.length_map ..
  have hser33 : C.sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [C.sm.senderRatchetKey.bytes.toList_length]
  let elemPtr := rcBuf + BitVec.ofNat 64 (104 * C.oldChs.length)
  have hmadd_eq : rcBuf + BitVec.ofNat 64 C.oldChs.length * BitVec.zeroExtend 64 104#32 = elemPtr := by
    dsimp only [elemPtr]; congr 1; exact mul_104_bv (n := C.oldChs.length) (by omega)
  have helem_bnd : elemPtr.toNat + 104 ≤ 2 ^ 64 := by
    have h2 : elemPtr.toNat = rcBuf.toNat + 104 * C.oldChs.length := by
      dsimp only [elemPtr]; rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hsplit_un : ptsToUninit elemPtr (104 * (rcCap - C.oldChs.length)) =
      (ptsToUninit elemPtr 16 ∗ ptsToUninit (elemPtr + 16#64) 16 ∗ ptsToUninit (elemPtr + 32#64) 16 ∗
        ptsToUninit (elemPtr + 48#64) 16 ∗ ptsToUninit (elemPtr + 64#64) 8 ∗
        ptsToUninit (elemPtr + 72#64) 16 ∗ ptsToUninit (elemPtr + 88#64) 16 ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (C.oldChs.length + 1))) (104 * (rcCap - (C.oldChs.length + 1)))) := by
    have ha104 : elemPtr + BitVec.ofNat 64 104 = rcBuf + BitVec.ofNat 64 (104 * (C.oldChs.length + 1)) := by
      dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by decide),
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [show 104 * (rcCap - C.oldChs.length) = 104 + 104 * (rcCap - (C.oldChs.length + 1)) by omega,
        ptsToUninit_add (by omega), ha104,
        show (104 : Nat) = 16 + (16 + (16 + (16 + (8 + (16 + 16))))) by decide]
    repeat rw [ptsToUninit_add (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  iDestruct (Entails.of_eq hsplit_un) with [hun] as [he0 he16 he32 he48 he64 he72 he88 hunRem]
  iDestruct (reloc_optChainKey m.Block .full (some (.ofChainKey C.recvCk)) (ab 0 + 372#64) (elemPtr + 72#64)
    (by bv_omega)) with [hckPb] as ⟨%ckBs, [%hckBs hckBsP hwandCk]⟩
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 372#64) (bs := ckBs) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl])) with [hckBsP] as [hck0 hck1]
  have hck0l : (ckBs.take 16).length = 16 := by simp [hckBs]
  have hck1l : (ckBs.drop 16).length = 16 := by simp [hckBs]
  iDestruct (Entails.of_eq (congrArg (fun p => ptsToUninit (p + 64#64) 8) hmadd_eq.symm)) with [he64] as he64
  iDestruct (Entails.of_eq (congrArg (fun p => ptsToUninit (p + 72#64) 16) hmadd_eq.symm)) with [he72] as he72
  iDestruct (Entails.of_eq (congrArg (fun p => ptsToUninit (p + 88#64) 16) hmadd_eq.symm)) with [he88] as he88
  td_hide hS73 [hcap hsl hunRem hblk hwandCk hnbBs hnbBlk hserBs hserBlk htrMid hu292 hu404 hkeys hheap hk24]
  dsimp only [ptsToU64]; wp_steps
  iApply (td_storePair64_uninit elemPtr (elemPtr + 8#64) hmadd_eq.symm rfl)
  iFrame [he0]; iIntros [he0a he0b]; wp_steps
  iApply (td_storePair64_uninit (elemPtr + 32#64) (elemPtr + 40#64)
    (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]; exact congrArg (· + 32#64) hmadd_eq.symm) (by bv_omega))
  iFrame [he32]; iIntros [he32a he32b]; wp_steps
  iApply (td_storePair64_uninit (elemPtr + 16#64) (elemPtr + 24#64)
    (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]; exact congrArg (· + 16#64) hmadd_eq.symm) (by bv_omega))
  iFrame [he16]; iIntros [he16a he16b]; wp_steps
  iApply (td_storePair64_uninit (elemPtr + 48#64) (elemPtr + 56#64)
    (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]; exact congrArg (· + 48#64) hmadd_eq.symm) (by bv_omega))
  iFrame [he48]; iIntros [he48a he48b]; wp_steps; wp_branch hz33
  · exfalso; revert hz33; decide
  · td_unhide hS73 [hcap hsl hunRem hblk hwandCk hnbBs hnbBlk hserBs hserBlk htrMid hu292 hu404 hkeys hheap hk24]
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (p + 64#64) .full (leBytes64 0#64)) hmadd_eq)) with [he64] as he64
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (p + 72#64) .full _) hmadd_eq)) with [he72] as he72
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (p + 88#64) .full _) hmadd_eq)) with [he88] as he88
    td_w128 he72, hck0l; td_w128 he88, hck1l
    iCombine he72 he88 as he72All
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hck0l]; bv_omega) (by rw [hck0l, hck1l]; omega), List.take_append_drop])) with [he72All] as he72All
    iApplyWand hwandCk he72All as hckAtElem
    let newCh : ProtoChainData := ProtoChainData.ofReceiverChain C.newRc
    have hpack_ch :
        (((((((((((ptsTo elemPtr .full (leBytes64 33#64) ∗ ptsTo (elemPtr + 8#64) .full (leBytes64 newBuf)) ∗
          ptsTo (elemPtr + 16#64) .full (leBytes64 33#64)) ∗
          ptsTo newBuf .full C.sm.senderRatchetKey.serialize) ∗ m.Block newBuf 33) ∗
          ptsTo (elemPtr + 24#64) .full (leBytes64 0#64)) ∗ ptsTo (elemPtr + 32#64) .full (leBytes64 1#64)) ∗
          ptsTo (elemPtr + 40#64) .full (leBytes64 0#64)) ∗
          ptsTo (elemPtr + 48#64) .full (leBytes64 0#64)) ∗ ptsTo (elemPtr + 56#64) .full (leBytes64 8#64)) ∗
          ptsTo (elemPtr + 64#64) .full (leBytes64 0#64)) ∗
          OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey C.recvCk))) ⊢
        ProtoChainOwn m.Block elemPtr .full newCh := by
      iStart as [[[[[[[[[[[he0a he0b] he16a] hnbBs] hnbBlk] he16b] he32a] he32b] he48a] he48b] he64] hckE]
      dsimp only [ProtoChainOwn, newCh, ProtoChainData.ofReceiverChain, Td2bCtx.newRc]
      iSplit; · exact helem_bnd
      iSplitL [he0a he0b he16a hnbBs hnbBlk]
      · dsimp only [RustVecU8Own, ptsToU64]; iExists 33, newBuf
        iSplit; · exact ⟨by omega, by omega, by decide, hnb_nz, by omega⟩
        rw [hser33]; simp only [Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte]; iFrame
      · iSplitL [he16b he32a he32b]
        · dsimp only [RustVecU8Own, ptsToU64]; iExists 0, 1#64
          iSplit; · exact ⟨by bv_omega, by decide, by decide, by decide, by decide⟩
          simp only [List.length_nil, ↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; iFrame
        · iSplitL [he48a he48b he64]
          · dsimp only [VecProtoMessageKeyOwn, ptsToU64]; iExists 0, 8#64
            iSplit; · exact ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩
            simp only [↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; iFrame
          · dsimp only [Option.map]; iExact hckE
    iCombine he0a he0b he16a hnbBs hnbBlk he16b he32a he32b he48a he48b he64 hckAtElem as hchIn
    iDestruct (hpack_ch) with [hchIn] as hchOut
    iCombine hsl hchOut as hslIn
    iDestruct (protoChainSlice_append_singleton m.Block C.oldChs rcBuf newCh (by omega)) with [hslIn] as hslApp
    td_recl 16, hck0l, hck0, r372; td_recl 16, hck1l, hck1, r388
    iDestruct (u_merge_ab (k := 32) rfl rfl) with [r372 r388] as hu372_32
    td_recl 33, hser33, hserBs, hserUn
    td_hide hF74 [hcap hbuf hlen hslApp hunRem hblk htrMid hu292 hu372_32 hu404 hkeys hk24]
    wp_steps
    td_dealloc serPtr, 33, pa4, sa4, hserNz, [hserUn hserBlk hheap]
    td_unhide hF74 [hcap hbuf hlen hslApp hunRem hblk htrMid hu292 hu372_32 hu404 hkeys hk24]
    let appendedChs := C.oldChs ++ [newCh]
    have happ_map : C.appendedRcs.map ProtoChainData.ofReceiverChain = appendedChs := by
      simp [Td2bCtx.appendedRcs, appendedChs, Td2bCtx.oldChs, newCh]
    have happ_len : appendedChs.length = C.oldChs.length + 1 := by simp [appendedChs]
    have hdrop_map : C.newRcs.map ProtoChainData.ofReceiverChain =
        appendedChs.drop (appendedChs.length - 5) := by
      rw [List.map_drop, happ_map,
        show appendedChs.length = C.appendedRcs.length by simp [appendedChs, Td2bCtx.appendedRcs, Td2bCtx.oldChs]]
    iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 44#64) .full (leBytes64 w))
      (show BitVec.ofNat 64 C.oldChs.length + 1#64 = BitVec.ofNat 64 appendedChs.length by rw [happ_len]; bv_omega))) with [hlen] as hlen
    td_hide hS75 [hcap hbuf hslApp hunRem hblk htrMid hu292 hu372_32 hu404 hkeys hheap hk24]
    wp_steps; td_jump cliHandshakeTryDecrypt_ir_74
    wp_steps; wp_branch hlt6
    · td_unhide hS75 [hcap hbuf hslApp hunRem hblk htrMid hu292 hu372_32 hu404 hkeys hheap hk24]
      have hdrop0 : appendedChs.drop (appendedChs.length - 5) = appendedChs := by
        have := C.hrcs_lt5; rw [Nat.sub_eq_zero_of_le (by omega), List.drop_zero]
      have hpack_v : (((((ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
          ptsTo (ab 0 + 36#64) .full (leBytes64 rcBuf)) ∗
          ptsTo (ab 0 + 44#64) .full (leBytes64 (BitVec.ofNat 64 appendedChs.length))) ∗
          ProtoChainSliceOwn m.Block rcBuf .full appendedChs) ∗
          ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (C.oldChs.length + 1))) (104 * (rcCap - (C.oldChs.length + 1)))) ∗
          m.Block rcBuf (104 * rcCap)) ⊢
          VecProtoChainOwn m.Block (ab 0 + 28#64) .full (C.newRcs.map .ofReceiverChain) := by
        iStart as [[[[[hcap hbuf] hlen] hsl] hun] hblk]
        rw [hdrop_map, hdrop0, ← happ_len]; dsimp only [VecProtoChainOwn, ptsToU64]
        iExists rcCap, rcBuf
        iSplit; · exact ⟨ab0_off_bound hab (off := 28) (len := 24) (by omega), by omega, hc63, h104, hbnz, hbal, hbbnd⟩
        have hcne : rcCap ≠ 0 := by omega
        simp only [hcne, ↓reduceIte, happ_len, ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl,
          ab_add (ab 0) (a := 28) (b := 16) (c := 44) rfl]; iFrame
      iCombine hcap hbuf hlen hslApp hunRem hblk as hvIn; iDestruct (hpack_v) with [hvIn] as hvecOut
      td_merge 292, [80, 32, 592], [hu292 hu372_32 hu404], hu292_704
      iApply (td_blk79_ok (ctx := ctx) ab retPost tailPost hab C hrk2)
      iFrame
      iIntros hout; iApply hk24; iFrame
    · exfalso
      have := C.hrcs_lt5
      rw [AtomSep.conditionHolds_CC_subPState, decide_eq_false_iff_not, BitVec.lt_def,
          ofNat64_toNat (by omega)] at hlt6
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hlt6; omega

/-- Helper for the `rawVecGrowOneSpec` + `td_blk73_ok` tail of `td_blk53_ok` (unified across
`rcCap = 0` and `rcCap ≠ 0`), keeping both halves cleanly below default `200000` heartbeats. -/
private theorem td_blk53_grow_ok (C : Td2bCtx) (hrk2 : C.rk2.length = 32) (newBuf serPtr rcBuf : BitVec 64)
    (dqSm : Dfrac) (rcCap pa3 sa3 : Nat) (hserNz : serPtr ≠ 0#64) (hnb_nz : newBuf ≠ 0#64)
    (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64) (heq_c : C.tr.ratchet.receiverChains.length = rcCap)
    (hcap63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (_hbnz : rcBuf ≠ 0#64) (_hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    (hpa3 : pops.callPhys ≤ pa3) (hsa3 : pops.callSlots ≤ sa3) :
    (ctx ∗ ptsTo (ab 0 + 28#64) .full (leBytes64 (BitVec.ofNat 64 rcCap)) ∗
      ptsTo (ab 0 + 36#64) .full (leBytes64 rcBuf) ∗
      ptsTo (ab 0 + 44#64) .full (leBytes64 (BitVec.ofNat 64 C.oldChs.length)) ∗
      (if rcCap = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full C.oldChs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * C.oldChs.length)) (104 * (rcCap - C.oldChs.length)) ∗
        m.Block rcBuf (104 * rcCap)) ∗
      OptProtoChainKeyOwn m.Block (ab 0 + 372#64) .full (some (.ofChainKey C.recvCk)) ∗
      ptsTo newBuf .full C.sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
      ptsTo serPtr .full C.sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
      td2bTrMid m ab C ∗ ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 404#64) 592 ∗
      td2bKeySlots ab C ∗ PublicKeyAt (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey ∗
      m.Heap pa3 sa3 ∗
      (∀ₛ (pa4 sa4 : Nat), ⌜pa3 - pops.callPhys ≤ pa4 ∧ sa3 - pops.callSlots ≤ sa4⌝ -∗
        (td2bOut24 m ab C ∗ PublicKeyAt (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey ∗ m.Heap pa4 sa4) -∗
        td2bWp24 pl m pops ab retPost tailPost C)) ⊢
    tdWp pl m pops ab retPost tailPost 72
      [.i64 (BitVec.ofNat 64 C.oldChs.length), .i64 newBuf, .i64 33#64, .i64 serPtr,
       .i32 C.sckMid4, .i64 (BitVec.zeroExtend 64 C.rckMid4),
       .i64 C.smPtr, .i64 C.sretPtr, .i64 C.statePtr] := by
  iStart as [#hctx hrcCap hrcBuf hrcLen hrcBack hckPb hnbBs hnbBlk hserBs hserBlk
    htrMid hu292 hu404 hkeys hsmPk hheap hk24]
  have hold_len : C.oldChs.length = C.tr.ratchet.receiverChains.length := List.length_map ..
  have hprep :
      (if rcCap = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full C.oldChs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * C.oldChs.length)) (104 * (rcCap - C.oldChs.length)) ∗
        m.Block rcBuf (104 * rcCap)) ⊢
      ∃ₛ (usedBs : List (BitVec 8)) (B_used : SepProp),
        ⌜usedBs.length = 104 * C.oldChs.length ∧
          (∀ dst : BitVec 64, dst.toNat + 104 * C.oldChs.length ≤ 2 ^ 64 →
            (ptsTo dst .full usedBs ∗ B_used ⊢ ProtoChainSliceOwn m.Block dst .full C.oldChs))⌝ ∗
        B_used ∗
        (if rcCap = 0 then emp else ptsTo rcBuf .full usedBs ∗
          ptsToUninit (rcBuf + BitVec.ofNat 64 usedBs.length) (104 * rcCap - usedBs.length) ∗
          m.Block rcBuf (104 * rcCap)) := by
    by_cases hcz : rcCap = 0
    · have hold_nil : C.oldChs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hcz; simp only [↓reduceIte]; iStart as _
      iExists [], emp
      iSplit; · exact ⟨by simp [hold_nil], fun dst _ => by
        rw [hold_nil]; dsimp only [ProtoChainSliceOwn]; rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩
      iFrame
    · simp only [hcz, ↓reduceIte]; iStart as [hsl hun hblk]
      iDestruct (ireloc_protoChainSlice m.Block C.oldChs (by omega) rcBuf) with [hsl] as ⟨%usedBs, %B_used, [%huP husedBs hB_used]⟩
      iExists usedBs, B_used; iSplit; · exact huP
      iDestruct (Entails.of_eq (by
        rw [← huP.1, show 104 * (rcCap - C.oldChs.length) = 104 * rcCap - usedBs.length by omega] :
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * C.oldChs.length)) (104 * (rcCap - C.oldChs.length)) = _)) with [hun] as hun
      iFrame
  iDestruct (hprep) with [hrcBack] as ⟨%usedBs, %B_used, [%huP hB_used hrcBack']⟩
  rcases huP with ⟨husedLen, hpack_used⟩
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 rcBuf))
    (ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl).symm)) with [hrcBuf] as hrcBuf
  td_hide hFrmG [hrcLen hckPb htrMid hu292 hu404 hkeys hsmPk hnbBs hnbBlk hserBs hserBlk hB_used hk24]
  wp_steps
  td_call 14, 1, 0, rawVecGrowOneSpec,
    (E.pext.grow_one_chain_ok (ab 0 + 28#64) rcBuf rcCap usedBs pa3 sa3 (by have := C.hrcs_lt5; omega))
  iSplitL [hrcCap hrcBuf hrcBack' hheap]
  · iSplit; · have := C.hrcs_lt5; exact ⟨rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 28) (len := 16) (by omega),
      by decide, by omega, by omega, by omega, by omega⟩
    dsimp only [ptsToU64]; rw [show ab 0 + 28#64 + 8#64 = ab 0 + BitVec.ofNat 64 (28 + 8) by bv_omega]; iFrame
  · iIntros ⟨%newCap, %newBufG, %pa4, %sa4, [%hgp hcapG hbufG husedG hunG hblkG hheap]⟩
    rcases hgp with ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd', hpa4, hsa4⟩
    wp_steps; td_jump cliHandshakeTryDecrypt_ir_72
    td_unhide hFrmG [hrcLen hckPb htrMid hu292 hu404 hkeys hsmPk hnbBs hnbBlk hserBs hserBlk hB_used hk24]
    iDestruct (Entails.of_eq (congrArg (fun p => ptsToU64 p .full newBufG)
      (ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl))) with [hbufG] as hbufG
    iCombine husedG hB_used as hslIn
    iDestruct (hpack_used newBufG (by omega)) with [hslIn] as hslG
    iDestruct (Entails.of_eq (by
      rw [husedLen, show 104 * newCap - 104 * C.oldChs.length = 104 * (newCap - C.oldChs.length) by omega] :
      ptsToUninit (newBufG + BitVec.ofNat 64 usedBs.length) (104 * newCap - usedBs.length) = _)) with [hunG] as hunG
    iApply (td_blk73_ok E ab retPost tailPost hab C hrk2 newBuf serPtr newBufG newCap pa4 sa4
      hserNz hnb_nz hnb_bnd (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd')
    dsimp only [ptsToU32, ptsToU64]; iFrame
    iIntros [hout hheap]
    iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
    iApply hk24; iSplit; · exact ⟨by omega, by omega⟩
    iFrame

/-- Block-71 tail of `td_blk53_ok`: `ChainKey::to_pb`, capacity branch, and dispatch to
`td_blk73_ok` / `td_blk53_grow_ok`. Keeps both halves cleanly below `200000` heartbeats. -/
private theorem td_blk71_ok (C : Td2bCtx) (hrk2_len : C.rk2.length = 32)
    (newBuf serPtr : BitVec 64) (dqSm : Dfrac) (pa2 sa2 : Nat)
    (hserNz : serPtr ≠ 0#64) (hnb_nz : newBuf ≠ 0#64) (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64)
    (hpa2 : pops.callPhys + mallocPhysCost 32 ≤ pa2)
    (hsa2 : pops.callSlots + mallocSlotsCost 32 ≤ sa2) :
    (ctx ∗ VecProtoChainOwn m.Block (ab 0 + 28#64) .full C.oldChs ∗
      td2bTrMid m ab C ∗ ptsToUninit (ab 0 + 292#64) 80 ∗
      ptsToUninit (ab 0 + 372#64) 32 ∗ ptsToUninit (ab 0 + 404#64) 40 ∗
      ptsToUninit (ab 0 + 444#64) 504 ∗ ChainKeyAt (ab 0 + 948#64) .full C.recvCk ∗
      ptsToUninit (ab 0 + 984#64) 12 ∗ td2bKeySlots ab C ∗
      ptsTo newBuf .full C.sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
      ptsTo serPtr .full C.sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
      PublicKeyAt (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey ∗ m.Heap pa2 sa2 ∗
      (∀ₛ (pa4 sa4 : Nat),
        ⌜pa2 - (pops.callPhys + mallocPhysCost 32) ≤ pa4 ∧
         sa2 - (pops.callSlots + mallocSlotsCost 32) ≤ sa4⌝ -∗
        (td2bOut24 m ab C ∗ PublicKeyAt (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey ∗ m.Heap pa4 sa4) -∗
        td2bWp24 pl m pops ab retPost tailPost C)) ⊢
    tdWp pl m pops ab retPost tailPost 71
      [.i64 newBuf, .i64 33#64, .i64 serPtr, .i32 C.sckMid4,
       .i64 (BitVec.zeroExtend 64 C.rckMid4), .i64 C.smPtr, .i64 C.sretPtr, .i64 C.statePtr] := by
  iStart as [#hctx hrcs htrMid hu292 hu372_32 hu404_40 hu444 hck948 hu984 hkeys
    hnbBs hnbBlk hserBs hserBlk hsmPk hheap hk24]
  td_hide hFCk [hrcs htrMid hu292 hu404_40 hu444 hu984 hkeys hsmPk hnbBs hnbBlk hserBs hserBlk hk24]
  wp_steps
  td_call_sret 6, 1, 0, chainKeyToPbSpec,
    (E.pext.chain_key_to_pb_ok (ab 0 + 372#64) (ab 0 + 948#64) .full C.recvCk pa2 sa2)
  iSplitL [hu372_32 hck948 hheap]
  · iSplit; · exact ⟨rfl, rfl, ab0_off_bound hab (off := 372) (len := 32) (by omega), by omega, by omega⟩
    iFrame
  · iIntros [hckPb hck948 hheap]
    td_unhide hFCk [hrcs htrMid hu292 hu404_40 hu444 hu984 hkeys hsmPk hnbBs hnbBlk hserBs hserBlk hk24]
    dsimp only [ChainKeyAt, ptsToU32]; iDestruct hck948 as [%_h948 hk948 hi948]
    iCombine hk948 hi948 as h948All
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by simp [keyToBytes32]) (by simp [keyToBytes32, leBytes32])])) with [h948All] as h948All
    td_recl 36, (by simp [keyToBytes32, leBytes32] : (keyToBytes32 C.recvCk.key ++ leBytes32 C.recvCk.index).length = 36), h948All, r948
    td_merge 404, [40, 504, 36, 12], [hu404_40 hu444 r948 hu984], hu404_592
    dsimp only [VecProtoChainOwn]
    iDestruct hrcs as ⟨%rcCap, %rcBuf, [%hrcP hrcCap hrcBuf hrcLen hrcBack]⟩
    rcases hrcP with ⟨_, hle_rc, hcap63, h104, hbnz, hbal, hbbnd⟩
    td_ab64 hrcBuf, 28, 8, 36; td_ab64 hrcLen, 28, 16, 44
    let pa3 := pa2 - mallocPhysCost 32; let sa3 := sa2 - mallocSlotsCost 32
    td_hide hS71 [hrcBuf hrcBack hckPb htrMid hu292 hu404_592 hkeys hsmPk hnbBs hnbBlk hserBs hserBlk hheap hk24]
    dsimp only [ptsToU64]; wp_steps; wp_branch hne_cap
    · td_unhide hS71 [hrcBuf hrcBack hckPb htrMid hu292 hu404_592 hkeys hsmPk hnbBs hnbBlk hserBs hserBlk hheap hk24]
      have hlt_c : C.tr.ratchet.receiverChains.length < rcCap := by
        rw [AtomSep.conditionHolds_NE_subPState] at hne_cap
        have hne' : C.oldChs.length ≠ rcCap := by intro heq; rw [heq] at hne_cap; simp at hne_cap
        rw [List.length_map] at hne' hle_rc; omega
      have hcnz : rcCap ≠ 0 := by omega
      simp only [hcnz, ↓reduceIte]; iDestruct hrcBack as [hsl hun hblk]
      iApply (td_blk73_ok E ab retPost tailPost hab C hrk2_len newBuf serPtr rcBuf rcCap pa3 sa3
        hserNz hnb_nz hnb_bnd hlt_c hcap63 h104 hbnz hbal hbbnd)
      dsimp only [ptsToU32, ptsToU64]; iFrame
      iIntros [hout hheap]
      iSpecialize hk24 with pa3; iSpecialize hk24 with sa3
      iApply hk24; iSplit; · exact ⟨by omega, by omega⟩
      iFrame
    · td_unhide hS71 [hrcBuf hrcBack hckPb htrMid hu292 hu404_592 hkeys hsmPk hnbBs hnbBlk hserBs hserBlk hheap hk24]
      have heq_c : C.tr.ratchet.receiverChains.length = rcCap := by
        have := C.hrcs_lt5
        simp only [AtomSep.conditionHolds_NE_subPState, bne, Bool.not_eq_false', beq_iff_eq] at hne_cap
        have ht := congrArg BitVec.toNat hne_cap
        rw [ofNat64_toNat (by rw [List.length_map]; omega), List.length_map, ofNat64_toNat (by omega)] at ht
        exact ht
      iApply (td_blk53_grow_ok E ab retPost tailPost hab C hrk2_len newBuf serPtr rcBuf dqSm rcCap pa3 sa3
        hserNz hnb_nz hnb_bnd heq_c hcap63 h104 hbnz hbal hbbnd (by omega) (by omega))
      dsimp only [ptsToU32, ptsToU64]; simp only [↓reduceIte]; iFrame
      iIntros %pa4 %sa4 %hpa4 hres
      iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
      iApply hk24; iSplit; · exact ⟨by omega, by omega⟩
      iExact hres

private theorem td_blk53_ok (C : Td2bCtx) (hrk2_len : C.rk2.length = 32) (dqSm : Dfrac) (oldSc : SenderChain) (pa1 sa1 : Nat)
    (hprev : C.prevCtr = if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32)
    (hpa1 : pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa1)
    (hsa1 : pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa1) :
    (ctx ∗ ptsToU32 (ab 0) .full C.msgType32 ∗ TdTrMid m.Block (ab 0) C.tr oldSc C.rk2 C.sendCk ∗
      ptsToUninit (ab 0 + 444#64) 504 ∗
      ptsTo (ab 0 + 948#64) .full C.rckT16 ∗ ptsToU32 (ab 0 + 964#64) .full C.rckMid4 ∗
      ptsTo (ab 0 + 968#64) .full C.rckD20 ∗ ptsToUninit (ab 0 + 984#64) 12 ∗
      ptsTo (ab 0 + 996#64) .full C.newPub.bytes.toList ∗ ptsTo (ab 0 + 1028#64) .full C.newPriv.bytes.toList ∗
      ptsTo (ab 0 + 1060#64) .full C.rckD20 ∗ ptsToUninit (ab 0 + 1076#64) 80 ∗ ptsToUninit (ab 0 + 1156#64) 32 ∗
      ptsTo (ab 0 + 1188#64) .full C.rckD20 ∗ ptsTo (ab 0 + 1204#64) .full C.rckT16 ∗
      ptsToUninit (ab 0 + 1220#64) 160 ∗ PublicKeyAt (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey ∗
      m.Heap pa1 sa1 ∗
      (∀ₛ (pa4 sa4 : Nat),
        ⌜pa1 - (pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 ∧
         sa1 - (pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4⌝ -∗
        (td2bOut24 m ab C ∗ PublicKeyAt (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey ∗ m.Heap pa4 sa4) -∗
        td2bWp24 pl m pops ab retPost tailPost C)) ⊢
    tdWp pl m pops ab retPost tailPost 53
      [.i64 C.smPtr, .i64 (BitVec.zeroExtend 64 C.rckMid4), .i64 C.sretPtr, .i64 C.statePtr] := by
  dsimp only [TdTrMid]
  iStart as [#hctx hmt [hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hcc2] hu444 h948 h964 h968
    hu984 hnp hns h1060 hu1076 h1156 h1188 h1204 hu1220 hsmPk hheap hk24]
  td_hide hk24 [hk24]
  let sckb := keyToBytes32 C.sendCk.key
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hser33 : C.sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [C.sm.senderRatchetKey.bytes.toList_length]
  dsimp only [CreateChainResultOwn, ChainKeyAt, ptsToU32]
  iDestruct hcc2 as [%_hcc2P hcct hrk2 [%_hckB hsckK hsckI]]
  td_ab hrk2, 372, 4, 376; td_ab hsckK, 372, 36, 408
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes32 C.sendCk.index))
    (by rw [ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl, ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl]))) with [hsckI] as hsckI
  iDestruct (split_rk32_at (ab 0 + 376#64) C.rk2 hrk2_len) with [hrk2] as [hrk2a hrk2b hrk2c hrk2d]
  td_ab hrk2b, 376, 4, 380; td_ab hrk2c, 376, 12, 388; td_ab hrk2d, 376, 28, 404
  iCombine hsckK hsckI as hsckIn
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 408#64) .full sckb ∗ ptsTo p .full (leBytes32 C.sendCk.index))
    (ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl).symm)) with [hsckIn] as hsckIn
  iDestruct (split_ck36_at (ab 0 + 408#64) C.sendCk) with [hsckIn] as [hsckT hsckM hsckD]
  td_ab hsckM, 408, 16, 424; td_ab hsckD, 408, 20, 428
  dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, ptsToU32]
  iDestruct hosc as [%_h1 ho52 [[%_h2 [%_h3 ho56] [%_h4 ho88]] [%_h5 ho120 ho152]]]
  td_ab ho56, 52, 4, 56
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full _)
    (by rw [ab_add (ab 0) (a := 52) (b := 4) (c := 56) rfl, ab_add (ab 0) (a := 56) (b := 32) (c := 88) rfl]))) with [ho88] as ho88
  td_ab ho120, 52, 68, 120
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full _)
    (by rw [ab_add (ab 0) (a := 52) (b := 68) (c := 120) rfl, ab_add (ab 0) (a := 120) (b := 32) (c := 152) rfl]))) with [ho152] as ho152
  td_recl 32, (by decide : (List.replicate 32 0#8).length = 32), hz32, hu156
  iDestruct (u_split_l (ab 0), 156, [4, 8, 16, 4]) with [hu156] as [hu156a hu160 hu168 hu184]
  iDestruct (u_split_l (ab 0), 1220, [16, 16, 128]) with [hu1220] as [hu1220a hu1236 hu1252]
  have hrk2cl : ((C.rk2.drop 12).take 16).length = 16 := by simp [hrk2_len]
  have hsckTl : C.sckT16.length = 16 := by simp [Td2bCtx.sckT16, keyToBytes32]
  have hsckDl : C.sckD20.length = 16 := by simp [Td2bCtx.sckD20, keyToBytes32, leBytes32]
  td_hide hS53 [hmt hrcs ho52 ho56 ho88 ho120 hmfj hu200 hpqr hlik hrik hu292 hcct hu444
    h948 h964 h968 hu984 hnp hns h1060 hu1076 h1156 h1188 h1204 hu1252 hsmPk hheap hk24]
  wp_steps
  td_stq 1220, 1236, [hu1220a hu1236]
  td_unhide hS53 [hmt hrcs ho52 ho56 ho88 ho120 hmfj hu200 hpqr hlik hrik hu292 hcct hu444
    h948 h964 h968 hu984 hnp hns h1060 hu1076 h1156 h1188 h1204 hu1252 hsmPk hheap hk24]
  td_w128 hu168, hrk2cl; td_w128 hu1220a, hsckDl; td_w128 hu1236, hsckTl
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 196#64) .full (leBytes32 w))
    ((prevCtr_csinc_eq oldSc.chainKey.index).trans hprev.symm))) with [hpc] as hpc
  iCombine hu156a hu160 hu168 hu184 as h156In
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 156) (b := 4) (c := 160) rfl, ← ab_add (ab 0) (a := 156) (b := 12) (c := 168) rfl,
        ← ab_add (ab 0) (a := 156) (b := 28) (c := 184) rfl])) with [h156In] as h156In
  iDestruct (join_rk32_at (ab 0 + 156#64) C.rk2 hrk2_len) with [h156In] as hrk2At156
  td_rec 4, hcct, r372; td_rec 4, hrk2a, r376; td_rec 8, hrk2b, r380
  td_recl 16, hrk2cl, hrk2c, r388; td_rec 4, hrk2d, r404
  td_recl 16, hsckTl, hsckT, r408; td_rec 4, hsckM, r424; td_recl 16, hsckDl, hsckD, r428
  td_merge 372, [4, 4, 8, 16], [r372 r376 r380 r388], hu372_32
  td_merge 404, [4, 16, 4, 16], [r404 r408 r424 r428], hu404_40
  iCombine h948 h964 h968 as h948In
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl, ← ab_add (ab 0) (a := 948) (b := 20) (c := 968) rfl])) with [h948In] as h948In
  iDestruct (pack_ck36_at (ab 0 + 948#64) C.recvCk (ab0_off_bound hab (off := 948) (len := 36) (by omega))) with [h948In] as hck948
  td_rec 4, ho52, r52
  td_recl 32, oldSc.ratchetKey.publicKey.bytes.toList_length, ho56, r56
  td_recl 32, oldSc.ratchetKey.privateKey.bytes.toList_length, ho88, r88
  td_recl 32, (by simp [keyToBytes32] : (keyToBytes32 oldSc.chainKey.key).length = 32), ho120, r120
  td_rec 4, ho152, r152
  td_merge 52, [4, 32, 32, 32, 4], [r52 r56 r88 r120 r152], hu52_104
  td_recl 16, (by simp [Td2bCtx.rckD20, keyToBytes32, leBytes32] : C.rckD20.length = 16), h1060, r1060
  td_merge 1060, [16, 80, 32], [r1060 hu1076 h1156], hu1060_128
  td_hide hFPk [hmt hrcs hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu372_32 hu404_40
    hu444 hck948 hu984 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hk24]
  td_call 13, 1, 2, publicKeySerializeSpec,
    (E.pext.public_key_serialize_ok (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey pa1 sa1)
  iSplitL [hsmPk hheap]
  · iSplit; · exact ⟨rfl, by omega, by omega⟩
    dsimp only [PublicKeyAt]; iFrame
  · iIntros %serPtr %serLen [hsmPk hbox hheap]
    iDestruct (Entails.of_eq (by rfl : BoxSliceRegsOwn m.Block _ _ _ = BoxSliceRegsOwn m.Block serPtr serLen C.sm.senderRatchetKey.serialize)) with [hbox] as hbox
    dsimp only [BoxSliceRegsOwn]; iDestruct hbox as [%hserP hserBack]
    rcases hserP with ⟨_, hserNz, hserBnd, hserLen⟩; rw [hser33] at hserLen hserBnd; subst hserLen
    wp_steps; wp_branch hbit
    · wp_steps; wp_branch hz33
      · exfalso; revert hz33; decide
      · wp_steps; td_noAllocShim
        wp_steps; td_hide hFAl [hFPk hsmPk hserBack]
        td_call 0, 2, 1, tdAllocSpec,
          (td_alloc_ok m 33 1 (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33) E.hpl E.hrt E.hm)
        iSplitL [hheap]
        · iSplit; · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩
          iExact hheap
        · iIntros %newBuf [%hnbP hnbUn hnbBlk hheap]
          iDestruct (Entails.of_eq (rfl : _ = ptsToUninit newBuf 33)) with [hnbUn] as hnbUn
          iDestruct (Entails.of_eq (rfl : _ = m.Block newBuf 33)) with [hnbBlk] as hnbBlk
          rcases hnbP with ⟨hnb_nz, _, hnb_bnd⟩
          wp_steps; wp_branch hnz_b
          · exfalso; rw [beq_iff_eq] at hnz_b; exact hnb_nz hnz_b
          · td_unhide hFAl [hFPk hsmPk hserBack]
            iDestruct (Entails.of_eq (by rw [hser33]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte] :
              (if C.sm.senderRatchetKey.serialize.length = 0 then emp
                else ptsTo serPtr .full C.sm.senderRatchetKey.serialize ∗ m.Block serPtr C.sm.senderRatchetKey.serialize.length) =
              (ptsTo serPtr .full C.sm.senderRatchetKey.serialize ∗ m.Block serPtr 33))) with [hserBack] as [hserBs hserBlk]
            td_hide hFMc [hFPk hsmPk hnbBlk hserBlk hheap]
            wp_steps
            td_call 24, 3, 1, memcpyUninitSpec,
              (td_memcpy_uninit_ok (onExit := onExit) .full C.sm.senderRatchetKey.serialize E.hpl E.hctx)
            iSplitL [hnbUn hserBs]
            · iSplit; · exact ⟨by rw [hser33]; rfl, by simpa using hnb_bnd, by simpa [hser33] using hserBnd⟩
              iFrame
            · iIntros %_mc [hnbBs hserBs %_h]
              iDestruct (Entails.of_eq (rfl : _ = ptsTo newBuf .full C.sm.senderRatchetKey.serialize)) with [hnbBs] as hnbBs
              iDestruct (Entails.of_eq (rfl : _ = ptsTo serPtr .full C.sm.senderRatchetKey.serialize)) with [hserBs] as hserBs
              wp_steps; td_jump cliHandshakeTryDecrypt_ir_66
              td_unhide hFMc [hFPk hsmPk hnbBlk hserBlk hheap]
              td_unhide hFPk [hmt hrcs hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu372_32 hu404_40
                hu444 hck948 hu984 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hk24]
              rw [zext64_trunc32]
              iApply (td_blk71_ok E ab retPost tailPost hab C hrk2_len newBuf serPtr dqSm
                (pa1 - mallocPhysCost 33 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33)
                hserNz hnb_nz (by omega) (by omega) (by omega))
              dsimp only [td2bTrMid, td2bKeySlots, ptsToU32]; iFrame
              iIntros %pa4 %sa4 %hpa4 hres
              td_unhide hk24 [hk24]; iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
              iApply hk24; iSplit; · exact ⟨by omega, by omega⟩
              iExact hres
    · exfalso; revert hbit; decide

private theorem td_blk46_ok (C : Td2bCtx) (dqSm : Dfrac) (oldSc : SenderChain)
    (rk1 raw32 : List (BitVec 8)) (pa sa : Nat) (hrk1 : rk1.length = 32) (hraw32 : raw32.length = 32)
    (hprev : C.prevCtr = if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32)
    (_hpriv_eq : C.newPriv = ⟨clampScalar ⟨raw32, hraw32⟩⟩)
    (hpub_eq : C.newPub = ⟨⟨x25519Pubkey C.newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hcc2 : pops.createChainEval rk1 C.sm.senderRatchetKey C.newPriv = .ok (C.rk2, C.sendCk)) :
    let cl := C.newPriv.bytes.toList
    (ctx ∗ ptsToU32 (ab 0) .full C.msgType32 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full C.oldChs ∗
      OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗ ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 C.tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full C.tr.ratchet.previousCounter ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full C.tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full C.tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full C.tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 72 ∗ ptsToUninit (ab 0 + 444#64) 504 ∗
      ptsTo (ab 0 + 948#64) .full C.rckT16 ∗ ptsToU32 (ab 0 + 964#64) .full C.rckMid4 ∗
      ptsTo (ab 0 + 968#64) .full C.rckD20 ∗ ptsToUninit (ab 0 + 984#64) 12 ∗
      ptsToUninit (ab 0 + 996#64) 64 ∗ ptsTo (ab 0 + 1060#64) .full C.rckD20 ∗
      ptsToUninit (ab 0 + 1076#64) 80 ∗ ptsTo (ab 0 + 1156#64) .full rk1 ∗
      ptsTo (ab 0 + 1188#64) .full C.rckD20 ∗ ptsTo (ab 0 + 1204#64) .full C.rckT16 ∗
      ptsToUninit (ab 0 + 1220#64) 32 ∗ ptsTo (ab 0 + 1252#64) .full cl ∗
      ptsToUninit (ab 0 + 1284#64) 96 ∗ PublicKeyAt (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey ∗
      m.Heap pa sa ∗
      (∀ₛ (pa4 sa4 : Nat),
        ⌜pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 ∧
         sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4⌝ -∗
        (td2bOut24 m ab C ∗ PublicKeyAt (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey ∗ m.Heap pa4 sa4) -∗
        td2bWp24 pl m pops ab retPost tailPost C)) ⊢
    tdWp pl m pops ab retPost tailPost 46
      [.i64 C.smPtr, .i64 C.sretPtr, .i64 (BitVec.zeroExtend 64 C.rckMid4), .i64 C.statePtr] := by
  intro cl
  iStart as [#hctx hmt hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu372 hu444 h948 h964 h968
    hu984 hu996 h1060 hu1076 h1156 h1188 h1204 hu1220 hcl hu1284 hsmPk hheap hk24]
  have hcl32 : cl.length = 32 := C.newPriv.bytes.toList_length
  have hcl_t : (cl.take 16).length = 16 := by simp [hcl32]
  have hcl_d : (cl.drop 16).length = 16 := by simp [hcl32]
  iDestruct (u_split_l (ab 0), 996, [32, 16, 16]) with [hu996] as [hu996_32 hu1028a hu1044]
  td_hide hF46a [hmt hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu372 hu444 h948 h964 h968
    hu984 h1060 hu1076 h1156 h1188 h1204 hu1220 hu1284 hsmPk hheap hk24]
  wp_steps
  td_call_sret 5, 1, 0, privateKeyDerivePubBytesSpec,
    (E.pext.private_key_derive_pub_ok (ab 0 + 996#64) (ab 0 + 1252#64) .full cl)
  iSplitL [hu996_32 hcl]
  · iSplit; · exact ⟨rfl, rfl, hcl32, ab0_off_bound hab (off := 996) (len := 32) (by omega),
      ab0_off_bound hab (off := 1252) (len := 32) (by omega)⟩
    iFrame
  · iIntros [hpub996 hcl]
    iDestruct (Entails.of_eq (by
      rw [ptsTo_split2 (p := ab 0 + 1252#64) (bs := cl) (n := 16) (by omega) (by omega),
          ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl])) with [hcl] as [hcl0 hcl1]
    wp_steps
    td_ldq 1252, 1268, hcl_t, hcl_d, [hcl0 hcl1]
    td_stq 1028, 1044, [hu1028a hu1044]
    td_w128 hu1028a, hcl_t; td_w128 hu1044, hcl_d
    iCombine hu1028a hu1044 as h1028All
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hcl_t]; bv_omega) (by rw [hcl_t, hcl_d]; omega), List.take_append_drop])) with [h1028All] as h1028All
    iCombine hcl0 hcl1 as hclAll
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hcl_t]; bv_omega) (by rw [hcl_t, hcl_d]; omega), List.take_append_drop])) with [hclAll] as hclAll
    td_call 22, 1, 0, x25519Drop32CallSpec, (E.pext.x25519_static_drop_ok (ab 0 + 1252#64) cl)
    iSplitL [hclAll]
    · iSplit; · exact ⟨rfl, hcl32, ab0_off_bound hab (off := 1252) (len := 32) (by omega)⟩
      iExact hclAll
    · iIntros hu1252_32
      td_unhide hF46a [hmt hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu372 hu444 h948 h964 h968
        hu984 h1060 hu1076 h1156 h1188 h1204 hu1220 hu1284 hsmPk hheap hk24]
      have hpriv : ptsTo (ab 0 + 1028#64) .full cl ⊢ PrivateKeyAt (ab 0 + 1028#64) .full C.newPriv :=
        pure_sepConj_intro_left (ab0_off_bound hab (off := 1028) (len := 32) (by omega)) Entails.rfl
      iDestruct (hpriv) with [h1028All] as hpriv1028
      td_hide hFCc [hmt hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu444 h948 h964 h968
        hu984 hpub996 h1060 hu1076 h1188 h1204 hu1220 hu1252_32 hu1284 hk24]
      wp_steps
      td_call_sret 12, 3, 0, rootKeyCreateChainSpec,
        (E.pext.root_key_create_chain_ok (ab 0 + 372#64) (ab 0 + 1156#64) (C.smPtr + 0x38#64)
          (ab 0 + 1028#64) .full dqSm .full rk1 C.sm.senderRatchetKey C.newPriv pa sa)
      iSplitL [hu372 h1156 hsmPk hpriv1028 hheap]
      · iSplit; · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 1156) (by omega), hrk1,
          ab0_off_bound hab (off := 1156) (len := 32) (by omega),
          by have h8 := ab0_align8 hab (off := 372) (by decide) (by omega); omega,
          ab0_off_bound hab (off := 372) (len := 72) (by omega), by omega, by omega⟩
        iFrame
      · iIntros ⟨%pa1, %sa1, [%hp1 hcc2 h1156 hsmPk hpriv1028 hheap]⟩
        dsimp only [PrivateKeyAt]; iDestruct hpriv1028 as [%_h h1028]
        rw [hcc2]; dsimp only [CreateChainResultOwn, ptsToU32]
        iDestruct hcc2 as [%hcc2P hcct hrk2 hsendCk]
        wp_steps; wp_branch hne
        · td_unhide hFCc [hmt hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu444 h948 h964 h968
            hu984 hpub996 h1060 hu1076 h1188 h1204 hu1220 hu1252_32 hu1284 hk24]
          td_merge 1220, [32, 32, 96], [hu1220 hu1252_32 hu1284], hu1220_160
          td_recl 32, hrk1, h1156, r1156
          iDestruct (Entails.of_eq (show ptsTo (ab 0 + 996#64) .full (x25519Pubkey cl) =
            ptsTo (ab 0 + 996#64) .full C.newPub.bytes.toList by rw [hpub_eq]; rfl)) with [hpub996] as hpub996
          have hpack_cc2 : ((ptsTo (ab 0 + 372#64) .full (leBytes32 0#32) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (372 + 4)) .full C.rk2) ∗
              ChainKeyAt (ab 0 + BitVec.ofNat 64 (372 + 36)) .full C.sendCk) ⊢
              CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (C.rk2, C.sendCk)) := by
            dsimp only [CreateChainResultOwn, ptsToU32]; simp only [sepConj_assoc]
            rw [ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl, ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl,
                show BitVec.ofNat 64 (372 + 4) = 376#64 from rfl, show BitVec.ofNat 64 (372 + 36) = 408#64 from rfl]
            exact pure_sepConj_intro_left hcc2P Entails.rfl
          iCombine hcct hrk2 hsendCk as hcc2In; iDestruct (hpack_cc2) with [hcc2In] as hcc2Out
          iApply (td_blk53_ok E ab retPost tailPost hab C hcc2P.2 dqSm oldSc pa1 sa1 hprev (by omega) (by omega))
          dsimp only [TdTrMid]; iFrame
          iIntros %pa4 %sa4 %hp4 hres
          iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
          iApply hk24; iSplit; · exact ⟨by omega, by omega⟩
          iExact hres
        · exfalso; revert hne; decide

omit [SepPersistent ctx] E hab in
private theorem td_blk45_unpack_slots (rk1 : List (BitVec 8)) (recvCk : ChainKey) :
    let rckb := keyToBytes32 recvCk.key
    (CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
      ptsToUninit (ab 0 + 444#64) 936) ⊢
      ⌜rk1.length = 32⌝ ∗
      ptsTo (ab 0 + 372#64) .full (leBytes32 0#32) ∗
      ptsTo (ab 0 + 376#64) .full (leBytes32 (word32OfBytesLE (rk1.take 4) 0)) ∗
      ptsTo (ab 0 + 380#64) .full (leBytes64 (word64OfBytesLE ((rk1.drop 4).take 8) 0)) ∗
      ptsTo (ab 0 + 388#64) .full ((rk1.drop 12).take 16) ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE (rk1.drop 28) 0)) ∗
      ptsTo (ab 0 + 408#64) .full (rckb.take 16) ∗
      ptsTo (ab 0 + 424#64) .full (leBytes32 (word32OfBytesLE ((rckb.drop 16).take 4) 0)) ∗
      ptsTo (ab 0 + 428#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 444#64) 504 ∗ ptsToUninit (ab 0 + 948#64) 16 ∗
      ptsToUninit (ab 0 + 964#64) 4 ∗ ptsToUninit (ab 0 + 968#64) 16 ∗
      ptsToUninit (ab 0 + 984#64) 12 ∗ ptsToUninit (ab 0 + 996#64) 16 ∗
      ptsToUninit (ab 0 + 1012#64) 48 ∗ ptsToUninit (ab 0 + 1060#64) 16 ∗
      ptsToUninit (ab 0 + 1076#64) 80 ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (1380 + 18446744073709551392)) 4 ∗
      ptsToUninit (ab 0 + 1160#64) 8 ∗ ptsToUninit (ab 0 + 1168#64) 16 ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (1380 + 18446744073709551420)) 4 ∗
      ptsToUninit (ab 0 + 1188#64) 16 ∗ ptsToUninit (ab 0 + 1204#64) 16 ∗
      ptsToUninit (ab 0 + 1220#64) 32 ∗ ptsToUninit (ab 0 + 1252#64) 16 ∗
      ptsToUninit (ab 0 + 1268#64) 16 ∗ ptsToUninit (ab 0 + 1284#64) 96 := by
  intro rckb
  iStart as [hcc1 hu444]
  dsimp only [CreateChainResultOwn, ChainKeyAt, ptsToU32]
  iDestruct hcc1 as [%hcc1P hcct hrk1 [%_hckB hrckK hrckI]]
  rcases hcc1P with ⟨_, hrk1⟩
  td_ab hrk1, 372, 4, 376; td_ab hrckK, 372, 36, 408
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes32 recvCk.index))
    (by rw [ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl, ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl]))) with [hrckI] as hrckI
  iDestruct (split_rk32_at (ab 0 + 376#64) rk1 hrk1) with [hrk1] as [hrk1a hrk1b hrk1c hrk1d]
  td_ab hrk1b, 376, 4, 380; td_ab hrk1c, 376, 12, 388; td_ab hrk1d, 376, 28, 404
  iCombine hrckK hrckI as hrckIn
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 408#64) .full rckb ∗ ptsTo p .full (leBytes32 recvCk.index))
    (ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl).symm)) with [hrckIn] as hrckIn
  iDestruct (split_ck36_at (ab 0 + 408#64) recvCk) with [hrckIn] as [hrckT hrckM hrckD]
  td_ab hrckM, 408, 16, 424; td_ab hrckD, 408, 20, 428
  iDestruct (u_split_l (ab 0), 444, [504, 16, 4, 16, 12, 16, 368]) with [hu444] as
    [hu444_504 hu948 hu964 hu968 hu984 hu996 hu1012_368]
  iDestruct (u_split_l (ab 0), 1012, [48, 16, 80, 4, 8, 16, 196]) with [hu1012_368] as
    [hu1012 hu1060 hu1076 hu1156 hu1160 hu1168 hu1184_196]
  iDestruct (u_split_l (ab 0), 1184, [4, 16, 16, 32, 16, 16, 96]) with [hu1184_196] as
    [hu1184 hu1188 hu1204 hu1220 hu1252a hu1268 hu1284]
  iDestruct (Entails.of_eq (congrArg (fun off => ptsToUninit (ab 0 + off) 4)
    (by decide : 1184#64 = BitVec.ofNat 64 (1380 + 18446744073709551420)))) with [hu1184] as hu1184
  iDestruct (Entails.of_eq (congrArg (fun off => ptsToUninit (ab 0 + off) 4)
    (by decide : 1156#64 = BitVec.ofNat 64 (1380 + 18446744073709551392)))) with [hu1156] as hu1156
  iSplit; · exact hrk1
  iFrame

omit [SepPersistent ctx] E hab in
private theorem td_blk45_reclaim_src (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (hrk1 : rk1.length = 32) :
    let rckb := keyToBytes32 recvCk.key
    (((((((ptsTo (ab 0 + 372#64) .full (leBytes32 0#32) ∗
      ptsTo (ab 0 + 376#64) .full (leBytes32 (word32OfBytesLE (rk1.take 4) 0))) ∗
      ptsTo (ab 0 + 380#64) .full (leBytes64 (word64OfBytesLE ((rk1.drop 4).take 8) 0))) ∗
      ptsTo (ab 0 + 388#64) .full ((rk1.drop 12).take 16)) ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE (rk1.drop 28) 0))) ∗
      ptsTo (ab 0 + 408#64) .full (rckb.take 16)) ∗
      ptsTo (ab 0 + 424#64) .full (leBytes32 (word32OfBytesLE ((rckb.drop 16).take 4) 0))) ∗
      ptsTo (ab 0 + 428#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index)) ⊢
      |==> (ptsToUninit (ab 0 + 372#64) 16 ∗ ptsToUninit (ab 0 + 388#64) 16 ∗
        ptsToUninit (ab 0 + 404#64) 40) := by
  intro rckb
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  have hrk1cl : ((rk1.drop 12).take 16).length = 16 := by simp [hrk1]
  have hrckTl : (rckb.take 16).length = 16 := by simp [hrck32]
  have hrckDl : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hrck32, leBytes32]
  iStart as [[[[[[[hcct hrk1a] hrk1b] hrk1c] hrk1d] hrckT] hrckM] hrckD]
  td_rec 4, hcct, r372; td_rec 4, hrk1a, r376; td_rec 8, hrk1b, r380
  td_recl 16, hrk1cl, hrk1c, r388
  td_merge 372, [4, 4, 8], [r372 r376 r380], hu372_16
  td_rec 4, hrk1d, r404; td_recl 16, hrckTl, hrckT, r408
  td_rec 4, hrckM, r424; td_recl 16, hrckDl, hrckD, r428
  td_merge 404, [4, 16, 4, 16], [r404 r408 r424 r428], hu404_40
  iFrame

omit [SepPersistent ctx] E hab in
private theorem td_blk45_join_rk1 (rk1 : List (BitVec 8)) (hrk1 : rk1.length = 32) :
    (((ptsTo (ab 0 + BitVec.ofNat 64 (1380 + 18446744073709551392)) .full
        (leBytes32 (word32OfBytesLE (rk1.take 4) 0)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (948 + 212)) .full
        (leBytes64 (word64OfBytesLE ((rk1.drop 4).take 8) 0))) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (948 + 220)) .full
        (leBytes128 (word128OfBytesLE ((rk1.drop 12).take 16) 0))) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (1380 + 18446744073709551420)) .full
        (leBytes32 (word32OfBytesLE (rk1.drop 28) 0))) ⊢
      ptsTo (ab 0 + 1156#64) .full rk1 := by
  have hrk1cl : ((rk1.drop 12).take 16).length = 16 := by simp [hrk1]
  iStart as [[[hu1156 hu1160] hu1168] hu1184]
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (1380 + 18446744073709551420)) (off2 := 1184#64)) with [hu1184] as hu1184
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (1380 + 18446744073709551392)) (off2 := 1156#64)) with [hu1156] as hu1156
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (948 + 212)) (off2 := 1160#64) rfl) with [hu1160] as hu1160
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (948 + 220)) (off2 := 1168#64) rfl) with [hu1168] as hu1168
  td_w128 hu1168, hrk1cl
  iCombine hu1156 hu1160 hu1168 hu1184 as h1156In
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 1156) (b := 4) (c := 1160) rfl, ← ab_add (ab 0) (a := 1156) (b := 12) (c := 1168) rfl,
        ← ab_add (ab 0) (a := 1156) (b := 28) (c := 1184) rfl])) with [h1156In] as h1156In
  iDestruct (join_rk32_at (ab 0 + 1156#64) rk1 hrk1) with [h1156In] as h
  iExact h

private abbrev blk45_clamp_ops : List VDec.IR.Op :=
  [.pure (.allocaAddr 0 403) [], .load .B8 false false 0,
   .pure (.allocaAddr 0 372) [], .load .B8 false false 0,
   .pure (.const32 0x40#32) [], .pure (.bfm32 0 5) [0, 3],
   .pure (.const32 0xf8#32) [], .pure .and32 [3, 0],
   .pure (.allocaAddr 0 372) [], .store .B8 0 1,
   .pure (.allocaAddr 0 403) [], .store .B8 0 4,
   .pure (.allocaAddr 0 372) [], .loadPairQ 0,
   .pure (.allocaAddr 0 1252) [], .storePairQ 0 2 1]

omit [SepPersistent ctx] E hab in
private theorem td_blk45_clamp_ok (raw32 : List (BitVec 8)) (h32 : raw32.length = 32)
    {env0 : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} :
    let cl := (clampScalar ⟨raw32, h32⟩).toList
    (ptsTo (ab 0 + 372#64) .full raw32 ∗ ptsToUninit (ab 0 + 1252#64) 16 ∗ ptsToUninit (ab 0 + 1268#64) 16 ∗
      ((ptsTo (ab 0 + 372#64) .full (cl.take 16) ∗ ptsTo (ab 0 + 388#64) .full (cl.drop 16) ∗
        ptsTo (ab 0 + 1252#64) .full cl) -∗
        K ([.i64 (ab 0 + 1252#64), .v128 (word128OfBytesLE (cl.drop 16) 0),
            .v128 (word128OfBytesLE (cl.take 16) 0), .i64 (ab 0 + 372#64),
            .i64 (ab 0 + 403#64), .i64 (ab 0 + 372#64),
            .i32 (BitVec.zeroExtend 32 (raw32[0]?.getD 0#8) &&& 0xf8#32), .i32 0xf8#32,
            .i32 ((Arm64.evalBitfield .W32 .BFM ((0x40#32).zeroExtend 64)
              ((BitVec.zeroExtend 32 (raw32[31]?.getD 0#8)).zeroExtend 64) 0 5).truncate 32),
            .i32 0x40#32, .i32 (BitVec.zeroExtend 32 (raw32[0]?.getD 0#8)), .i64 (ab 0 + 372#64),
            .i32 (BitVec.zeroExtend 32 (raw32[31]?.getD 0#8)), .i64 (ab 0 + 403#64)] ++ env0))) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (tdCfg pl m pops) ab blk45_clamp_ops env0 K := by
  intro cl
  have hcl32 : cl.length = 32 := (clampScalar ⟨raw32, h32⟩).toList_length
  have hcl_t : (cl.take 16).length = 16 := by simp [hcl32]
  have hcl_d : (cl.drop 16).length = 16 := by simp [hcl32]
  iStart as [hraw r1252 hu1268 hK]
  td_hide hK [hK]
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split_1_30_1 (ab 0 + 372#64) raw32 h32,
        ab_add (ab 0) (a := 372) (b := 1) (c := 373) rfl, ab_add (ab 0) (a := 372) (b := 31) (c := 403) rfl])) with [hraw] as [hb0 hb1_30 hb31]
  unfold blk45_clamp_ops; wp_steps
  iDestruct (Entails.of_eq (congrArg (fun b => ptsTo (ab 0 + 372#64) .full [b]) (and32_0xf8_clamp (raw32.getD 0 0#8)))) with [hb0] as hb0
  iDestruct (Entails.of_eq (congrArg (fun b => ptsTo (ab 0 + 403#64) .full [b]) (bfm32_0_5_clamp (raw32.getD 31 0#8)))) with [hb31] as hb31
  iCombine hb0 hb1_30 hb31 as hclIn
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 372) (b := 1) (c := 373) rfl, ← ab_add (ab 0) (a := 372) (b := 31) (c := 403) rfl,
        clampScalar_merge_1_30_1 (ab 0 + 372#64) raw32 h32])) with [hclIn] as hcl372
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 372#64) (bs := cl) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl])) with [hcl372] as [hcl372a hcl388]
  td_ldq 372, 388, hcl_t, hcl_d, [hcl372a hcl388]
  iApply (td_storePairQ_split (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl).symm)
  iFrame [r1252 hu1268]; iIntros [h1252a h1268]; wp_steps
  td_w128 h1252a, hcl_t; td_w128 h1268, hcl_d
  iCombine h1252a h1268 as hcl1252
  iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hcl_t]; bv_omega) (by rw [hcl_t, hcl_d]; omega), List.take_append_drop])) with [hcl1252] as hcl1252
  td_unhide hK [hK]; dsimp only [List.cons_append, List.nil_append]; iApply hK; iFrame

private theorem td_blk45_to_24_ok (msgType32 smPtr sretPtr statePtr nextPtr : BitVec 64)
    (dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) (rk2 : List (BitVec 8)) (sendCk : ChainKey)
    (sm : SignalMessage) (tape : List (BitVec 8)) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (h32 : (tape.take 32).length = 32) (hrcs_lt5 : tr.ratchet.receiverChains.length < 5)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcc2 : pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2, sendCk)) :
    (ctx ∗ ptsToUninit (ab 0) 4 ∗ TdTrMid m.Block (ab 0) tr oldSc rk1 recvCk ∗
      ptsToUninit (ab 0 + 444#64) 936 ∗ PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗
      (∀ₛ (rs' : RatchetState) (pa' sa' : Nat),
        ⌜evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs', recvCk) ∧
          pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' ∧
          sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa'⌝ -∗
        (ptsToUninit (ab 0) 4 ∗ TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 688 ∗ PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗ m.Heap pa' sa') -∗
        tdWp pl m pops ab retPost tailPost 24
          [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
           .i64 smPtr, .i64 (BitVec.zeroExtend 64 (msgType32.truncate 32)), .i64 sretPtr, .i64 statePtr])) ⊢
    tdWp pl m pops ab retPost tailPost 45 [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr] := by
  dsimp only [TdTrMid]
  iStart as [#hctx hu0 [hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hcc1] hu444 hsmPk hcoins hheap hk24]
  have htape32 : 32 ≤ tape.length := by rw [List.length_take] at h32; omega
  let rckb := keyToBytes32 recvCk.key
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  iCombine hcc1 hu444 as h45in
  iDestruct (td_blk45_unpack_slots ab rk1 recvCk) with [h45in] as
    [%hrk1 hcct hrk1a hrk1b hrk1c hrk1d hrckT hrckM hrckD hu444_504 hu948 hu964 hu968 hu984 hu996
     hu1012 hu1060 hu1076 hu1156 hu1160 hu1168 hu1184 hu1188 hu1204 hu1220 hu1252a hu1268 hu1284]
  have hrk1cl : ((rk1.drop 12).take 16).length = 16 := by simp [hrk1]
  have hrckTl : (rckb.take 16).length = 16 := by simp [hrck32]
  have hrckDl : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hrck32, leBytes32]
  td_hide hS45 [hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hcct hu444_504 hu984 hu1012
    hu1076 hu1220 hu1268 hu1284 hsmPk hcoins hheap hk24]
  wp_steps
  td_stq 1188, 1204, [hu1188 hu1204]
  td_unhide hS45 [hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hcct hu444_504 hu984 hu1012
    hu1076 hu1220 hu1268 hu1284 hsmPk hcoins hheap hk24]
  iCombine hu1156 hu1160 hu1168 hu1184 as h1156In
  iDestruct (td_blk45_join_rk1 ab rk1 hrk1) with [h1156In] as hrk1At1156
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (676 + 272)) (off2 := 948#64) rfl) with [hu948] as hu948
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (948 + 20)) (off2 := 968#64) rfl) with [hu968] as hu968
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (948 + 48)) (off2 := 996#64) rfl) with [hu996] as hu996
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (948 + 112)) (off2 := 1060#64) rfl) with [hu1060] as hu1060
  iCombine hcct hrk1a hrk1b hrk1c hrk1d hrckT hrckM hrckD as hsrcIn
  iMod (td_blk45_reclaim_src ab rk1 recvCk hrk1) with [hsrcIn] as [hu372_16 r388 hu404_40]
  td_w128 hu968, hrckDl; td_w128 hu1060, hrckDl
  td_w128 hu1188, hrckDl; td_w128 hu948, hrckTl; td_w128 hu1204, hrckTl
  td_rec 16, hu996, r996
  iDestruct (u_merge_ab (k := 64) rfl rfl) with [r996 hu1012] as hu996_64
  td_rec 16, hu1252a, r1252
  td_hide hS45b [hu0 hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_40 hu444_504
    hu948 hu964 hu968 hu984 hu996_64 hu1060 hu1076 hrk1At1156 hu1188 hu1204 hu1220 hu1284 hsmPk hheap hk24]
  iApply (td_storePairQ_split (ab 0 + 372#64) (ab 0 + 388#64) (by rfl) (ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl).symm)
  iFrame [hu372_16 r388]; iIntros [hu372_16 r388]
  td_rec 16, hu372_16, ru372; td_rec 16, r388, ru388
  iDestruct (u_merge_ab (k := 32) rfl rfl) with [ru372 ru388] as hu372_32
  wp_steps
  td_call 26, 2, 1, coinsFillUninitSpec,
    (AbiCallOk.mono_ctx (td_ctx_coins E.hctx)
      (coins_fill_uninit_sym_ok (onExit := onExit) dqTape (ab 0 + 372#64) nextPtr 32 tape E.hpl.coins Entails.rfl))
  iSplitL [hu372_32 hcoins]
  · iSplit; · exact ⟨rfl, rfl, ab0_off_bound hab (off := 372) (len := 32) (by omega)⟩
    iFrame
  · iIntros %_cf [hraw htapeCons hcoinsNext]
    rcases coinsDraw_32_eq htape32 with ⟨hdraw, hmin⟩
    let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, h32⟩⟩
    let cl := newPriv.bytes.toList
    iDestruct (Entails.of_eq (congrArg (ptsTo (ab 0 + 372#64) .full) hdraw)) with [hraw] as hraw
    iDestruct (Entails.of_eq (by
      rw [hmin] : CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32)) =
        CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32))) with [hcoinsNext] as hcoinsNext
    iClear htapeCons
    iApply (td_wpOps_append blk45_clamp_ops [.pure .zext32to64 [52]])
    iApply (td_blk45_clamp_ok ab (tape.take 32) h32)
    iFrame [hraw r1252 hu1268]
    iIntros [hcl372a hcl388 hcl1252]
    dsimp only [List.cons_append, List.nil_append]
    wp_steps; td_jump cliHandshakeTryDecrypt_ir_45
    have hcl32 : cl.length = 32 := newPriv.bytes.toList_length
    td_recl 16, (by simp [hcl32] : (cl.take 16).length = 16), hcl372a, r372a
    td_recl 16, (by simp [hcl32] : (cl.drop 16).length = 16), hcl388, r388a
    iDestruct (u_merge_ab (k := 32) rfl rfl) with [r372a r388a] as hu372_32
    td_unhide hS45b [hu0 hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_40 hu444_504
      hu948 hu964 hu968 hu984 hu996_64 hu1060 hu1076 hrk1At1156 hu1188 hu1204 hu1220 hu1284 hsmPk hheap hk24]
    iDestruct (u_merge_ab (k := 72) rfl rfl) with [hu372_32 hu404_40] as hu372_72
    td_w128 hu948, hrckTl; td_w128 hu968, hrckDl
    let newPub : PublicKey := ⟨⟨x25519Pubkey cl, hs_x25519Pubkey_len _⟩⟩
    let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    let C2 : Td2bCtx :=
      { msgType32 := msgType32.truncate 32, smPtr, sretPtr, statePtr, tr, sm,
        newPub, newPriv, rk2, sendCk, recvCk, prevCtr, hrcs_lt5 }
    iApply (td_blk46_ok E ab retPost tailPost hab C2 dqSm oldSc rk1 (tape.take 32) pa sa
      hrk1 h32 rfl rfl rfl hpa hsa hcc2)
    dsimp only [C2, Td2bCtx.rckT16, Td2bCtx.rckD20, Td2bCtx.rckMid4, Td2bCtx.oldChs, ptsToU32, rckb, cl]; iFrame
    iIntros %pa4 %sa4 %hok [hout hsmPk hheap]
    iSpecialize hk24 with C2.rs'; iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
    iApply hk24
    iSplit
    · refine ⟨?_, hok.1, hok.2⟩
      unfold evalDhRatchetStep; rw [hsc]; dsimp only; rw [hcc1]; dsimp only; rw [dite_eq_left h32]
      dsimp only [C2, Td2bCtx.rs', Td2bCtx.newRcs, Td2bCtx.appendedRcs, Td2bCtx.newRc, newPub, newPriv, prevCtr]
      rw [hcc2]; simp only [hevict, ↓reduceIte]; rfl
    · iFrame

end Stage2b

/-! ## Stages 3 & 4: `consume_message_key`, `spqr::recv` (`ok`), `verifyMac = false` -/

private structure Td34Ctx (pops : CliProtocolModelOps) where
  msgType32 : BitVec 64
  smPtr : BitVec 64
  sretPtr : BitVec 64
  statePtr : BitVec 64
  receiverPtr : BitVec 64
  senderPtr : BitVec 64
  dqS : Dfrac
  dqR : Dfrac
  dqSm : Dfrac
  sm : SignalMessage
  smAddrs : Option (List (BitVec 8))
  smPad : List (BitVec 8)
  senderName : List (BitVec 8)
  senderDev32 : BitVec 32
  recipientName : List (BitVec 8)
  recipientDev32 : BitVec 32
  hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64
  hsender_nz : senderPtr ≠ 0#64
  hsm_nz : smPtr ≠ 0#64
  hsm_al : smPtr.toNat % 8 = 0
  hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64
  hsmPad : smPad.length = 7
  hsm_ser_lo : 8 ≤ sm.serialized.length
  hsm_ser_hi : sm.serialized.length < 2 ^ 58
  hsm_addrs : smAddrs = sm.addresses
  hsm_pqr : sm.pqRatchet.length ≤ 2097152
  hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true
  hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true
  hvm : pops.allowSignalMsgVerifyMac

private abbrev Td34Ctx.serAddrs {pops : CliProtocolModelOps} (C : Td34Ctx pops) : Option (List (BitVec 8)) :=
  serializeProtocolAddresses uuidTryParse C.senderName C.senderDev32 C.recipientName C.recipientDev32

private structure MkgPack (ab : AllocaId → BitVec 64) where
  mkgPtr : BitVec 64
  mkg : MessageKeyGenerator
  mkgCap : Nat
  pad4 : List (BitVec 8)
  tail52 : List (BitVec 8)
  q0 : List (BitVec 8)
  q1 : List (BitVec 8)
  q2 : List (BitVec 8)
  q3 : List (BitVec 8)
  hmkg_seed_lt : mkg.seed.length < 2 ^ 61
  hp4 : pad4.length = 4
  ht52 : tail52.length = 52
  hmkg_le : mkg.seed.length ≤ mkgCap
  hmkg_63 : mkgCap < 2 ^ 63
  hmkg_nz : mkgPtr ≠ 0#64
  hmkg_bnd : mkgCap ≠ 0 → mkgPtr.toNat + mkgCap ≤ 2 ^ 64
  hq0 : q0.length = 16
  hq1 : q1.length = 16
  hq2 : q2.length = 16
  hq3 : q3.length = 16
  hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0)
  hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
    ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
    (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
     ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3)

section Stage34
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
variable {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
variable {pops : CliProtocolModelOps} {abortPre : SepProp}
variable (E : TdEnv (ctx := ctx) m F K pops abortPre)
variable (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
variable (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
  cliHandshakeTryDecryptHints.layout.allocaOffs ab)
include E hab

private abbrev td34MacFailPost (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (retPost : List VDec.IR.Val → SepProp) (C : Td34Ctx pops) (pa0 sa0 costP costS : Nat) : SepProp :=
  ∀ₛ pa' sa' : Nat, ⌜pa0 - costP ≤ pa' ∧ sa0 - costS ≤ sa'⌝ -∗
    (MacFailSpeOwn m.Block C.sretPtr ∗
      ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗
      ProtocolAddressOwn m.Block C.receiverPtr C.dqR C.recipientName C.recipientDev32 ∗
      SignalMessageOwn m.Block C.smPtr C.dqSm C.sm C.smAddrs ∗
      m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []

private abbrev td34SpqrPost (pl : LinkPlacement) (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (retPost : List VDec.IR.Val → SepProp) (C : Td34Ctx pops) (pa0 sa0 costP costS : Nat) : SepProp :=
  ∀ₛ pa' sa' : Nat, ⌜pa0 - costP ≤ pa' ∧ sa0 - costS ≤ sa'⌝ -∗
    (MacFailSpeOwn m.Block C.sretPtr ∗
      ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗
      ProtocolAddressOwn m.Block C.receiverPtr C.dqR C.recipientName C.recipientDev32 ∗
      SignalMessageOwn m.Block C.smPtr C.dqSm C.sm C.smAddrs ∗
      SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []

private abbrev td34TrParts (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) : SepProp :=
  RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
  RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
  IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
  IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey

private abbrev td34MkgSlots (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (M : MkgPack ab) : SepProp :=
  ptsTo (ab 0 + 1076#64) .full M.q0 ∗ ptsTo (ab 0 + 1092#64) .full M.q1 ∗
  ptsTo (ab 0 + 1108#64) .full M.q2 ∗ ptsTo (ab 0 + 1124#64) .full M.q3 ∗
  ptsToUninit (ab 0 + 1140#64) 112 ∗
  (if M.mkgCap = 0 then emp else ptsTo M.mkgPtr .full M.mkg.seed ∗
    ptsToUninit (M.mkgPtr + BitVec.ofNat 64 M.mkg.seed.length) (M.mkgCap - M.mkg.seed.length) ∗
    m.Block M.mkgPtr M.mkgCap)

private theorem td_blk56_ok (msgType32 : BitVec 32) (sretPtr spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrState : List (BitVec 8))
    (spqrCap pa5 sa5 : Nat) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63) (hspqr_nz : spqrPtr ≠ 0#64)
    (hpa5 : mallocPhysCost 23 ≤ pa5) (hsa5 : mallocSlotsCost 23 ≤ sa5) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToU32 (ab 0) .full msgType32 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗
      ptsTo (ab 0 + 12#64) .full (leBytes64 spqrPtr) ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      td34TrParts m ab tr rs2 ∗ ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 1008 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap) ∗ m.Heap pa5 sa5 ∗
      ((MacFailSpeOwn m.Block sretPtr ∗
        m.Heap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWp pl m pops ab retPost tailPost 56 [.i64 (BitVec.ofNat 64 spqrCap), .i64 sretPtr] := by
  dsimp only [td34TrParts]
  iStart as [#hctx hsret hmt r4 h12 r20 [hrs2 hpqr hlik hrik] hu292_80 hu372_1008 hspBack hheap hret]
  have hsym42 : (tdCfg pl m pops).symAddr 42 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId := BitVec.add_zero _
  td_hide hF56 [hsret hmt r4 h12 r20 hrs2 hpqr hlik hrik hu292_80 hu372_1008 hspBack hret]
  wp_steps; td_noAllocShim; wp_steps
  td_call 0, 2, 1, tdAllocSpec, (td_alloc_ok m 23 1 pa5 sa5 E.hpl E.hrt E.hm)
  iSplitL [hheap]
  · iSplit; · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, hpa5, hsa5⟩
    iExact hheap
  · iIntros %buf23 [%hbufP hbufUn hbufBlk hheap]
    rcases hbufP with ⟨hbuf_nz, _, hbuf_bnd⟩
    wp_steps; wp_branch hbufz
    · exfalso; rw [beq_iff_eq] at hbufz; exact hbuf_nz hbufz
    · td_unhide hF56 [hsret hmt r4 h12 r20 hrs2 hpqr hlik hrik hu292_80 hu372_1008 hspBack hret]
      let bs23 := lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes
      have hbs23 : bs23.length = 23 := by decide
      have h23_16 : (bs23.take 16).length = 16 := by simp [hbs23]
      have h23_8 : (bs23.drop 15).length = 8 := by simp [hbs23]
      iDestruct (E.rodata5) with [#hctx] as #hrod5
      have hrod_lo : ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded bs23 ⊢
          ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded (bs23.take 16) := by
        rw [ptsTo_split2 (bs := bs23) (n := 16) (by omega) (by omega)]; iStart as [h _]; iExact h
      have hrod_hi : ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded bs23 ⊢
          ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId + 15#64) .discarded (bs23.drop 15) := by
        rw [ptsTo_split2 (bs := bs23) (n := 15) (by omega) (by omega)]; iStart as [_ h]; iExact h
      iDestruct (hrod_lo) with [#hrod5] as #hrodLo; iDestruct (hrod_hi) with [#hrod5] as #hrodHi
      iDestruct (u_split_l (ab 0), 292, [40, 8, 8, 8, 1, 15]) with [hu292_80] as [hu292a hu332 hu340 hu348 hu356 hu357]
      iDestruct (u_split_ab0 (p := buf23) (k := 23) (m := 16) (n := 7) rfl) with [hbufUn] as [hbuf16 hbuf7]
      td_hide hS57 [hsret r4 h12 r20 hrs2 hpqr hlik hrik hu292a hu357 hu372_1008 hspBack hbufBlk hheap hret]
      wp_steps; rw [hsym42]; wp_steps
      td_st64 332, 340, [hu332 hu340]
      td_w128 hbuf16, h23_16
      iDestruct (Entails.of_eq (ptsTo_split2 (p := buf23) (bs := bs23.take 16) (n := 15) (by omega) (by omega))) with [hbuf16] as [hbuf15 hbufB15]
      td_recl 1, (by simp [hbs23] : ((bs23.take 16).drop 15).length = 1), hbufB15, hbuf1u
      iCombine hbuf1u hbuf7 as hbuf8u; iDestruct (u_merge_l buf23, 15, [1, 7]) with [hbuf8u] as hbuf8u
      dsimp only [ptsToU32]; wp_steps
      td_unhide hS57 [hsret r4 h12 r20 hrs2 hpqr hlik hrik hu292a hu357 hu372_1008 hspBack hbufBlk hheap hret]
      iCombine hbuf15 hbuf8u as hbufFull
      iDestruct (Entails.of_eq (by
        rw [leBytes64_word64_exact h23_8, List.take_take, Nat.min_eq_left (by decide),
            ptsTo_join_step (by simp [hbs23]) (by simp [hbs23]), List.take_append_drop] :
        (ptsTo buf23 .full ((bs23.take 16).take 15) ∗ ptsTo (buf23 + 15#64) .full (leBytes64 (word64OfBytesLE (bs23.drop 15) 0))) =
        ptsTo buf23 .full bs23)) with [hbufFull] as hbufFull
      iMaterialize hu357 as ⟨%pad15, %hpad15, hpad15p⟩
      iCombine hu356 hpad15p as h356_16
      iDestruct (Entails.of_eq (ptsTo_join_step (by simp) (by simp [hpad15]) :
        _ = ptsTo (ab 0 + 356#64) .full (msgType32.truncate 8 :: pad15))) with [h356_16] as h356_16
      iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 buf23)) (ab_add (ab 0) (a := 332) (b := 8) (c := 340) rfl).symm)) with [hu340] as hu340
      iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full _) (ab_add (ab 0) (a := 332) (b := 16) (c := 348) rfl).symm)) with [hu348] as hu348
      have hvec23 : ((((ptsTo (ab 0 + 332#64) .full (leBytes64 (BitVec.zeroExtend 64 23#32)) ∗
          ptsTo (ab 0 + 332#64 + 8#64) .full (leBytes64 buf23)) ∗
          ptsTo (ab 0 + 332#64 + 16#64) .full (leBytes64 (BitVec.zeroExtend 64 23#32))) ∗
          ptsTo buf23 .full bs23) ∗ m.Block buf23 23) ⊢ RustVecU8Own m.Block (ab 0 + 332#64) .full bs23 := by
        iStart as [[[[h0 h1] h2] hbs] hblk]; dsimp only [RustVecU8Own, ptsToU64]; iExists 23, buf23
        iSplit; · exact ⟨ab0_off_bound hab (off := 332) (len := 24) (by omega), by omega, by decide, hbuf_nz, hbuf_bnd⟩
        simp only [hbs23, Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte,
          show BitVec.zeroExtend 64 23#32 = 23#64 from rfl]; iFrame
      iCombine hu332 hu340 hu348 hbufFull hbufBlk as hv23In; iDestruct (hvec23) with [hv23In] as hv23Out
      iCombine hv23Out h356_16 as hspeIn
      have hspe24 := spe_macFail_wand m.Block (ab 0 + 332#64) sretPtr bs23 (msgType32.truncate 8 :: pad15) hsret48 (by simp [hpad15])
      rw [ab_add (ab 0) (a := 332) (b := 24) (c := 356) rfl] at hspe24
      iDestruct (hspe24) with [hspeIn] as ⟨%t40, [%ht40 ht40p hwand24]⟩
      td_rec 4, hmt, r0
      td_merge0 4, [8], [r0 r4], hu0_12
      have htag24 : (0x18#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64 = speTagBaseWord + 24#64 := by decide
      wp_branch hspz
      · have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hspz)
        have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
          tr rs2 spqrState t40 spqrCap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ht40 hspqr_le hspqr_nz
        simp only [hc0, ↓reduceIte] at hf ⊢; rw [htag24]; iApply (hf); dsimp only [ptsToU64]; iFrame
      · have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspz
        have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
          tr rs2 spqrState t40 spqrCap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ht40 hspqr_le hspqr_nz
        simp only [hcnz, ↓reduceIte] at hf ⊢; iDestruct hspBack as [hspBs hspUn hspBlk]
        rw [htag24]; iApply (hf); dsimp only [ptsToU64]; iFrame

omit [SepPersistent ctx] E hab in
private theorem td_blk38_pack_mkg (M : MkgPack ab)
    (hal372 : (ab 0 + 372#64).toNat % 8 = 0) (hb372 : (ab 0 + 372#64).toNat + 88 ≤ 2 ^ 64)
    (hb380 : (ab 0 + 380#64).toNat + 24 ≤ 2 ^ 64) :
    ((((((((ptsTo (ab 0 + 372#64) .full (leBytes32 ((BitVec.zeroExtend 64 1#32).truncate 32)) ∗
      ptsTo (ab 0 + 376#64) .full (leBytes32 ((BitVec.zeroExtend 64 (word32OfBytesLE M.pad4 0)).truncate 32))) ∗
      ptsTo (ab 0 + 380#64) .full (leBytes64 (BitVec.ofNat 64 M.mkgCap))) ∗
      ptsTo (ab 0 + 388#64) .full (leBytes64 M.mkgPtr)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (372 + 24)) .full (leBytes128 (word128OfBytesLE M.q0 0))) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (372 + 40)) .full (leBytes128 (word128OfBytesLE M.q1 0))) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (372 + 56)) .full (leBytes128 (word128OfBytesLE M.q2 0))) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (372 + 72)) .full (leBytes128 (word128OfBytesLE M.q3 0))) ∗
      (if M.mkgCap = 0 then emp else ptsTo M.mkgPtr .full M.mkg.seed ∗
        ptsToUninit (M.mkgPtr + BitVec.ofNat 64 M.mkg.seed.length) (M.mkgCap - M.mkg.seed.length) ∗
        m.Block M.mkgPtr M.mkgCap)) ⊢
    MessageKeyGenValOwn m.Block (ab 0 + 372#64) .full (.seed M.mkg) := by
  iStart as [[[[[[[[hu372 hu376] h380a] h388a] hu396] hu412] hu428] hu444] hmkgBack]
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (372 + 24)) (off2 := 396#64) rfl) with [hu396] as h396
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (372 + 40)) (off2 := 412#64) rfl) with [hu412] as h412
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (372 + 56)) (off2 := 428#64) rfl) with [hu428] as h428
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (372 + 72)) (off2 := 444#64) rfl) with [hu444] as h444
  td_w128 h396, M.hq0; td_w128 h412, M.hq1; td_w128 h428, M.hq2; td_w128 h444, M.hq3
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 372#64) .full (leBytes32 w)) (show (BitVec.zeroExtend 64 1#32).truncate 32 = 1#32 by decide))) with [hu372] as hu372
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 376#64) .full (leBytes32 w)) (zext64_trunc32 (word32OfBytesLE M.pad4 0)))) with [hu376] as hu376
  iCombine h428 h444 as h428444; iCombine h412 h428444 as h412444; iCombine h396 h412444 as h396444
  iDestruct (Entails.of_eq M.hsp_mkg64.symm) with [h396444] as [h396L h404C h408T]
  iDestruct (Entails.of_eq M.hp4_eq.symm) with [hu376] as hu376
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 M.mkgPtr)) (ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl).symm)) with [h388a] as h388a
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 (BitVec.ofNat 64 M.mkg.seed.length))) (ab_add (ab 0) (a := 380) (b := 16) (c := 396) rfl).symm)) with [h396L] as h396L
  iCombine h380a h388a h396L hmkgBack as hvIn
  iDestruct (pack_rustVecU8_at m.Block (ab 0 + 380#64) M.mkgPtr M.mkgCap M.mkg.seed
    hb380 M.hmkg_le M.hmkg_63 M.hmkg_nz M.hmkg_bnd) with [hvIn] as hvOut
  dsimp only [MessageKeyGenValOwn, ptsToU32, ptsToU64]; iExists M.pad4, M.tail52
  iSplit; · exact ⟨hal372, hb372, M.hp4, M.ht52⟩
  rw [ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl, ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl,
      ab_add (ab 0) (a := 372) (b := 32) (c := 404) rfl, ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl]
  iFrame

omit [SepPersistent ctx] E hab in
private theorem td_blk38_reclaim_pre_mkg (M : MkgPack ab) (spqrCap spqrLen : Nat)
    (spqrPtr : BitVec 64) (pq24 : List (BitVec 8)) (hpq24 : pq24.length = 24) :
    (((((((((((ptsToUninit (ab 0 + 860#64) 216 ∗ ptsTo (ab 0 + 1076#64) .full M.q0) ∗
      ptsTo (ab 0 + 1092#64) .full M.q1) ∗ ptsTo (ab 0 + 1108#64) .full M.q2) ∗
      ptsTo (ab 0 + 1124#64) .full M.q3) ∗ ptsToUninit (ab 0 + 1140#64) 112) ∗
      ptsTo (ab 0 + 1252#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap))) ∗
      ptsTo (ab 0 + 1260#64) .full (leBytes64 spqrPtr)) ∗
      ptsTo (ab 0 + 1268#64) .full (leBytes64 (BitVec.ofNat 64 spqrLen))) ∗
      ptsTo (ab 0 + 1276#64) .full (pq24.take 16)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (1380 + 18446744073709551528)) .full
        (leBytes64 (word64OfBytesLE (pq24.drop 16) 0))) ∗
      ptsToUninit (ab 0 + 1300#64) 80) ⊢
    |==> (ptsToUninit (ab 0 + 860#64) 392 ∗ ptsToUninit (ab 0 + 1252#64) 84 ∗
      ptsToUninit (ab 0 + 1336#64) 44) := by
  iStart as [[[[[[[[[[[hu860 hq0p] hq1p] hq2p] hq3p] hu1140] h1252] h1260] h1268] hpqLo] hpqHi] hu1300]
  td_recl 16, M.hq0, hq0p, r1076; td_recl 16, M.hq1, hq1p, r1092
  td_recl 16, M.hq2, hq2p, r1108; td_recl 16, M.hq3, hq3p, r1124
  td_merge 860, [216, 16, 16, 16, 16, 112], [hu860 r1076 r1092 r1108 r1124 hu1140], hu860_392
  td_rec 8, h1252, r1252; td_rec 8, h1260, r1260; td_rec 8, h1268, r1268
  td_recl 16, (by simp [hpq24] : (pq24.take 16).length = 16), hpqLo, r1276
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (1380 + 18446744073709551528)) (off2 := 1292#64)) with [hpqHi] as hpqHi
  td_rec 8, hpqHi, r1292
  td_merge 1252, [8, 8, 8, 16, 8, 80], [r1252 r1260 r1268 r1276 r1292 hu1300], hu1252_128
  iDestruct (u_split_l (ab 0), 1252, [84, 44]) with [hu1252_128] as [hu1252_84 hu1336_44]
  iFrame

omit [SepPersistent ctx] E hab in
private theorem td_blk38_reclaim_372 (w372 : BitVec 64) (b380 : BitVec 8)
    (macPad : List (BitVec 8)) (hmp : macPad.length = 39)
    (ckey : BitVec 256) (iv : BitVec 128) :
    ((((((((((ptsTo (ab 0 + 372#64) .full (leBytes64 w372) ∗
      ptsTo (ab 0 + 380#64) .full [b380]) ∗
      ptsTo (ab 0 + 381#64) .full macPad) ∗
      ptsToUninit (ab 0 + 420#64) 40) ∗ ptsToUninit (ab 0 + 460#64) 376) ∗
      ptsToUninit (ab 0 + 836#64) 24) ∗ ptsToUninit (ab 0 + 860#64) 392) ∗
      ptsTo (ab 0 + 1252#64) .full (keyToBytes32 ckey)) ∗
      ptsToUninit (ab 0 + 1284#64) 32) ∗
      ptsTo (ab 0 + 1316#64) .full (blockToBytesLE iv)) ∗
      ptsToUninit (ab 0 + 1332#64) 48) ⊢
    |==> ptsToUninit (ab 0 + 372#64) 1008 := by
  iStart as [[[[[[[[[[h372w h380b] h381p] hu420_40] hu460] hu836_24] hu860_392] hckey] r1284] hiv] hu1332_48]
  td_rec 8, h372w, r372; td_rec 1, h380b, r380; td_recl 39, hmp, h381p, r381
  td_recl 32, (by simp [keyToBytes32] : (keyToBytes32 ckey).length = 32), hckey, r1252
  td_recl 16, (by simp [blockToBytesLE] : (blockToBytesLE iv).length = 16), hiv, r1316
  td_merge 372, [8, 1, 39, 40, 376, 24, 392, 32, 32, 16, 48],
    [r372 r380 r381 hu420_40 hu460 hu836_24 hu860_392 r1252 r1284 r1316 hu1332_48], hu372_1008
  iModIntro; iExact hu372_1008

private theorem td_blk38_ok (C : Td34Ctx pops) (M : MkgPack ab) (spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrOut : Recv) (spqrCap : Nat)
    (salt : CryptoGames.HKDF.Salt) (pa3 sa3 : Nat)
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63) (hspqr_nz : spqrPtr ≠ 0#64)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost 23 ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost 23 ≤ sa3)
    (hmac_false : pops.verifyMacEval F C.sm C.serAddrs tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed M.mkg) salt).macKey = false) :
    (ctx ∗ ptsToUninit C.sretPtr 48 ∗
      ptsToU32 (ab 0) .full (C.msgType32.truncate 32) ∗ ptsToU64 (ab 0 + 4#64) .full C.receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 M.mkgCap) ∗ ptsToU64 (ab 0 + 20#64) .full C.senderPtr ∗
      td34TrParts m ab tr rs2 ∗ ptsToUninit (ab 0 + 292#64) 784 ∗ td34MkgSlots m ab M ∗
      ptsToU64 (ab 0 + 1252#64) .full (BitVec.ofNat 64 spqrCap) ∗ ptsToU64 (ab 0 + 1260#64) .full spqrPtr ∗
      ptsToU64 (ab 0 + 1268#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
      OptVecU8Own m.Block (ab 0 + 1276#64) .full spqrOut.key ∗ ptsToUninit (ab 0 + 1300#64) 80 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
        m.Block spqrPtr spqrCap) ∗
      ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗
      ProtocolAddressOwn m.Block C.receiverPtr C.dqR C.recipientName C.recipientDev32 ∗
      SmUnpacked m.Block C.smPtr C.dqSm C.sm C.smAddrs C.smPad ∗ m.Heap pa3 sa3 ∗
      td34MacFailPost m ab retPost C pa3 sa3 (2 * pops.callPhys + mallocPhysCost 23) (2 * pops.callSlots + mallocSlotsCost 23)) ⊢
    tdWp pl m pops ab retPost tailPost 38
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE M.pad4 0)), .i64 M.mkgPtr,
       .i64 C.smPtr, .i64 C.sretPtr, .i64 C.statePtr] := by
  dsimp only [td34TrParts, td34MkgSlots]
  iStart as [#hctx hsret hmt hrecv h12 hsender [hrs2 hpqr hlik hrik] hu292 [hq0p hq1p hq2p hq3p hu1140 hmkgBack]
    h1252 h1260 h1268 hpqOpt hu1300 hspBack hsAddr hrAddr hsmUnp hheap hk]
  let mks := evalMkgGenerateKeys F (.seed M.mkg) salt
  have hsm_pack : SmUnpacked m.Block C.smPtr C.dqSm C.sm C.smAddrs C.smPad ⊢
      SignalMessageOwn m.Block C.smPtr C.dqSm C.sm C.smAddrs := by
    dsimp only [SignalMessageOwn, SmUnpacked]
    iStart as h; iExists C.smPad; iSplit; · exact ⟨C.hsm120, C.hsmPad⟩
    iExact h
  iDestruct (reloc_optVecU8 m.Block spqrOut.key (ab 0 + 1276#64) (ab 0 + 836#64)
    (ab0_off_bound hab (off := 836) (len := 24) (by omega))) with [hpqOpt] as ⟨%pq24, [%hpq24 hpq24p hpqWand]⟩
  have hpq16l : (pq24.take 16).length = 16 := by simp [hpq24]
  have hpq8l : (pq24.drop 16).length = 8 := by simp [hpq24]
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 1276#64) (bs := pq24) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 1276) (b := 16) (c := 1292) rfl, ← leBytes64_word64_exact hpq8l])) with [hpq24p] as [hpqLo hpqHi]
  iDestruct (ptsTo_ab_off_eq (off1 := 1292#64) (off2 := BitVec.ofNat 64 (1380 + 18446744073709551528))) with [hpqHi] as hpqHi
  iDestruct (u_split_l (ab 0), 292, [80, 4, 4, 8, 8, 16, 16, 16, 16, 376, 16, 8, 216]) with [hu292] as
    [hu292_80 hu372 hu376 h380a h388a hu396 hu412 hu428 hu444 hu460 hu836 hu852 hu860]
  td_hide hS38 [hsret hmt hrecv hsender hrs2 hpqr hlik hrik hu292_80 hu460 hu860 hu1140 h1252 hu1300
    hspBack hmkgBack hsAddr hrAddr hsmUnp hheap hpqWand hk]
  dsimp only [ptsToU64]; wp_steps
  td_ldq 1076, 1092, M.hq0, M.hq1, [hq0p hq1p]
  iApply (td_loadPair64 .full (ab 0 + 1260#64) (ab 0 + 1268#64)
    (bs1 := leBytes64 spqrPtr) (bs2 := leBytes64 (BitVec.ofNat 64 spqrOut.state.length))
    (congrArg (ab 0 + ·) (by decide : 1260#64 = BitVec.ofNat 64 (1380 + 18446744073709551496)))
    (ab_add (ab 0) (a := 1260) (b := 8) (c := 1268) rfl).symm (by simp) (by simp))
  iFrame [h1260 h1268]; iIntros [h1260 h1268]; wp_steps
  td_ldq 1108, 1124, M.hq2, M.hq3, [hq2p hq3p]
  td_st64 380, 388, [h380a h388a]
  td_unhide hS38 [hsret hmt hrecv hsender hrs2 hpqr hlik hrik hu292_80 hu460 hu860 hu1140 h1252 hu1300
    hspBack hmkgBack hsAddr hrAddr hsmUnp hheap hpqWand hk]
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (676 + 160)) (off2 := 836#64) rfl) with [hu836] as h836
  td_w128 h836, hpq16l
  iCombine h836 hu852 as hpqDst
  iDestruct (Entails.of_eq (by rw [leBytes64_word64_exact hpq8l, ptsTo_join_step (by rw [hpq16l]; bv_omega) (by rw [hpq16l, hpq8l]; omega), List.take_append_drop])) with [hpqDst] as hpqDst
  iApplyWand hpqWand hpqDst as hpqAt836
  iCombine hu372 hu376 h380a h388a hu396 hu412 hu428 hu444 hmkgBack as hmkgIn
  iDestruct (td_blk38_pack_mkg ab M (ab0_align8 hab (by decide) (by omega))
    (ab0_off_bound hab (off := 372) (len := 88) (by omega))
    (ab0_off_bound hab (off := 380) (len := 24) (by omega))) with [hmkgIn] as hmkgVal
  iCombine hu860 hq0p hq1p hq2p hq3p hu1140 h1252 h1260 h1268 hpqLo hpqHi hu1300 as hreclIn
  iMod (td_blk38_reclaim_pre_mkg ab M spqrCap spqrOut.state.length spqrPtr pq24 hpq24) with [hreclIn] as
    [hu860_392 hu1252_84 hu1336_44]
  td_hide hF18 [hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292_80 hu460 hu860_392 hu1336_44
    hspBack hsAddr hrAddr hsmUnp hk]
  td_call_sret 18, 2, 0, mkgGenerateKeysSpec,
    (E.pext.mkg_generate_keys_ok C.hvm (ab 0 + 372#64) (ab 0 + 836#64) (ab 0 + 1252#64) (.seed M.mkg) spqrOut.key salt pa3 sa3)
  iSplitL [hu1252_84 hmkgVal hpqAt836 hheap]
  · iSplit; · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 88) (by omega), ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 836) (len := 24) (by omega), ab0_off_bound hab (off := 1252) (len := 84) (by omega),
      hsalt, (fun _ h => nomatch h), (fun _ h => by injection h with hg; subst hg; exact M.hmkg_seed_lt)⟩
    iFrame
  · iIntros ⟨%pa4, %sa4, [%hp4 hmksAt hu372_88 hu836_24 hheap]⟩
    td_unhide hF18 [hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292_80 hu460 hu860_392 hu1336_44
      hspBack hsAddr hrAddr hsmUnp hk]
    dsimp only [MessageKeysAt]; iDestruct hmksAt as [%_hmkB hckey hmack hiv hmctr]
    td_ab hmack, 1252, 32, 1284; td_ab hiv, 1252, 64, 1316; td_ab32 hmctr, 1252, 80, 1332
    iDestruct (u_split_l (ab 0), 372, [48, 40]) with [hu372_88] as [hu372_48 hu420_40]
    td_hide hS38b [hsret hmt h12 hrs2 hpqr hlik hrik hu292_80 hu372_48 hu420_40 hu460 hu836_24
      hu860_392 hckey hmack hiv hmctr hu1336_44 hspBack hsAddr hrAddr hsmUnp hheap hk]
    dsimp only [ptsToU64]; wp_steps
    td_unhide hS38b [hsret hmt h12 hrs2 hpqr hlik hrik hu292_80 hu372_48 hu420_40 hu460 hu836_24
      hu860_392 hckey hmack hiv hmctr hu1336_44 hspBack hsAddr hrAddr hsmUnp hheap hk]
    iDestruct (hsm_pack) with [hsmUnp] as hsmOwn
    have hser_some : C.serAddrs ≠ none := by
      have hs := serializeProtocolAddresses_isSome C.senderDev32 C.recipientDev32 C.hsnd_sid C.hrcp_sid
      intro hn; simp [hn] at hs
    td_hide hF17 [hsret hmt hrecv h12 hsender hrs2 hpqr hu292_80 hu420_40 hu460 hu836_24 hu860_392
      hckey hiv hmctr hu1336_44 hspBack hk]
    td_call_sret 17, 7, 0, signalMessageVerifyMacSpec,
      (E.pext.signal_msg_verify_mac_ok C.hvm (ab 0 + 372#64) C.smPtr C.senderPtr C.receiverPtr
        (ab 0 + 260#64) (ab 0 + 228#64) (ab 0 + 1284#64) C.dqSm .full .full .full C.sm C.smAddrs
        (ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗
         ProtocolAddressOwn m.Block C.receiverPtr C.dqR C.recipientName C.recipientDev32)
        C.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4
        (fun _ => ⟨C.dqS, C.dqR, C.senderName, C.recipientName, C.senderDev32, C.recipientDev32, rfl, rfl⟩))
    iSplitL [hu372_48 hsmOwn hsAddr hrAddr hrik hlik hmack hheap]
    · iSplit; · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 48) (by omega), ab0_off_bound hab (off := 1284) (len := 32) (by omega),
        C.hsm_ser_lo, C.hsm_ser_hi, C.hsm_addrs,
        ⟨fun h0 => absurd h0 C.hsender_nz, fun hn => absurd hn hser_some⟩, by omega, by omega⟩
      iFrame
    · iIntros ⟨%pa5, %sa5, [%hp5 hvmRes hsmOwn [hsAddr hrAddr] hrik hlik hmack hheap]⟩
      td_unhide hF17 [hsret hmt hrecv h12 hsender hrs2 hpqr hu292_80 hu420_40 hu460 hu836_24 hu860_392
        hckey hiv hmctr hu1336_44 hspBack hk]
      td_rec 8, hrecv, r4; td_rec 8, hsender, r20
      td_recl 32, (by simp [keyToBytes32] : (keyToBytes32 mks.macKey).length = 32), hmack, r1284
      iMod (ptsToU32_to_uninit (ab 0 + 1332#64) mks.counter) with [hmctr] as r1332
      td_merge 1332, [4, 44], [r1332 hu1336_44], hu1332_48
      rw [show pops.verifyMacEval F C.sm C.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = false from hmac_false]
      simp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]
      iDestruct hvmRes as ⟨%macPad, [%hmacP h372w h380b h381p]⟩
      td_ab h380b, 372, 8, 380; td_ab h381p, 372, 9, 381
      td_hide hS38f [hsret hmt r4 h12 r20 hrs2 hpqr hlik hrik hu292_80 h381p hu420_40 hu460 hu836_24
        hu860_392 hckey r1284 hiv hu1332_48 hspBack hsAddr hrAddr hsmOwn hheap hk]
      dsimp only [ptsToU64, ptsToU8]; wp_steps; wp_branch hne_mac
      · exfalso
        simp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry,
          LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word] at hne_mac
        exact absurd hne_mac (by decide)
      · wp_steps; wp_branch hbit0
        · td_unhide hS38f [hsret hmt r4 h12 r20 hrs2 hpqr hlik hrik hu292_80 h381p hu420_40 hu460 hu836_24
            hu860_392 hckey r1284 hiv hu1332_48 hspBack hsAddr hrAddr hsmOwn hheap hk]
          iCombine h372w h380b h381p hu420_40 hu460 hu836_24 hu860_392 hckey r1284 hiv hu1332_48 as h372In
          iMod (td_blk38_reclaim_372 ab _ _ macPad hmacP.2.2 mks.cipherKey mks.iv) with [h372In] as hu372_1008
          iApply (td_blk56_ok E ab retPost tailPost hab (C.msgType32.truncate 32) C.sretPtr spqrPtr tr rs2
            spqrOut.state spqrCap pa5 sa5 C.hsret48 hspqr_le hspqr_63 hspqr_nz (by omega) (by omega))
          dsimp only [td34TrParts]; iFrame
          iIntros [hpoll hheap hall]
          dsimp only [td34MacFailPost]
          iSpecialize hk with (pa5 - mallocPhysCost 23); iSpecialize hk with (sa5 - mallocSlotsCost 23)
          iApply hk; iSplit; · exact ⟨by omega, by omega⟩
          iFrame
        · exfalso; revert hbit0; decide

private theorem td_blk37_ok (C : Td34Ctx pops) (M : MkgPack ab)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrOut : Recv)
    (salt : CryptoGames.HKDF.Salt) (pa2 sa2 : Nat)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 ≤ sa2)
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState C.sm.pqRatchet = .ok spqrOut)
    (hterm : pops.spqrRecvTerminates tr.pqrState C.sm.pqRatchet)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac_false : pops.verifyMacEval F C.sm C.serAddrs tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed M.mkg) salt).macKey = false) :
    (ctx ∗ ptsToUninit C.sretPtr 48 ∗
      ptsToU32 (ab 0) .full (C.msgType32.truncate 32) ∗ ptsToU64 (ab 0 + 4#64) .full C.receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 M.mkgCap) ∗ ptsToU64 (ab 0 + 20#64) .full C.senderPtr ∗
      td34TrParts m ab tr rs2 ∗ ptsToUninit (ab 0 + 292#64) 784 ∗ td34MkgSlots m ab M ∗
      ptsToUninit (ab 0 + 1252#64) 48 ∗ ptsToUninit (ab 0 + 1300#64) 80 ∗
      ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗
      ProtocolAddressOwn m.Block C.receiverPtr C.dqR C.recipientName C.recipientDev32 ∗
      SmUnpacked m.Block C.smPtr C.dqSm C.sm C.smAddrs C.smPad ∗ SpqrOnceStorageInv pl ∗ m.Heap pa2 sa2 ∗
      td34SpqrPost pl m ab retPost C pa2 sa2
        (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23)
        (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23)) ⊢
    tdWp pl m pops ab retPost tailPost 37
      [.i64 C.smPtr, .i64 (BitVec.zeroExtend 64 1#32), .i64 (BitVec.zeroExtend 64 (word32OfBytesLE M.pad4 0)),
       .i64 M.mkgPtr, .i64 C.sretPtr, .i64 C.statePtr] := by
  dsimp only [td34TrParts]
  iStart as [#hctx hsret hmt hrecv h12 hsender [hrs2 hpqr hlik hrik] hu292 hmkgSlots
    hu1252 hu1300 hsAddr hrAddr hsmUnp hspqrHw hheap hk]
  dsimp only [SmUnpacked]; iDestruct hsmUnp as [hsmPqr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p]
  td_hide hF37 [hsret hmt hrecv h12 hsender hrs2 hlik hrik hu292 hmkgSlots hu1300
    hsAddr hrAddr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p hk]
  wp_steps
  td_call_sret 3, 2, 0, spqrRecvSpec,
    (E.pext.spqr_recv_ok E.hmlkem (ab 0 + 204#64) C.smPtr (ab 0 + 1252#64) .full C.dqSm tr.pqrState C.sm.pqRatchet pa2 sa2)
  iSplitL [hu1252 hpqr hsmPqr hheap hspqrHw]
  · iSplit; · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 204) (by omega),
      ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 204) (len := 24) (by omega),
      C.hsm_nz, C.hsm_al, by have := C.hsm120; omega, ab0_off_ne_zero hab (off := 1252) (by omega),
      ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1252) (len := 48) (by omega),
      hpqr_len, hpqr_val, C.hsm_pqr, by rw [hrecv]; rfl, hterm, by omega, by omega⟩
    iFrame
  · iIntros ⟨%pa3, %sa3, [%hp3 hspRes hpqr hsmPqr hheap hspqrHw]⟩
    td_unhide hF37 [hsret hmt hrecv h12 hsender hrs2 hlik hrik hu292 hmkgSlots hu1300
      hsAddr hrAddr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p hk]
    rw [hrecv]; dsimp only [SpqrRecvResultOwn, RustVecU8Own]
    iDestruct hspRes as [%_hspB ⟨%spqrCap, %spqrPtr, [%hspP h1252 h1260 h1268 hspBack]⟩ hpqOpt]
    rcases hspP with ⟨_, hspqr_le, hspqr_63, hspqr_nz, _⟩
    iDestruct (Entails.of_eq vecBacking_full) with [hspBack] as hspBack
    td_ab64 h1260, 1252, 8, 1260; td_ab64 h1268, 1252, 16, 1268
    iDestruct (Entails.of_eq (congrArg (fun p => OptVecU8Own m.Block p .full spqrOut.key)
      (ab_add (ab 0) (a := 1252) (b := 24) (c := 1276) rfl))) with [hpqOpt] as hpqOpt
    dsimp only [ptsToU64]
    iDestruct (ptsTo_ab_off_eq (off1 := 1252#64) (off2 := BitVec.ofNat 64 (1380 + 18446744073709551488))) with [h1252] as h1252
    td_hide hS37o [hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292 hmkgSlots
      h1260 h1268 hpqOpt hu1300 hspBack hsAddr hrAddr hsmPqr hsmCt hsmSer hsmPk hsmAd hsmC
      hsmPc hsmVer hsmP7p hspqrHw hheap hk]
    wp_steps; wp_branch hneg1
    · exfalso
      have : BitVec.ofNat 64 spqrCap + 1#64 = 0#64 := by
        simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hneg1; bv_omega
      have hne0 := ofNat64_add_one_ne_zero hspqr_63; simp [this] at hne0
    · td_unhide hS37o [hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292 hmkgSlots
        h1260 h1268 hpqOpt hu1300 hspBack hsAddr hrAddr hsmPqr hsmCt hsmSer hsmPk hsmAd hsmC
        hsmPc hsmVer hsmP7p hspqrHw hheap hk]
      iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (1380 + 18446744073709551488)) (off2 := 1252#64)) with [h1252] as h1252
      iApply (td_blk38_ok E ab retPost tailPost hab C M spqrPtr tr rs2 spqrOut spqrCap salt pa3 sa3
        hspqr_le hspqr_63 hspqr_nz hsalt (by omega) (by omega) hmac_false)
      dsimp only [ptsToU64, SmUnpacked, RustVecU8Own, td34TrParts, td34MacFailPost]; iFrame
      iIntros %pa' %sa' %herrP [hpoll hsAddr hrAddr hsmOwn hheap hall]
      dsimp only [td34SpqrPost]
      iSpecialize hk with pa'; iSpecialize hk with sa'; iApply hk
      iSplit; · exact ⟨by omega, by omega⟩
      iFrame

private theorem td_blk35_ok (C : Td34Ctx pops) (fmtPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (mkg : MessageKeyGenerator)
    (fmtBytes pad4 tail52 : List (BitVec 8)) (fmtCap pa2 sa2 : Nat)
    (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61) (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hfmt_le : fmtBytes.length ≤ fmtCap) (hfmt_63 : fmtCap < 2 ^ 63) (hfmt_nz : fmtPtr ≠ 0#64)
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 ≤ sa2)
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState C.sm.pqRatchet = .ok spqrOut)
    (hterm : pops.spqrRecvTerminates tr.pqrState C.sm.pqRatchet)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac_false : pops.verifyMacEval F C.sm C.serAddrs tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false) :
    (ctx ∗ ptsToUninit C.sretPtr 48 ∗
      ptsTo (ab 0) .full (leBytes32 (C.msgType32.truncate 32)) ∗
      ptsTo (ab 0 + 4#64) .full (leBytes64 C.receiverPtr) ∗
      ptsTo (ab 0 + 12#64) .full (leBytes32 C.sm.counter) ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsTo (ab 0 + 20#64) .full (leBytes64 C.senderPtr) ∗
      td34TrParts m ab tr rs2 ∗ ptsToUninit (ab 0 + 292#64) 80 ∗
      ptsTo (ab 0 + 372#64) .full (leBytes32 1#32) ∗ ptsTo (ab 0 + 376#64) .full pad4 ∗
      RustVecU8Own m.Block (ab 0 + 380#64) .full mkg.seed ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 mkg.counter) ∗ ptsTo (ab 0 + 408#64) .full tail52 ∗
      ptsToUninit (ab 0 + 460#64) 232 ∗ ptsToUninit (ab 0 + 692#64) 36 ∗ ptsToUninit (ab 0 + 728#64) 220 ∗
      ptsTo (ab 0 + 948#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap)) ∗
      ptsTo (ab 0 + 956#64) .full (leBytes64 fmtPtr) ∗
      ptsTo (ab 0 + 964#64) .full (leBytes64 (BitVec.ofNat 64 fmtBytes.length)) ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗ ptsTo fmtPtr .full fmtBytes ∗
      (if fmtCap = 0 then emp else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
        m.Block fmtPtr fmtCap) ∗
      ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗
      ProtocolAddressOwn m.Block C.receiverPtr C.dqR C.recipientName C.recipientDev32 ∗
      SmUnpacked m.Block C.smPtr C.dqSm C.sm C.smAddrs C.smPad ∗ SpqrOnceStorageInv pl ∗ m.Heap pa2 sa2 ∗
      td34SpqrPost pl m ab retPost C pa2 sa2
        (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23)
        (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23)) ⊢
    tdWp pl m pops ab retPost tailPost 35
      [.i64 (BitVec.ofNat 64 fmtCap), .i64 C.smPtr, .i64 fmtPtr,
       .i64 (BitVec.zeroExtend 64 1#32), .i64 C.sretPtr, .i64 C.statePtr] := by
  dsimp only [td34TrParts]
  iStart as [#hctx hsret hu0 hrecv hcnt hu16 hsender [hrs2 hpqr hlik hrik] hu292_80 h372t h376p
    hmkgVec h404c h408p hu460_232 hu692 hu728 h948 h956 h964 hu972 hfmtBs hfmtRest hsAddr hrAddr
    hsmUnp hspqrHw hheap hk]
  td_hide hpqr [hpqr]
  dsimp only [RustVecU8Own]; iDestruct hmkgVec as ⟨%mkgCap, %mkgPtr, [%hmkgP h380 h388 h396 hmkgBack]⟩
  td_unhide hpqr [hpqr]
  rcases hmkgP with ⟨_, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩
  iDestruct (Entails.of_eq vecBacking_full) with [hmkgBack] as hmkgBack
  td_ab64 h388, 380, 8, 388; td_ab64 h396, 380, 16, 396
  let q0 := leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter ++ tail52.take 4
  let q1 := (tail52.drop 4).take 16; let q2 := (tail52.drop 20).take 16; let q3 := tail52.drop 36
  have hq0 : q0.length = 16 := by simp [q0, leBytes64, leBytes32, ht52]
  have hq1 : q1.length = 16 := by simp [q1, ht52]
  have hq2 : q2.length = 16 := by simp [q2, ht52]
  have hq3 : q3.length = 16 := by simp [q3, ht52]
  have hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3) := by
    dsimp only [ptsToU64, ptsToU32, q0, q1, q2, q3]
    rw [ptsTo_split2 (bs := tail52) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := tail52.drop 4) (n := 16) (by simp [ht52]) (by simp [ht52]),
        ptsTo_split2 (bs := (tail52.drop 4).drop 16) (n := 16) (by simp [ht52]) (by simp [ht52])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
    rw [ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, leBytes32]),
        ptsTo_join_step (by simp [leBytes64, leBytes32]) (by simp [leBytes64, leBytes32, ht52])]
  have hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) := by
    dsimp only [ptsToU32]; rw [leBytes32_word32_exact hp4]
  let M : MkgPack ab :=
    { mkgPtr, mkg, mkgCap, pad4, tail52, q0, q1, q2, q3, hmkg_seed_lt, hp4, ht52,
      hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd := fun _ => hmkg_bnd, hq0, hq1, hq2, hq3, hp4_eq, hsp_mkg64 }
  iCombine h404c h408p as h404_56; iCombine h396 h404_56 as h396_64
  iDestruct (Entails.of_eq (hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full _ ∗ ptsTo (ab 0 + 404#64) .full _ ∗ _) = _)) with [h396_64] as [hq0s hq1s hq2s hq3s]
  iDestruct (Entails.of_eq hp4_eq) with [h376p] as h376p
  td_rec 4, hcnt, r12; iDestruct (u_merge_ab (k := 8)) with [r12 hu16] as hu12_8
  iDestruct (u_split_l (ab 0), 972, [104, 16, 16, 16, 16, 112, 16, 16, 96]) with [hu972] as
    [hu972_104 hu1076 hu1092 hu1108 hu1124 hu1140 hu1252 hu1268 hu1284]
  td_hide hS35 [hsret hu0 hrecv hsender hrs2 hpqr hlik hrik hu292_80 h372t hu460_232 hu692 hu728
    h948 h956 h964 hu972_104 hu1140 hu1284 hfmtBs hfmtRest hmkgBack hsAddr hrAddr hsmUnp hspqrHw hheap hk]
  dsimp only [ptsToU64, ptsToU32]; wp_steps
  td_ld64 380, 388, (by simp : (leBytes64 (BitVec.ofNat 64 mkgCap)).length = 8),
    (by simp : (leBytes64 mkgPtr).length = 8), [h380 h388]
  iApply (td_storePairQ_split (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl).symm)
  iFrame [hu1252 hu1268]; iIntros [hu1252 hu1268]
  td_w128 hu1252, hq0; td_w128 hu1268, hq1
  wp_step; wp_step; wp_step; wp_step; wp_step
  iApply (td_storePairQ_split (ab 0 + 1076#64) (ab 0 + 1092#64) (by rfl) (ab_add (ab 0) (a := 1076) (b := 16) (c := 1092) rfl).symm)
  iFrame [hu1076 hu1092]; iIntros [hq0d hq1d]
  td_w128 hq0d, hq0; td_w128 hq1d, hq1
  wp_step; wp_step; wp_step
  iApply (td_storePairQ_split (ab 0 + 1108#64) (ab 0 + 1124#64) (by rfl) (ab_add (ab 0) (a := 1108) (b := 16) (c := 1124) rfl).symm)
  iFrame [hu1108 hu1124]; iIntros [hq2d hq3d]
  td_w128 hq2d, hq2; td_w128 hq3d, hq3
  wp_steps
  td_unhide hS35 [hsret hu0 hrecv hsender hrs2 hpqr hlik hrik hu292_80 h372t hu460_232 hu692 hu728
    h948 h956 h964 hu972_104 hu1140 hu1284 hfmtBs hfmtRest hmkgBack hsAddr hrAddr hsmUnp hspqrHw hheap hk]
  td_rec 4, h372t, r372; td_rec 4, h376p, r376; td_rec 8, h380, r380; td_rec 8, h388, r388
  td_recl 16, hq0, hq0s, r396; td_recl 16, hq1, hq1s, r412
  td_recl 16, hq2, hq2s, r428; td_recl 16, hq3, hq3s, r444
  td_rec 8, h948, r948; td_rec 8, h956, r956; td_rec 8, h964, r964
  td_merge 292, [80, 4, 4, 8, 8, 16, 16, 16, 16, 232, 36, 220, 8, 8, 8, 104],
    [hu292_80 r372 r376 r380 r388 r396 r412 r428 r444 hu460_232 hu692 hu728 r948 r956 r964 hu972_104], hu292_784
  td_recl 16, hq0, hu1252, r1252; td_recl 16, hq1, hu1268, r1268
  td_merge 1252, [16, 16, 96], [r1252 r1268 hu1284], hu1252_128
  iDestruct (u_split_l (ab 0), 1252, [48, 80]) with [hu1252_128] as [hu1252_48 hu1300_80]
  wp_branch hfmtz
  · have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
    subst hc0; simp only [↓reduceIte]; iClear hfmtRest; iClear hfmtBs
    iApply (td_blk37_ok E ab retPost tailPost hab C M tr rs2 spqrOut salt pa2 sa2
      hpqr_len hpqr_val hpa2 hsa2 hrecv hterm hsalt hmac_false)
    dsimp only [M, ptsToU32, ptsToU64, td34TrParts, td34MkgSlots]; iFrame
  · have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
    simp only [hcnz, ↓reduceIte]; iDestruct hfmtRest as [hfmtUn hfmtBlk]
    iCombine hfmtBs hfmtUn as hfmtAll; iMod (reclaim_vec_backing hfmt_le) with [hfmtAll] as hfmtUnAll
    td_hide hF36 [hsret hu0 hrecv hu12_8 hsender hrs2 hpqr hlik hrik hu292_784 hq0d hq1d hq2d hq3d
      hu1140 hu1252_48 hu1300_80 hmkgBack hsAddr hrAddr hsmUnp hspqrHw hk]
    wp_steps
    td_dealloc fmtPtr, fmtCap, pa2, sa2, hfmt_nz, [hfmtUnAll hfmtBlk hheap]
    wp_steps; td_jump cliHandshakeTryDecrypt_ir_36
    td_unhide hF36 [hsret hu0 hrecv hu12_8 hsender hrs2 hpqr hlik hrik hu292_784 hq0d hq1d hq2d hq3d
      hu1140 hu1252_48 hu1300_80 hmkgBack hsAddr hrAddr hsmUnp hspqrHw hk]
    iApply (td_blk37_ok E ab retPost tailPost hab C M tr rs2 spqrOut salt pa2 sa2
      hpqr_len hpqr_val hpa2 hsa2 hrecv hterm hsalt hmac_false)
    dsimp only [M, ptsToU32, ptsToU64, td34TrParts, td34MkgSlots]; iFrame

private theorem td_blk25_ok (C : Td34Ctx pops) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (msgType : MessageType) (fmtBytes : List (BitVec 8)) (pa1 sa1 : Nat)
    (mkg : MessageKeyGenerator) (rs2 : RatchetState) (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt)
    (hmt : C.msgType32.truncate 8 = messageTypeByte msgType)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hcmk_ok : pops.allowConsumeMk) (hcmk_dom : pops.consumeMkDom C.sm.senderRatchetKey ck C.sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa1 : pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 ≤ pa1)
    (hsa1 : pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 ≤ sa1)
    (hcmk : pops.consumeMkEval F C.sm.senderRatchetKey ck C.sm.counter msgType tr.ratchet = (.ok mkg, rs2))
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState C.sm.pqRatchet = .ok spqrOut)
    (hterm : pops.spqrRecvTerminates tr.pqrState C.sm.pqRatchet)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac_false : pops.verifyMacEval F C.sm C.serAddrs tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false) :
    (ctx ∗ ptsToUninit C.sretPtr 48 ∗ ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full C.receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full C.sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full C.senderPtr ∗ TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 400 ∗ ChainKeyAt (ab 0 + 692#64) .full ck ∗
      ptsToUninit (ab 0 + 728#64) 220 ∗ RustVecU8Own m.Block (ab 0 + 948#64) .full fmtBytes ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗
      ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗
      ProtocolAddressOwn m.Block C.receiverPtr C.dqR C.recipientName C.recipientDev32 ∗
      SmUnpacked m.Block C.smPtr C.dqSm C.sm C.smAddrs C.smPad ∗ SpqrOnceStorageInv pl ∗ m.Heap pa1 sa1 ∗
      td34SpqrPost pl m ab retPost C pa1 sa1
        (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23)
        (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23)) ⊢
    tdWp pl m pops ab retPost tailPost 25 [.i64 C.smPtr, .i64 C.msgType32, .i64 C.sretPtr, .i64 C.statePtr] := by
  iStart as [#hctx hsret hu0 hrecv hcnt hu16 hsender htr hu292 hck hu728 hfmt hu972 hsAddr hrAddr
    hsmUnp hspqrHw hheap hk]
  dsimp only [RustVecU8Own]; iDestruct hfmt as ⟨%fmtCap, %fmtPtr, [%hfmtP h948 h956 h964 hfmtBack]⟩
  rcases hfmtP with ⟨_, hfmt_le, hfmt_63, hfmt_nz, _⟩
  td_ab64 h956, 948, 8, 956; td_ab64 h964, 948, 16, 964
  iDestruct (Entails.of_eq (vecBacking_full.trans (vec_backing_split_ptsTo hfmt_le))) with [hfmtBack] as [hfmtBs hfmtRest]
  iDestruct (u_split_l (ab 0), 292, [80, 88, 232]) with [hu292] as [hu292_80 hu372_88 hu460_232]
  dsimp only [TripleRatchetOwn, SmUnpacked]
  iDestruct htr as [%_htrB hrs hpqr hlik hrik]
  iDestruct (Entails.of_eq (congrArg (fun p => RustVecU8Own m.Block p .full tr.pqrState) (ab_add (ab 0) (a := 28) (b := 176) (c := 204) rfl))) with [hpqr] as hpqr
  iDestruct (Entails.of_eq (congrArg (fun p => IdentityKeyAt p .full tr.localIdentityKey) (ab_add (ab 0) (a := 28) (b := 200) (c := 228) rfl))) with [hlik] as hlik
  iDestruct (Entails.of_eq (congrArg (fun p => IdentityKeyAt p .full tr.remoteIdentityKey) (ab_add (ab 0) (a := 28) (b := 232) (c := 260) rfl))) with [hrik] as hrik
  iDestruct hsmUnp as [hsmPqr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p]
  td_hide hS25 [hsret hrecv hu16 hsender hpqr hlik hrik hu292_80 hu460_232 hu728 hu972 hfmtRest
    hsAddr hrAddr hsmPqr hsmCt hsmSer hsmAd hsmC hsmPc hsmVer hsmP7p hspqrHw hk]
  dsimp only [ptsToU64, ptsToU32]; wp_steps
  td_call_sret 7, 7, 0, ratchetConsumeMessageKeySpec,
    (E.pext.ratchet_consume_mk_ok hcmk_ok (ab 0 + 372#64) (ab 0 + 28#64) (C.smPtr + 0x38#64)
      (ab 0 + 692#64) fmtPtr C.dqSm .full .full tr.ratchet C.sm.senderRatchetKey ck C.sm.counter
      msgType fmtBytes pa1 sa1)
  iSplitL [hu372_88 hrs hsmPk hck hfmtBs hheap]
  · iSplit; · exact ⟨rfl, rfl, rfl, rfl, by simp, by rw [← hmt]; bv_omega, rfl, rfl,
      ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 372) (len := 88) (by omega),
      by omega, by omega, rfl, hch_ok, hmfj, hcmk_dom, by omega, by omega⟩
    rw [hcmk]; simp only [reduceCtorEq, ↓reduceIte, sepConj_emp]; iFrame
  · cases hcmk_e : pops.consumeMkEval F C.sm.senderRatchetKey ck C.sm.counter msgType tr.ratchet with
    | mk mkRes rs2' =>
      rw [hcmk_e] at hcmk; rcases Prod.mk.inj hcmk with ⟨rfl, rfl⟩
      simp only [hcmk_e, reduceCtorEq, ↓reduceIte, Except.map, ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]
      iIntros ⟨%pa2, %sa2, [%hp2 ⟨%pad4, %tail52, [%hresP h372t h376p hmkgVec h404c h408p]⟩ hrs2 hsmPk hu692 hfmtBs hheap]⟩
      have hmkg_seed_lt : mkg.seed.length < 2 ^ 61 := pops.consumeMk_seed_len_lt F _ _ _ _ hseed_lt hcmk_e
      dsimp only [ptsToU32]
      td_ab h376p, 372, 4, 376
      iDestruct (Entails.of_eq (congrArg (fun p => RustVecU8Own m.Block p .full mkg.seed) (ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl))) with [hmkgVec] as hmkgVec
      td_ab h404c, 372, 32, 404; td_ab h408p, 372, 36, 408
      wp_steps; wp_branch hne2
      · td_unhide hS25 [hsret hrecv hu16 hsender hpqr hlik hrik hu292_80 hu460_232 hu728 hu972 hfmtRest
          hsAddr hrAddr hsmPqr hsmCt hsmSer hsmAd hsmC hsmPc hsmVer hsmP7p hspqrHw hk]
        iApply (td_blk35_ok E ab retPost tailPost hab C fmtPtr tr rs2' mkg fmtBytes pad4 tail52 fmtCap pa2 sa2
          spqrOut salt hpqr_len hpqr_val hmkg_seed_lt hresP.2.2.1 hresP.2.2.2 hfmt_le hfmt_63 hfmt_nz
          (by omega) (by omega) hrecv hterm hsalt hmac_false)
        dsimp only [ptsToU64, SmUnpacked, td34TrParts, td34SpqrPost]; iFrame
        iIntros %pa' %sa' %herrP hres
        iSpecialize hk with pa'; iSpecialize hk with sa'; iApply hk
        iSplit; · exact ⟨by omega, by omega⟩
        iExact hres
      · exfalso; revert hne2; decide

private theorem td_blk24_ok (C : Td34Ctx pops) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (msgType : MessageType) (pa sa : Nat)
    (mkg : MessageKeyGenerator) (rs2 : RatchetState) (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt)
    (hmt : C.msgType32.truncate 8 = messageTypeByte msgType)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hcmk_ok : pops.allowConsumeMk) (hcmk_dom : pops.consumeMkDom C.sm.senderRatchetKey ck C.sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa : pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 ≤ pa)
    (hsa : pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 ≤ sa)
    (hcmk : pops.consumeMkEval F C.sm.senderRatchetKey ck C.sm.counter msgType tr.ratchet = (.ok mkg, rs2))
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState C.sm.pqRatchet = .ok spqrOut)
    (hterm : pops.spqrRecvTerminates tr.pqrState C.sm.pqRatchet)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac_false : pops.verifyMacEval F C.sm C.serAddrs tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false) :
    (ctx ∗ ptsToUninit C.sretPtr 48 ∗ ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full C.receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full C.sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full C.senderPtr ∗ TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 368 ∗
      ptsTo (ab 0 + 660#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
      ptsTo (ab 0 + 676#64) .full ((keyToBytes32 ck.key).take 16) ∗ ptsToUninit (ab 0 + 692#64) 688 ∗
      ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗
      ProtocolAddressOwn m.Block C.receiverPtr C.dqR C.recipientName C.recipientDev32 ∗
      SmUnpacked m.Block C.smPtr C.dqSm C.sm C.smAddrs C.smPad ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗
      td34SpqrPost pl m ab retPost C pa sa
        (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23)
        (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23)) ⊢
    tdWp pl m pops ab retPost tailPost 24
      [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
       .i64 C.smPtr, .i64 C.msgType32, .i64 C.sretPtr, .i64 C.statePtr] := by
  iStart as [#hctx hsret hu0 hrecv hcnt hu16 hsender htr hu292 h660 h676 hu692 hsAddr hrAddr
    hsmUnp hspqrHw hheap hk]
  have hsym37 : (tdCfg pl m pops).symAddr 37 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id := BitVec.add_zero _
  let ckb := keyToBytes32 ck.key
  have hckb32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hck_t16 : (ckb.take 16).length = 16 := by simp [hckb32]
  have hck_d20 : (ckb.drop 20 ++ leBytes32 ck.index).length = 16 := by simp [hckb32, leBytes32]
  iDestruct (u_split_l (ab 0), 692, [16, 4, 16, 220, 8, 8, 8, 24, 8, 8, 8, 360]) with [hu692] as
    [hu692a hu708 hu712 hu728 hu948 hu956 hu964 hu972 hu996 hu1004 hu1012 hu1020]
  td_hide hS24 [hsret hu0 hrecv hcnt hu16 htr hu292 hu728 hu972 hu1020 hsAddr hrAddr hsmUnp hspqrHw hheap hk]
  dsimp only [ptsToU64]; wp_steps
  td_unhide hS24 [hsret hu0 hrecv hcnt hu16 htr hu292 hu728 hu972 hu1020 hsAddr hrAddr hsmUnp hspqrHw hheap hk]
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (676 + 16)) (off2 := 692#64) rfl) with [hu692a] as h692
  iDestruct (ptsTo_ab_off_eq (off1 := BitVec.ofNat 64 (676 + 36)) (off2 := 712#64) rfl) with [hu712] as h712
  td_w128 h692, hck_t16; td_w128 h712, hck_d20
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 708#64) .full (leBytes32 w)) (zext64_trunc32 (word32OfBytesLE ((ckb.drop 16).take 4) 0)))) with [hu708] as h708
  iCombine h692 h708 h712 as hckIn
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 692) (b := 16) (c := 708) rfl, ← ab_add (ab 0) (a := 692) (b := 20) (c := 712) rfl])) with [hckIn] as hckIn
  iDestruct (pack_ck36_at (ab 0 + 692#64) ck (ab0_off_bound hab (off := 692) (len := 36) (by omega))) with [hckIn] as hck692
  td_recl 16, hck_d20, h660, r660; td_recl 16, hck_t16, h676, r676
  td_merge 292, [368, 16, 16], [hu292 r660 r676], hu292_400
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 1004#64) .full (leBytes64 p)) hsym37)) with [hu1004] as h1004
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 1012#64) .full (leBytes64 w))
    (show BitVec.zeroExtend 64 ((0x20#32 &&& 0xffff#32) ||| 0x60000000#32) = 0x60000020#64 from rfl))) with [hu1012] as h1012
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 956#64) .full (leBytes64 w))
    (show BitVec.zeroExtend 64 1#32 = 1#64 from rfl))) with [hu956] as h956
  td_hide hF23 [hsret hu0 hrecv hcnt hu16 hsender htr hu292_400 hck692 hu728 hu972 hu1020 hrAddr hsmUnp hspqrHw hk]
  td_call 23, 2, 1, protocolAddressFmtSpec,
    (E.hfmt_ok C.senderPtr (ab 0 + 996#64) (ab 0 + 948#64)
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) C.dqS C.senderName C.senderDev32 pa sa)
  iSplitL [hsAddr hu996 h1004 h1012 hu948 h956 hu964 hheap]
  · iSplit; · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 996) (len := 24) (by omega),
      ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 948) (len := 24) (by omega),
      Or.inr rfl, serviceIdParse_length_le_1048576 C.hsnd_sid, by omega, by omega⟩
    dsimp only [ptsToU64]
    rw [ab_add (ab 0) (a := 996) (b := 8) (c := 1004) rfl, ab_add (ab 0) (a := 996) (b := 16) (c := 1012) rfl,
        ab_add (ab 0) (a := 948) (b := 8) (c := 956) rfl, ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl]
    iFrame
  · iIntros %rfmt ⟨%pa1, %sa1, %fmtBytes, [%hfmtP hsAddr hu996 hfmtVec hheap]⟩
    wp_steps; wp_branch hnz_fmt
    · exfalso; exact absurd hfmtP.1 (by simpa using hnz_fmt)
    · td_unhide hF23 [hsret hu0 hrecv hcnt hu16 hsender htr hu292_400 hck692 hu728 hu972 hu1020 hrAddr hsmUnp hspqrHw hk]
      td_merge 972, [24, 24, 360], [hu972 hu996 hu1020], hu972_408
      iApply (td_blk25_ok E ab retPost tailPost hab C tr ck msgType fmtBytes pa1 sa1 mkg rs2 spqrOut salt
        hmt hch_ok hmfj hpqr_len hpqr_val hcmk_ok hcmk_dom hseed_lt (by omega) (by omega)
        hcmk hrecv hterm hsalt hmac_false)
      dsimp only [ptsToU64, td34SpqrPost]; iFrame
      iIntros %pa' %sa' %herrP hres
      iSpecialize hk with pa'; iSpecialize hk with sa'; iApply hk
      iSplit; · exact ⟨by omega, by omega⟩
      iExact hres

end Stage34

/-! ### Top-Level V2 Entry Proof & Headline `AbiCallOk` Theorem -/

private theorem td_v2_mac_fail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (sd : ProtoSessionData) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl) :
    let abi := tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail
    ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
      AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
        cliHandshakeTryDecryptHints.layout.allocaOffs ab →
      (ctx ∗ abi.pre (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) ∗
        ptsToUninit (ab 0) 1380) ⊢
      tdWp pl m pops ab
        (fun _ => abi.post (CallSig.regsOfVals (cLocs 7)
            [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {} ∗
          ptsToUninit (ab 0) 1380)
        (fun _ => abi.post (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {})
        0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] := by
  intro abi ab a0 a1 a2 a3 a4 a5 a6 hab
  dsimp only [abi, tryDecryptMacFailSpec, CallSig.regsOfVals, cLocs, RegLoc.write,
    AtomSep.ABI.V2.writeGpr8, AbiVal.as64]
  iStart as [#hctx [%hpre hsret hstate hsAddr hrAddr hsmOwn hcoins hhw hheap] huAll]
  rcases hpre with ⟨h0, h1, h2, h3, h4, h5, h6, _, _, hsret48, _, _, hsend_nz, _, _, _,
    hsm_nz, hsm_al, hsm_addrs, hbd, hpath, hpa_tot, hsa_tot⟩
  change a0 = sretPtr at h0; change a1 = statePtr at h1; change a2 = senderPtr at h2
  change a3 = receiverPtr at h3; change a4 = smPtr at h4
  change a5.truncate 8 = messageTypeByte msgType at h5; change a6 = sessType at h6
  subst a0; subst a1; subst a2; subst a3; subst a4; subst a6
  rcases hbd with ⟨hlik_len, hrik_len, _, hsnd_sid, hrcp_sid, hsm_ser_lo, hsm_ser_hi, hsm_pqr, _, htr_all⟩
  rcases hpath with ⟨localIk, remoteIk, tr0, oldSc0, rk1_0, recvCk0, h32_0, rk2_0, sendCk0,
    rs'0, mkg0, rs2_0, spqrOut0, salt0, hloc_ok, hrem_ne, hrem_ok, htr0_ok, hrcs0_lt5,
    hfind0_none, hsc0_some, hcc1_0, hcc2_0, hdh0, hcmk0, hspqr0, hterm0, hsalt0, hmac0⟩
  dsimp only [SignalMessageOwn, CliHwStorageInv]
  iDestruct hsmOwn as ⟨%smPad, [%hsmP hsmPqr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p]⟩
  iDestruct hhw as [haesHw hspqrHw]
  have hrc_ex : (∃ tr, pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain := fun ⟨tr, htr⟩ => (htr_all _ tr htr).1
  have hmt_zext : (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = messageTypeByte msgType := by
    rw [show (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = a5.truncate 8 by bv_omega]; exact h5
  iApply (td_blk0_to_8_ok E ab _ _ hab sretPtr statePtr senderPtr receiverPtr smPtr a5 sessType
    dqS dqR sd localIk remoteIk senderName senderDev32 recipientName recipientDev32
    hlik_len hrik_len hloc_ok hrem_ne hrem_ok)
  iFrame
  iIntros %selfW %hself [hu0 hsender hu28 hstate hsAddr hrAddr]
  iApply (td_blk8_to_24_45_ok E ab _ _ hab statePtr selfW sretPtr smPtr
    (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr (BitVec.zeroExtend 64 (a5.truncate 32)) senderPtr
    dqSm sd (evalIsSelfSend sd recipientName senderName) tr0 oldSc0 rk1_0 recvCk0 sm physAvail slotsAvail
    hself (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega)
    (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega) hrc_ex htr0_ok hfind0_none hsc0_some hcc1_0)
  iFrame
  iIntros %pa2 %sa2 %hp2 [hu0 hrecv hcnt hu16 hsender htrMid hu444 hstate hsmPk hsmC hheap]
  rcases htr_all _ tr0 htr0_ok with ⟨_, _, hmfj_fn, hdh_ok, hpqr_len, hpqr_val, _, hseed_lt, _, _, hvm, _, hcmk_ok, _, hcmk_dh⟩
  iApply (td_blk45_to_24_ok E ab _ _ hab (BitVec.zeroExtend 64 (a5.truncate 32)) smPtr sretPtr statePtr nextPtr
    dqSm dqTape tr0 oldSc0 rk1_0 recvCk0 rk2_0 sendCk0 sm tape pa2 sa2 hsc0_some hcc1_0 h32_0 hrcs0_lt5
    (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega)
    hevict hcc2_0)
  iFrame
  iIntros %rs' %pa3 %sa3 %hdhP [hu0 htr hu292 h660 h676 hu692 hsmPk hcoins hheap]
  rcases hdhP with ⟨hdh, hpa3, hsa3⟩
  rw [hdh0] at hdh; injection hdh with hdh; injection hdh with hrs'; subst hrs'
  have hmfj' : rs'0.maxForwardJumps ≤ 25000 := by
    unfold evalDhRatchetStep at hdh0
    rw [hsc0_some] at hdh0; dsimp only at hdh0; rw [hcc1_0] at hdh0; dsimp only at hdh0
    rw [dite_eq_left h32_0, hcc2_0] at hdh0
    simp only [Option.some.injEq, Prod.mk.injEq] at hdh0
    rw [← hdh0.1]; exact hmfj_fn rfl
  let C : Td34Ctx pops :=
    { msgType32 := BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (a5.truncate 32)).truncate 32)
      smPtr, sretPtr, statePtr, receiverPtr, senderPtr, dqS, dqR, dqSm, sm, smAddrs, smPad
      senderName, senderDev32, recipientName, recipientDev32
      hsret48, hsender_nz := hsend_nz, hsm_nz, hsm_al, hsm120 := hsmP.1, hsmPad := hsmP.2
      hsm_ser_lo, hsm_ser_hi, hsm_addrs, hsm_pqr, hsnd_sid, hrcp_sid, hvm }
  iApply (td_blk24_ok E ab _ _ hab C { tr0 with ratchet := rs'0 } recvCk0 msgType pa3 sa3
    mkg0 rs2_0 spqrOut0 salt0 (by dsimp only [C]; rw [zext64_trunc32]; exact hmt_zext)
    (hdh_ok rs'0 recvCk0 hdh0) hmfj' hpqr_len hpqr_val hcmk_ok
    (hcmk_dh hfind0_none rs'0 recvCk0 msgType hdh0) (dhRatchetStep_seed_len_lt hseed_lt hdh0)
    (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega)
    hcmk0 hspqr0 hterm0 hsalt0 hmac0)
  dsimp only [C, SmUnpacked, td34SpqrPost]; iFrame
  iIntros %pa' %sa' %herrP [hpoll hsAddr hrAddr hsmOwn hspqrHw hheap hall]
  iSplitR [hall]
  · iExists pa', sa', (pops.trSessionAfter sd), (nextPtr + 32#64), (tape.drop 32)
    iSplit; · exact ⟨by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega,
      by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega⟩
    dsimp only [SignalMessageOwn, CliHwStorageInv]; iFrame
  · iExact hall

/-- Narrow-context `AbiCallOk` contract for `try_decrypt_with_state<Coins>` on
the MAC-failure path, preserving `MacFailSpeOwn` (`tag = 24 ≠ 23`). -/
theorem try_decrypt_with_state_mac_fail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
        dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
        senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  td_lift_mod16 m pops
    (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    (td_ctx_code hctx)
    (Entails.trans (AtomSep.affine_elim ctx)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers tryDecryptWithStateAtom.id)))
    (by dsimp only [tryDecryptMacFailSpec, tryDecryptStackNeed, tdMcs, cliHandshakeTryDecryptHints]; omega)
    (fun _ => rfl) (fun _ _ => rfl)
    (td_v2_mac_fail_ok ⟨hpl, hndef_mc, hctx, hrt, hm, pext, hfmt_ok, hmlkem⟩
      sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32
      tape physAvail slotsAvail hevict)

end BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr

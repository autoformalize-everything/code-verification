/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import ProofLib.VDec -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TightSize -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import GeneratedLean.VDec.CliSpqrSendDecomp -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendDropPb
import LibsignalBinary.Proofs.Cli.SpqrSendDropStates
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf
import ProofLib.IPM
import LibsignalBinary.Proofs.Cli.VDecIpmTactics

/-!
# VDec Base Environment & Shared Exit Blocks for `spqr::send::<Coins>` (`Cli.SpqrSendVDecBase`)

Defines the unified 76-entry `CalleeEnv` (`cliSpqrSendCallees`), proves `CalleeAbiEnv` once
(`cliSpqrSendCallees_ok`), and proves shared exit / epilogue IR blocks (`B99..B102`, `B14`)
for `GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendIR`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono pers_dup
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error EncodingError MlKem Epoch Chunk PolyEncoder PolyDecoder Authenticator
  ChainEpoch Chain EpochSecret States Message spqrPolyApi spqrAuthApi
  VersionNegotiationPB ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB
  ProtoAuthenticator ProtoPolynomialEncoder ProtoPolynomialDecoder
  PolynomialEncoder PolynomialDecoder V1State PqRatchetState
  protoPolyEncoderToPb protoPolyDecoderToPb
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice (mlkemPk1Spec mlkemPk2Spec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF BOkTight)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx coinsFillUninitSpec coinsFillSpec coins_fill_uninit_sym_ok coins_fill_sym_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  CliSpqrSendPlacement CliSpqrSendLoadedCtx spqrSendCoinsAtom
  roDataAtomLoaded_ptsTo_bounds
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ProtoAuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn
  EpochDirectionPBOwn ChainEpochPBOwn ChainPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  StatesOwn PolynomialEncoderPBOwn PolynomialDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn UnchunkedHeaderSentPBOwn UnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn UnchunkedNoHeaderReceivedPBOwn UnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn UnchunkedCt2SentPBOwn
  ChunkedHeaderSentPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn
  OptPolyEncoderPBOwn OptUnchunkedCt1SentPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  spqrDecodeStateSpec statesFromPbSpec statesIntoPbSpec
  polyEncoderNextChunkPtrSpec sendChunkSingleSpec sendChunkBraidSpec
  authUpdateCallSpec authMacHdrCallSpec polyEncoderEncodeBytesCallSpec hkdfToVecCallSpec
  chainFromPbSpec chainIntoPbSpec chainFromVnCallSpec chainAddEpochCallSpec
  chainSendKeyCallSpec messageSerializeCallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets CliSpqrSendExtDeps SignalMessageBuilder MkgGenerator NextChunkExtraPre NextChunkExtraPost
  mlkemFromSeedCallSpec mlkemEncaps1CallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  polyEncoderEncodeBytesTag64CallSpec polyEncoderNextChunkTag64PtrSpec sendChunkBraidTag64Spec
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk deallocOk_of_runtime freeBlockNoRefundSpec dealloc_no_refund_ok
  dropGlueFixedSpec dropSliceChainEpochFixedSpec dropSliceChainEpochEmptySpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (
  drop_slice_chain_epoch_fixed_ok drop_slice_chain_epoch_empty_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropPb (
  drop_opt_pb_ct1_sent_fixed_ok drop_pb_chain_fixed_ok drop_opt_pb_poly_encoder_fixed_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropStates (drop_states_fixed_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec ratchet_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (
  prostEncodedLenSpec prostMsgEncodeChainParamsCapSpec
  prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
  msg_enc_chain_params_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (
  msg_enc_authenticator_cap_atom_ok msg_enc_epoch_direction_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec (
  msg_enc_poly_decoder_cap_atom_ok msg_enc_proto_poly_decoder_cap_atom_ok
  msg_enc_poly_encoder_cap_atom_ok msg_enc_proto_poly_encoder_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode (
  msg_enc_ek_sent_ct1_received_cap_atom_ok msg_enc_ct1_sent_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendRawVec (
  ratchetRawVecSubStackNeed ratchetDoReserveSpec ratchet_do_reserve_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  polyEncoder_encodedLen_eq polyDecoder_encodedLen_eq
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf (
  enc_len_poly_encoder_ok enc_len_proto_poly_encoder_ok
  enc_len_poly_decoder_ok enc_len_proto_poly_decoder_ok
  enc_len_uc_keys_unsampled_ok enc_len_uc_no_header_recv_ok enc_len_uc_ct2_sent_ok
  enc_len_uc_ek_sent_ok enc_len_uc_header_recv_ok enc_len_uc_header_sent_ok
  enc_len_uc_ek_sent_ct1_recv_ok enc_len_uc_ct1_sent_ok enc_len_uc_ct1_sent_ek_recv_ok
  enc_len_epoch_ok enc_len_chain_ok enc_len_ch_header_sent_ok enc_len_ch_ct1_sampled_ok
  enc_len_v1_state_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (
  chainSendKeyPanicSpec CliSpqrSendPanicExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (sendChainCalleeStack)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendMachCFG cliSpqrSendIR)
open VDec.IR (AllocaId CalleeEnv IRReaches Val wpOps)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret calleeEntryOk_data abiCallSpec abiCallSpecSret
)

/-! ## 1. Unified `CalleeEnv` for `cliSpqrSendMachCFG` (All 76 `symSigs`) -/

@[expose, reducible] def cliSpqrSendCalleeList {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (p8 p9 p10 p25 : VDec.IR.IRCallSpec → Prop) : List (VDec.IR.IRCallSpec → Prop) :=
  let ncPre pa sa := NextChunkExtraPre pl m.Heap B pa sa
  let ncPost pa sa := NextChunkExtraPost pl m.Heap B pa sa
  let sendSingle (sz : Nat) : VDec.IR.IRCallSpec → Prop := fun s =>
    ∃ TailOwn selfPtr sretPtr enc enc' chunk pa sa,
      Relocatable sz TailOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
      s = abiCallSpecSret 1 0 (sendChunkSingleSpec m.Block sz 64 TailOwn selfPtr sretPtr enc enc' chunk
        (ncPre pa sa) (ncPost pa sa) B.nextChunkStack)
  let dropFix (sz stk : Nat) {α : Type} (own : BitVec 64 → Dfrac → α → SepProp) : VDec.IR.IRCallSpec → Prop :=
    fun s => ∃ ptr v pa sa, s = abiCallSpec 1 0 (dropGlueFixedSpec m.Heap ptr sz (own ptr .full v) pa sa stk)
  let msgFix {α : Type} (own : BitVec 64 → Dfrac → α → SepProp) (enc : α → List (BitVec 8)) (stk : Nat) :
      VDec.IR.IRCallSpec → Prop := fun s => ∃ msgPtr vecPtr bufPtr dq v cap bs,
    s = abiCallSpec 2 1 (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr (own msgPtr dq v) (enc v) cap bs stk)
  let msgDyn {α : Type} (own : BitVec 64 → Dfrac → α → SepProp) (enc : BitVec 32 → α → List (BitVec 8)) (stk : Nat) :
      VDec.IR.IRCallSpec → Prop := fun s => ∃ tag msgPtr vecPtr bufPtr dq v cap bs,
    s = abiCallSpec 3 1 (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr (own msgPtr dq v) (enc tag v) cap bs stk)
  let encLen {α : Type} (own : BitVec 64 → Dfrac → α → SepProp) (len : α → Nat) (stk : Nat) :
      VDec.IR.IRCallSpec → Prop := fun s => ∃ selfPtr dq v,
    s = abiCallSpec 1 1 (prostEncodedLenSpec selfPtr (own selfPtr dq v) (len v) stk)
  [ -- [0] __rust_alloc (2, 1)
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    -- [1] __rust_dealloc (3, 0)
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    -- [2] __rust_alloc_zeroed (2, 1)
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa (Nat.max 48 callocStack)),
    -- [3] __rust_no_alloc_shim_is_unstable_v2 (0, 0)
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    -- [4] spqr::decode_state (1, 0, sret)
    fun s => ∃ vecHdrPtr sretPtr dq bs pa sa, bs.length ≤ 300000 ∧ TopStateTight F K bs ∧
      s = abiCallSpecSret 1 0 (spqrDecodeStateSpec m.Heap m.Block vecHdrPtr sretPtr dq bs pa sa
        (B.decodeStatePhys bs.length) (B.decodeStateSlots bs.length) B.decodeStateStack),
    -- [5] spqr::chain_from_version_negotiation (1, 0, sret)
    fun s => ∃ vnPtr sretPtr dqVn vn pa sa,
      s = abiCallSpecSret 1 0 (chainFromVnCallSpec F m.Heap m.Block vnPtr sretPtr dqVn vn pa sa
        B.chainFromVnPhys B.chainFromVnSlots B.chainFromVnStack),
    -- [6] States::from_pb (1, 0, sret)
    fun s => ∃ pbPtr sretPtr pb pa sa, (∃ st0, BOkTight (F := F) st0 ∧ pb = st0.into_pb) ∧
      s = abiCallSpecSret 1 0 (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb pa sa
        B.statesFromPbPhys B.statesFromPbSlots B.statesFromPbStack),
    -- [7] States::into_pb (1, 0, sret)
    fun s => ∃ selfPtr sretPtr, ∃ st : States spqrPolyApi (spqrAuthApi F), ∃ pa sa, BOkTight (F := F) st ∧
      s = abiCallSpecSret 1 0 (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st pa sa
        B.statesIntoPbPhys B.statesIntoPbSlots B.statesIntoPbStack),
    -- [8..10] KeyPairCompressedBytes::{pk1, pk2, from_seed}
    p8, p9, p10,
    -- [11] Ct1Sampled::send_ct1_chunk (1, 0, sret)
    fun s => ∃ UcOwn selfPtr sretPtr enc enc' dec chunk pa sa,
      Relocatable 0x80 UcOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
      s = abiCallSpecSret 1 0 (sendChunkBraidTag64Spec m.Block 0x80 64 UcOwn selfPtr sretPtr enc enc' dec chunk
        (ncPre pa sa) (ncPost pa sa) B.nextChunkStack),
    -- [12] HeaderSent::send_ek_chunk (1, 0, sret)
    fun s => ∃ UcOwn selfPtr sretPtr enc enc' dec chunk pa sa,
      Relocatable 0x50 UcOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
      s = abiCallSpecSret 1 0 (sendChunkBraidSpec m.Block 0x50 64 UcOwn selfPtr sretPtr enc enc' dec chunk
        (ncPre pa sa) (ncPost pa sa) B.nextChunkStack),
    -- [13] Authenticator::update (4, 0)
    fun s => ∃ selfPtr kPtr dqK auth ep k pa sa, auth.rootKey.length = 32 ∧ k.length = 32 ∧
      s = abiCallSpec 4 0 (authUpdateCallSpec F m.Heap m.Block selfPtr kPtr dqK auth ep k pa sa
        B.authUpdatePhys B.authUpdateSlots B.authUpdateStack),
    -- [14] Authenticator::mac_hdr (4, 0, sret)
    fun s => ∃ selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac pa sa, hdr.length = 64 ∧
      s = abiCallSpecSret 4 0 (authMacHdrCallSpec F m.Heap m.Block selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac pa sa
        B.authMacHdrPhys B.authMacHdrSlots B.authMacHdrStack),
    -- [15] EkReceivedCt1Sampled::send_ct1_chunk, [16] Ct1Received::send_ek_chunk
    sendSingle 0x80, sendSingle 0x68,
    -- [17] Message::serialize (2, 0, sret)
    fun s => ∃ msgPtr sretPtr dqMsg msg idx pa sa,
      s = abiCallSpecSret 2 0 (messageSerializeCallSpec m.Heap m.Block msgPtr sretPtr dqMsg msg idx pa sa
        B.msgSerializePhys B.msgSerializeSlots B.msgSerializeStack),
    -- [18] Ct2Sampled::send_ct2_chunk
    sendSingle 0x38,
    -- [19] Chain::from_pb (1, 0, sret)
    fun s => ∃ pbPtr sretPtr pb pa sa,
      s = abiCallSpecSret 1 0 (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa m.freeStackNeed),
    -- [20] Chain::into_pb (1, 0, sret)
    fun s => ∃ selfPtr sretPtr ch pa sa,
      s = abiCallSpecSret 1 0 (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch pa sa m.mallocStackNeed m.freeStackNeed),
    -- [21] Chain::send_key (2, 0, sret) — ok and panic
    fun s =>
      (∃ selfPtr sretPtr ch ch' ep res pa sa,
        s = abiCallSpecSret 2 0 (chainSendKeyCallSpec F m.Heap m.Block selfPtr sretPtr ch ch' ep res pa sa
          B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack)) ∨
      (∃ selfPtr sretPtr ch ep pa sa,
        s = abiCallSpecSret 2 0 (chainSendKeyPanicSpec F m.Heap m.Block selfPtr sretPtr ch ep .ctrOverflow abortPre pa sa
          B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack)),
    -- [22] Chain::add_epoch (2, 0)
    fun s => ∃ selfPtr esPtr ch ch' es pa sa,
      s = abiCallSpec 2 0 (chainAddEpochCallSpec F m.Heap m.Block selfPtr esPtr ch ch' es pa sa
        (B.chainAddEpochPhys ch.links.length) (B.chainAddEpochSlots ch.links.length) B.chainAddEpochStack),
    -- [23] KeysSampled::send_hdr_chunk
    sendSingle 0x68,
    -- [24] hkdf_to_vec (7, 0, sret)
    fun s => ∃ saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo salt ikm info okmLen pa sa,
      okmLen ≤ 64 ∧
      s = abiCallSpecSret 7 0 (hkdfToVecCallSpec F m.Heap m.Block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen pa sa B.hkdfToVecPhys B.hkdfToVecSlots B.hkdfToVecStack),
    -- [25] mlkem::encapsulate1, [26] GlobalLogger::log (dead)
    p25, fun _ => False,
    -- [27] PolyEncoder::next_chunk (1, 0, sret)
    fun s =>
      (∃ encPtr chunkPtr enc enc' chunk pa sa,
        (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
        s = abiCallSpecSret 1 0 (polyEncoderNextChunkPtrSpec m.Block encPtr chunkPtr enc enc' chunk
          (ncPre pa sa) (ncPost pa sa) B.nextChunkStack)) ∨
      (∃ encPtr chunkPtr enc enc' chunk pa sa,
        (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
        s = abiCallSpecSret 1 0 (polyEncoderNextChunkTag64PtrSpec m.Block encPtr chunkPtr enc enc' chunk
          (ncPre pa sa) (ncPost pa sa) B.nextChunkStack)),
    -- [28] PolyEncoder::encode_bytes (2, 0, sret)
    fun s =>
      (∃ sretPtr msgPtr dqMsg msg res pa sa,
        s = abiCallSpecSret 2 0 (polyEncoderEncodeBytesCallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
          (B.encodeBytesPhys msg.length) (B.encodeBytesSlots msg.length) B.encodeBytesStack)) ∨
      (∃ sretPtr msgPtr dqMsg msg res pa sa,
        s = abiCallSpecSret 2 0 (polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
          (B.encodeBytesPhys msg.length) (B.encodeBytesSlots msg.length) B.encodeBytesStack)),
    -- [29] memcpy, [30] signal_session_coins_fill
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun s =>
      (∃ dqTape dstPtr nextPtr len tape, s = abiCallSpec 2 1 (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape)) ∨
      (∃ dqTape dstPtr nextPtr oldDst tape, s = abiCallSpec 2 1 (coinsFillSpec pl dqTape dstPtr nextPtr oldDst tape)),
    -- [31..34] drop_glue atoms
    dropFix 0x38 (64 + m.freeStackNeed) (OptPolyEncoderPBOwn m.Block),
    dropFix 0x80 (32 + m.freeStackNeed) (OptUnchunkedCt1SentPBOwn m.Block),
    dropFix 0x50 (48 + m.freeStackNeed) (ChainPBOwn m.Block),
    dropFix 0x3a0 (64 + m.freeStackNeed) (StatesOwn (F := F) m.Block),
    -- [35] dropSliceChainEpochAtom (2, 0)
    fun s =>
      (∃ basePtr es pa sa, s = abiCallSpec 2 0 (dropSliceChainEpochFixedSpec m.Heap m.Block basePtr es pa sa (32 + m.freeStackNeed))) ∨
      (∃ basePtr pa sa, s = abiCallSpec 2 0 (dropSliceChainEpochEmptySpec m.Heap basePtr pa sa (32 + m.freeStackNeed))),
    -- [36] ratchetEncodeVarintAtom, [37] msgEncChainParamsAtom
    fun s => ∃ val vecPtr bufPtr cap bs, s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    fun s => ∃ tag p vecPtr bufPtr cap bs, s = abiCallSpec 4 1 (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs),
    -- [38] msgEncAuthenticatorAtom
    msgFix (ProtoAuthenticatorOwn m.Block) (encodeMessage ProtoAuthenticator.encodeRaw 2#32) 112,
    -- [39] msgEncPolyDecoderAtom
    fun s =>
      msgDyn (PolynomialDecoderPBOwn m.Block) (encodeMessage PolynomialDecoder.encodeRaw) 176 s ∨
      msgDyn (ProtoPolyDecoderOwn m.Block) (fun t pb => encodeMessage PolynomialDecoder.encodeRaw t (protoPolyDecoderToPb pb)) 176 s,
    -- [40] msgEncPolyEncoderAtom
    fun s =>
      msgFix (PolynomialEncoderPBOwn m.Block) (encodeMessage PolynomialEncoder.encodeRaw 2#32) 176 s ∨
      msgFix (ProtoPolyEncoderOwn m.Block) (fun pb => encodeMessage PolynomialEncoder.encodeRaw 2#32 (protoPolyEncoderToPb pb)) 176 s,
    -- [41..43] msgEnc{EpochDirection, EkSentCt1Received, Ct1Sent}Atom
    msgDyn (EpochDirectionPBOwn m.Block) (encodeMessage EpochDirectionPB.encodeRaw) 112,
    msgFix (UnchunkedEkSentCt1ReceivedPBOwn m.Block) (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32) 176,
    msgFix (UnchunkedCt1SentPBOwn m.Block) (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32) 176,
    -- [44] ratchetDoReserveAtom
    fun s => ∃ selfPtr oldCap bs pa sa,
      s = abiCallSpec 3 1 (ratchetDoReserveSpec m.Heap m.Block selfPtr oldCap bs pa sa (ratchetRawVecSubStackNeed m)),
    -- [45..60] encLen*Atom
    encLen (UnchunkedCt1SentEkReceivedPBOwn m.Block) V1State.Unchunked.Ct1SentEkReceived.encodedLen 16,
    encLen (UnchunkedCt2SentPBOwn m.Block) V1State.Unchunked.Ct2Sent.encodedLen 16,
    encLen (ChainEpochPBOwn m.Block) ChainEpochPB.encodedLen 16,
    encLen (UnchunkedKeysUnsampledPBOwn m.Block) V1State.Unchunked.KeysUnsampled.encodedLen 16,
    fun s => encLen (PolynomialEncoderPBOwn m.Block) PolynomialEncoder.encodedLen 16 s ∨
      encLen (ProtoPolyEncoderOwn m.Block) (fun v => PolynomialEncoder.encodedLen (protoPolyEncoderToPb v)) 16 s,
    encLen (UnchunkedHeaderReceivedPBOwn m.Block) V1State.Unchunked.HeaderReceived.encodedLen 16,
    encLen (V1StatePBOwn m.Block) V1State.encodedLen 80,
    encLen (ChainPBOwn m.Block) ChainPB.encodedLen 96,
    encLen (ChunkedCt1SampledPBOwn m.Block) V1State.Chunked.Ct1Sampled.encodedLen 48,
    encLen (UnchunkedCt1SentPBOwn m.Block) V1State.Unchunked.Ct1Sent.encodedLen 16,
    encLen (UnchunkedHeaderSentPBOwn m.Block) V1State.Unchunked.HeaderSent.encodedLen 16,
    fun s => encLen (PolynomialDecoderPBOwn m.Block) PolynomialDecoder.encodedLen 16 s ∨
      encLen (ProtoPolyDecoderOwn m.Block) (fun v => PolynomialDecoder.encodedLen (protoPolyDecoderToPb v)) 16 s,
    encLen (ChunkedHeaderSentPBOwn m.Block) V1State.Chunked.HeaderSent.encodedLen 48,
    encLen (UnchunkedEkSentPBOwn m.Block) V1State.Unchunked.EkSent.encodedLen 16,
    encLen (UnchunkedEkSentCt1ReceivedPBOwn m.Block) V1State.Unchunked.EkSentCt1Received.encodedLen 16,
    encLen (UnchunkedNoHeaderReceivedPBOwn m.Block) V1State.Unchunked.NoHeaderReceived.encodedLen 16,
    -- [61..75] .rodata & data symbols
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

/-- Non-ML-KEM `CalleeEnv` (`[8]`, `[9]`, `[10]`, `[25]` disabled), used by all 9 non-ML-KEM
arms, `b50_chain_*`, drop, and state-encode VDec shards. -/
@[expose] def cliSpqrSendCallees {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) : CalleeEnv :=
  calleeEnvOfList pl cliSpqrSendMachCFG.symSigs
    (cliSpqrSendCalleeList pl m F K B abortPre callocStack
      (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))

/-- Full ML-KEM-enabled `CalleeEnv` used by `SpqrSendVDecArmKU` (`[8]`, `[9]`, `[10]`) and
`SpqrSendVDecArmHR` (`[25]`). -/
@[expose] def cliSpqrSendCalleesWithMlKem {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) : CalleeEnv :=
  calleeEnvOfList pl cliSpqrSendMachCFG.symSigs
    (cliSpqrSendCalleeList pl m F K B abortPre callocStack
      (fun s => s = abiCallSpec 1 1 mlkemPk1Spec)
      (fun s => s = abiCallSpec 1 1 mlkemPk2Spec)
      (fun s => ∃ seedPtr sretPtr dqSeed seed,
        s = abiCallSpecSret 1 0 (mlkemFromSeedCallSpec K seedPtr sretPtr dqSeed seed B.mlkemFromSeedStack))
      (fun s => ∃ hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand,
        s = abiCallSpecSret 7 0 (mlkemEncaps1CallSpec K hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand B.mlkemEncaps1Stack)))

/-- Parametric `CalleeEnv` enabling ML-KEM entries (`[8]`, `[9]`, `[10]`, `[25]`) iff `useMlKem = true`. -/
@[expose] def cliSpqrSendCalleesFor {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool) : CalleeEnv :=
  calleeEnvOfList pl cliSpqrSendMachCFG.symSigs
    (cliSpqrSendCalleeList pl m F K B abortPre callocStack
      (fun s => useMlKem = true ∧ s = abiCallSpec 1 1 mlkemPk1Spec)
      (fun s => useMlKem = true ∧ s = abiCallSpec 1 1 mlkemPk2Spec)
      (fun s => useMlKem = true ∧ ∃ seedPtr sretPtr dqSeed seed,
        s = abiCallSpecSret 1 0 (mlkemFromSeedCallSpec K seedPtr sretPtr dqSeed seed B.mlkemFromSeedStack))
      (fun s => useMlKem = true ∧ ∃ hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand,
        s = abiCallSpecSret 7 0 (mlkemEncaps1CallSpec K hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand B.mlkemEncaps1Stack)))

private theorem wpOpStep_mono_callees {c1 c2 : CalleeEnv} {ab : AllocaId → BitVec 64}
    (hsym : c1.symAddr = c2.symAddr)
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ a s, c1.hasCallAddr a s → c2.hasCallAddr a s)
    {op env P} {k : List Val → SepProp → Prop}
    (h : VDec.IR.wpOpStep c1 ab op env P k) : VDec.IR.wpOpStep c2 ab op env P k := by
  cases op with
  | pure _ _ => simpa only [VDec.IR.wpOpStep, hsym] using h
  | call sym _ _ vretCount =>
    cases vretCount <;> (rcases h with ⟨spec, R, hc, hpre, hk⟩; exact ⟨spec, R, hcall sym spec hc, hpre, hk⟩)
  | callIndirect _ _ _ _ va vr =>
    cases va <;> cases vr
    · rcases h with ⟨spec, R, hc, hs, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hpre, hk⟩
    all_goals (rcases h with ⟨spec, R, hc, hs, hva, hvr, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hva, hvr, hpre, hk⟩)
  | _ => exact h

private theorem wpOps_mono_callees {c1 c2 : CalleeEnv} {ab : AllocaId → BitVec 64}
    (hsym : c1.symAddr = c2.symAddr)
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ a s, c1.hasCallAddr a s → c2.hasCallAddr a s)
    {ops env P} {k : List Val → SepProp → Prop}
    (h : wpOps c1 ab ops env P k) : wpOps c2 ab ops env P k := by
  induction h with
  | nil hk => exact .nil hk
  | step hstep _ ih => exact .step (wpOpStep_mono_callees hsym hcall haddr hstep) ih
  | conseq hp _ ih => exact .conseq hp ih
  | bupd _ ih => exact .bupd ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih

private theorem wpTerm_mono_callees {c1 c2 : CalleeEnv}
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ a s, c1.hasCallAddr a s → c2.hasCallAddr a s)
    (htail : ∀ sym s, c1.hasTailCall sym s → c2.hasTailCall sym s)
    {onJump onRet onTailRet t env P allocas ab}
    (h : VDec.IR.wpTerm c1 onJump onRet t env P allocas ab onTailRet) :
    VDec.IR.wpTerm c2 onJump onRet t env P allocas ab onTailRet := by
  cases t with
  | tailCall sym _ =>
    cases allocas <;> (rcases h with ⟨spec, R, hc, hpre, hk⟩; exact ⟨spec, R, htail sym spec hc, hpre, hk⟩)
  | callNoRet sym _ =>
    rcases h with ⟨spec, R, hc, hpre, hk⟩
    exact ⟨spec, R, hcall sym spec hc, hpre, hk⟩
  | tailCallIndirect _ _ va vr =>
    cases va <;> cases vr <;> cases allocas
    · rcases h with ⟨spec, R, hc, hs, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hpre, hk⟩
    · rcases h with ⟨spec, R, hc, hs, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hpre, hk⟩
    all_goals (rcases h with ⟨spec, R, hc, hs, hva, hvr, hpre, hk⟩; exact ⟨spec, R, haddr _ spec hc, hs, hva, hvr, hpre, hk⟩)
  | _ => exact h

theorem irReaches_mono_callees {fn : VDec.IR.IRFn} {c1 c2 : CalleeEnv}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hsym : c1.symAddr = c2.symAddr)
    (hcall : ∀ sym s, c1.hasCall sym s → c2.hasCall sym s)
    (haddr : ∀ a s, c1.hasCallAddr a s → c2.hasCallAddr a s)
    (htail : ∀ sym s, c1.hasTailCall sym s → c2.hasTailCall sym s)
    {bid args P} (h : IRReaches fn c1 ab post bid args P tailPost) :
    IRReaches fn c2 ab post bid args P tailPost := by
  induction h with
  | conseq hp _ ih => exact .conseq hp ih
  | bupd hp _ ih => exact .bupd hp ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih
  | step_block hget hblk _ ih =>
    refine VDec.IR.IRReachesCore.step_block hget ?_ ih
    dsimp only [VDec.IR.wpBlock] at hblk ⊢
    refine wpOps_mono_callees hsym hcall haddr (VDec.IR.wpOps_mono (fun _ _ ht => wpTerm_mono_callees hcall haddr htail ht) hblk)

private theorem calleePredAt_mono :
    ∀ {xs ys : List (VDec.IR.IRCallSpec → Prop)},
      List.Forall₂ (fun P Q => ∀ s, P s → Q s) xs ys →
      ∀ sym s, VDec.Lift.calleePredAt xs sym s → VDec.Lift.calleePredAt ys sym s
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, .cons hp _, 0, s, h => hp s h
  | _ :: _, _ :: _, .cons _ hrest, sym + 1, s, h => calleePredAt_mono hrest sym s h

private theorem calleePredAt_cliSpqrSend_mono {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    {p8 p9 p10 p25 q8 q9 q10 q25 : VDec.IR.IRCallSpec → Prop}
    (h8 : ∀ s, p8 s → q8 s) (h9 : ∀ s, p9 s → q9 s)
    (h10 : ∀ s, p10 s → q10 s) (h25 : ∀ s, p25 s → q25 s) :
    ∀ sym s,
      VDec.Lift.calleePredAt (cliSpqrSendCalleeList pl m F K B abortPre callocStack p8 p9 p10 p25) sym s →
      VDec.Lift.calleePredAt (cliSpqrSendCalleeList pl m F K B abortPre callocStack q8 q9 q10 q25) sym s := by
  refine calleePredAt_mono ?_
  unfold cliSpqrSendCalleeList
  refine .cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h)
    (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h)
    (.cons h8 (.cons h9 (.cons h10
    (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h)
    (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h)
    (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h)
    (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons h25 ?_)))))))))))))))))))))))))
  repeat first | exact .nil | refine .cons (fun _ h => h) ?_

theorem irReaches_cliSpqrSend_to_for {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {bid args P}
    (h : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab post bid args P tailPost) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem) ab post bid args P tailPost :=
  let hm := calleePredAt_cliSpqrSend_mono pl m F K B abortPre callocStack
    (fun _ => False.elim) (fun _ => False.elim) (fun _ => False.elim) (fun _ => False.elim)
  irReaches_mono_callees
    (c1 := cliSpqrSendCallees pl m F K B abortPre callocStack)
    (c2 := cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem)
    rfl hm (fun _ _ h => h) hm h

theorem irReaches_cliSpqrSend_to_withMlKem {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {bid args P}
    (h : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab post bid args P tailPost) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack) ab post bid args P tailPost :=
  let hm := calleePredAt_cliSpqrSend_mono pl m F K B abortPre callocStack
    (fun _ => False.elim) (fun _ => False.elim) (fun _ => False.elim) (fun _ => False.elim)
  irReaches_mono_callees
    (c1 := cliSpqrSendCallees pl m F K B abortPre callocStack)
    (c2 := cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack)
    rfl hm (fun _ _ h => h) hm h

theorem irReaches_cliSpqrSendWithMlKem_to_for {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {bid args P}
    (h : IRReaches cliSpqrSendIR (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack) ab post bid args P tailPost) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesFor pl m F K B abortPre callocStack true) ab post bid args P tailPost :=
  let hm := calleePredAt_cliSpqrSend_mono pl m F K B abortPre callocStack
    (fun _ h => ⟨rfl, h⟩) (fun _ h => ⟨rfl, h⟩) (fun _ h => ⟨rfl, h⟩) (fun _ h => ⟨rfl, h⟩)
  irReaches_mono_callees
    (c1 := cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack)
    (c2 := cliSpqrSendCalleesFor pl m F K B abortPre callocStack true)
    rfl hm (fun _ _ h => h) hm h

set_option hygiene false in
local macro "ce_abi" pat:term "," spec:ident "," stk:tactic "," pf:term : tactic =>
  `(tactic| (cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ $pat => ⟨_, hs, {}, by dsimp [$spec:ident]; $stk, $pf⟩))

set_option hygiene false in
local macro "ce_sret" pat:term "," spec:ident "," stk:tactic "," pf:term : tactic =>
  `(tactic| (cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ $pat => ⟨_, hs, {}, by dsimp [$spec:ident]; $stk, $pf⟩))

set_option hygiene false in
local macro "ce_atom" pat:term "," spec:ident "," stk:tactic "," pf:term : tactic =>
  `(tactic| (cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ $pat => ⟨_, hs, {}, by dsimp [$spec:ident]; $stk, $pf⟩))

set_option hygiene false in
local macro "ce_single" pf:term : tactic =>
  `(tactic| ce_sret ⟨tl, sp, sr, enc, enc', ch, pa, sa, hrel, hwf, hnc, hs⟩, sendChunkSingleSpec, (exact hs_nc),
      ($pf tl sp sr enc enc' ch pa sa hrel hwf hnc))

set_option hygiene false in
local macro "ce_drop" pf:term : tactic =>
  `(tactic| ce_atom ⟨ptr, v, pa, sa, hs⟩, dropGlueFixedSpec, omega,
      ($pf m ptr v pa sa m.freeStackNeed hpl hctx hdealloc))

set_option hygiene false in
local macro "ce_enc" pf:term : tactic =>
  `(tactic| ce_atom ⟨sp, dq, v, hs⟩, prostEncodedLenSpec, omega, ($pf))

theorem cliSpqrSendCalleesFor_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (callocStack hookStack calleeStack : Nat) (abortPre : SepProp) (useMlKem : Bool)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hml : useMlKem = true → allowMlKem)
    (hs_dec : B.decodeStateStack ≤ calleeStack) (hs_fpb : B.statesFromPbStack ≤ calleeStack)
    (hs_nc : 64 + B.nextChunkStack ≤ calleeStack)
    (hs_ku : keysUnsampledArmStack m B ≤ calleeStack)
    (hs_hr : headerReceivedArmStack m B callocStack ≤ calleeStack)
    (hs_ch : sendChainCalleeStack m B ≤ calleeStack)
    (hs_mal : m.mallocStackNeed ≤ calleeStack) (hs_176 : 176 ≤ calleeStack) :
    VDec.Lift.CalleeAbiEnv onExit spqrSendCoinsAtom pl ctx calleeStack
      cliSpqrSendMachCFG.symSigs (cliSpqrSendCalleesFor pl m F K B abortPre callocStack useMlKem)
      cliSpqrSendMachCFG.sretSyms := by
  have hdealloc : DeallocOk pl ctx m m.freeStackNeed := deallocOk_of_runtime m deps.runtime hrt_ctx hm_ctx
  unfold keysUnsampledArmStack at hs_ku; simp only [Nat.max_le] at hs_ku
  rcases hs_ku with ⟨_, hs_mfs, _, hs_mh, hs_re, hs_eb, hs_nc0, hs_free⟩
  unfold headerReceivedArmStack at hs_hr; simp only [Nat.max_le] at hs_hr
  rcases hs_hr with ⟨_, hs_cal, hs_me1, _, hs_hkdf, hs_au, _, _, _⟩
  have hs_cal' : Nat.max 48 callocStack ≤ calleeStack := Nat.max_le.mpr hs_cal
  unfold sendChainCalleeStack at hs_ch; simp only [Nat.max_le] at hs_ch
  rcases hs_ch with ⟨hs_cfp, hs_cip, hs_cvn, hs_cae, hs_csk, hs_ms, hs_sip⟩
  have hrv : 96 + ratchetRawVecSubStackNeed m ≤ calleeStack := by
    unfold ratchetRawVecSubStackNeed; simp only [Nat.max_eq_max] at hs_re ⊢; omega
  have hcoins_ctx : ctx ⊢ CoinsCodeCtx pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hnoVen : ∀ (sym : AtomSep.ObjLink.TargetRef) (r : AtomSep.ObjLink.RelocSite),
      r ∈ spqrSendCoinsAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
      pl.veneerAt spqrSendCoinsAtom.id r.offset = none :=
    fun _ r _ _ _ => hpl.no_veneers spqrSendCoinsAtom.id r.offset
  have hpd_ok := fun mp dq (pb : ProtoPolynomialDecoder) => by
    have hok := enc_len_proto_poly_decoder_ok (onExit := onExit) m.Block mp dq pb hctx
    have hlen : PolynomialDecoder.encodedLen (protoPolyDecoderToPb pb) =
        SpqrSendEncodedLenBridge.protoPolyDecoderEncodedLen pb := by rw [polyDecoder_encodedLen_eq]; rfl
    rwa [← hlen] at hok
  have hpe_ok := fun mp dq (pb : ProtoPolynomialEncoder) => by
    have hok := enc_len_proto_poly_encoder_ok (onExit := onExit) m.Block mp dq pb hctx
    have hlen : PolynomialEncoder.encodedLen (protoPolyEncoderToPb pb) =
        SpqrSendEncodedLenBridge.protoPolyEncoderEncodedLen pb := by rw [polyEncoder_encodedLen_eq]; rfl
    rwa [← hlen] at hok
  refine calleeAbiEnv_ofList fun idx _ h => ?_
  match idx with
  | 0 => ce_abi ⟨pa, sa, hs⟩, rdlAllocSpec, (exact hs_mal), deps.runtime.rust_alloc_ok m pa sa hrt_ctx hm_ctx
  | 1 => ce_abi ⟨ptr, req, pa, sa, hs⟩, freeBlockNoRefundSpec, omega, dealloc_no_refund_ok m ptr req pa sa m.freeStackNeed hdealloc
  | 2 => ce_abi ⟨pa, sa, hs⟩, rdlAllocZeroedSpec, (exact hs_cal'),
      deps.runtime.rust_alloc_zeroed_ok m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa callocStack hrt_ctx (pdeps.calloc_ok pa sa)
  | 3 => ce_abi hs, rustNoAllocShimSpec, omega, deps.runtime.rust_no_alloc_shim_ok hrt_ctx
  | 4 => ce_sret ⟨vh, sr, dq, bs, pa, sa, hlen, htight, hs⟩, spqrDecodeStateSpec, (exact hs_dec),
      deps.decode_state_ok vh sr dq bs pa sa hlen htight
  | 5 => ce_sret ⟨vp, sr, dq, vn, pa, sa, hs⟩, chainFromVnCallSpec, (exact hs_cvn), deps.chain_from_vn_ok vp sr dq vn pa sa
  | 6 => ce_sret ⟨pp, sr, pb, pa, sa, hst, hs⟩, statesFromPbSpec, (exact hs_fpb), deps.states_from_pb_ok pp sr pb pa sa hst
  | 7 => ce_sret ⟨sp, sr, st, pa, sa, hbok, hs⟩, statesIntoPbSpec, (exact hs_sip), deps.states_into_pb_ok sp sr st pa sa hbok
  | 8 => ce_abi ⟨hu, hs⟩, mlkemPk1Spec, omega, pdeps.arms_extra.mlkem_pk1_ok (hml hu)
  | 9 => ce_abi ⟨hu, hs⟩, mlkemPk2Spec, omega, pdeps.arms_extra.mlkem_pk2_ok (hml hu)
  | 10 => ce_sret ⟨hu, sp, sr, dq, seed, hs⟩, mlkemFromSeedCallSpec, (exact hs_mfs), deps.mlkem_from_seed_ok (hml hu) sp sr dq seed
  | 11 => ce_sret ⟨uc, sp, sr, enc, enc', dec, ch, pa, sa, hrel, hwf, hnc, hs⟩, sendChunkBraidTag64Spec, (exact hs_nc),
      pdeps.arms_extra.ct1_sampled_send_ct1_chunk_tag64_ok uc sp sr enc enc' dec ch pa sa hrel hwf hnc
  | 12 => ce_sret ⟨uc, sp, sr, enc, enc', dec, ch, pa, sa, hrel, hwf, hnc, hs⟩, sendChunkBraidSpec, (exact hs_nc),
      deps.header_sent_send_ek_chunk_ok uc sp sr enc enc' dec ch pa sa hrel hwf hnc
  | 13 => ce_abi ⟨sp, kp, dq, auth, ep, k, pa, sa, hr, hk, hs⟩, authUpdateCallSpec, (exact hs_au),
      deps.auth_update_ok sp kp dq auth ep k pa sa hr hk
  | 14 => ce_sret ⟨sp, hp, sr, dqs, dqh, auth, ep, hdr, mac, pa, sa, hlen, hs⟩, authMacHdrCallSpec, (exact hs_mh),
      deps.auth_mac_hdr_ok sp hp sr dqs dqh auth ep hdr mac pa sa hlen
  | 15 => ce_single deps.ek_recv_ct1_sampled_send_ct1_chunk_ok
  | 16 => ce_single deps.ct1_recv_send_ek_chunk_ok
  | 17 => ce_sret ⟨mp, sr, dq, msg, i, pa, sa, hs⟩, messageSerializeCallSpec, (exact hs_ms), deps.message_serialize_ok mp sr dq msg i pa sa
  | 18 => ce_single deps.ct2_sampled_send_ct2_chunk_ok
  | 19 => ce_sret ⟨pp, sr, pb, pa, sa, hs⟩, chainFromPbSpec, (exact hs_cfp), deps.chain_from_pb_ok pp sr pb pa sa
  | 20 => ce_sret ⟨sp, sr, ch, pa, sa, hs⟩, chainIntoPbSpec, (exact hs_cip), deps.chain_into_pb_ok sp sr ch pa sa
  | 21 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨sp, sr, ch, ch', ep, res, pa, sa, hs⟩ | ⟨sp, sr, ch, ep, pa, sa, hs⟩
      · exact ⟨_, hs, {}, by dsimp [chainSendKeyCallSpec]; exact hs_csk, deps.chain_send_key_ok sp sr ch ch' ep res pa sa⟩
      · exact ⟨_, hs, {}, by dsimp [chainSendKeyPanicSpec]; exact hs_csk, pdeps.chain_send_key_panic sp sr ch ep pa sa⟩
  | 22 => ce_abi ⟨sp, ep, ch, ch', es, pa, sa, hs⟩, chainAddEpochCallSpec, (exact hs_cae), deps.chain_add_epoch_ok sp ep ch ch' es pa sa
  | 23 => ce_single pdeps.arms_extra.keys_sampled_send_hdr_chunk_68_ok
  | 24 => ce_sret ⟨sp, ip, infp, sr, dqs, dqi, dqinf, salt, ikm, info, len, pa, sa, hlen, hs⟩, hkdfToVecCallSpec, (exact hs_hkdf),
      deps.hkdf_to_vec_ok sp ip infp sr dqs dqi dqinf salt ikm info len pa sa hlen
  | 25 => ce_sret ⟨hu, hp, rp, esp, ssp, sr, dqh, dqr, hdr, rand, hs⟩, mlkemEncaps1CallSpec, (exact hs_me1),
      deps.mlkem_encaps1_ok (hml hu) hp rp esp ssp sr dqh dqr hdr rand
  | 26 => cases h; exact calleeEntryOk_data
  | 27 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨ep, cp, enc, enc', ch, pa, sa, hwf, hnc, hs⟩ | ⟨ep, cp, enc, enc', ch, pa, sa, hwf, hnc, hs⟩
      · exact ⟨_, hs, {}, by dsimp [polyEncoderNextChunkPtrSpec]; exact hs_nc0, deps.poly_next_chunk_ok ep cp enc enc' ch pa sa hwf hnc⟩
      · exact ⟨_, hs, {}, by dsimp [polyEncoderNextChunkTag64PtrSpec]; exact hs_nc0, pdeps.arms_extra.poly_next_chunk_tag64_ok ep cp enc enc' ch pa sa hwf hnc⟩
  | 28 =>
    cases h; exact calleeEntryOk_abi_sret rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨sr, mp, dq, msg, res, pa, sa, hs⟩ | ⟨sr, mp, dq, msg, res, pa, sa, hs⟩
      · exact ⟨_, hs, {}, by dsimp [polyEncoderEncodeBytesCallSpec]; exact hs_eb, deps.poly_encode_bytes_ok sr mp dq msg res pa sa⟩
      · exact ⟨_, hs, {}, by dsimp [polyEncoderEncodeBytesTag64CallSpec]; exact hs_eb, pdeps.arms_extra.poly_encode_bytes_tag64_ok sr mp dq msg res pa sa⟩
  | 29 => ce_abi ⟨dq, bs, hs⟩, memcpyUninitSpec, omega,
      AbiCallOk.mono_ctx (Entails.trans hcoins_ctx (by unfold CoinsCodeCtx; sep_cancel)) (memcpy_uninit_sym_ok dq bs hpl.sym_memcpy)
  | 30 =>
    cases h; exact calleeEntryOk_abi rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨dq, dst, np, len, tape, hs⟩ | ⟨dq, dst, np, old, tape, hs⟩
      · exact ⟨_, hs, {}, by dsimp [coinsFillUninitSpec]; omega, coins_fill_uninit_sym_ok dq dst np len tape hpl.coins hcoins_ctx⟩
      · exact ⟨_, hs, {}, by dsimp [coinsFillSpec]; omega, coins_fill_sym_ok dq dst np old tape hpl.coins hcoins_ctx⟩
  | 31 => ce_drop drop_opt_pb_poly_encoder_fixed_ok
  | 32 => ce_drop drop_opt_pb_ct1_sent_fixed_ok
  | 33 => ce_drop drop_pb_chain_fixed_ok
  | 34 => ce_drop drop_states_fixed_ok
  | 35 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨bp, es, pa, sa, hs⟩ | ⟨bp, pa, sa, hs⟩
      · exact ⟨_, hs, {}, by dsimp [dropSliceChainEpochFixedSpec]; omega, drop_slice_chain_epoch_fixed_ok m bp es pa sa m.freeStackNeed hpl hctx hdealloc⟩
      · exact ⟨_, hs, {}, by dsimp [dropSliceChainEpochEmptySpec]; omega, drop_slice_chain_epoch_empty_ok m bp pa sa m.freeStackNeed hpl hctx hdealloc⟩
  | 36 => ce_atom ⟨val, vp, bp, cap, bs, hs⟩, prostEncodeVarintCapSpec, omega, ratchet_encode_varint_cap_atom_ok val vp bp cap bs hctx
  | 37 => ce_atom ⟨tag, p, vp, bp, cap, bs, hs⟩, prostMsgEncodeChainParamsCapSpec, omega, msg_enc_chain_params_cap_atom_ok tag p vp bp cap bs hpl hctx
  | 38 => ce_atom ⟨mp, vp, bp, dq, a, cap, bs, hs⟩, prostMsgEncodeFixedTagCapSpec, omega, msg_enc_authenticator_cap_atom_ok m.Block mp vp bp dq a cap bs hpl hctx
  | 39 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨tag, mp, vp, bp, dq, pb, cap, bs, hs⟩ | ⟨tag, mp, vp, bp, dq, pb, cap, bs, hs⟩
      · exact ⟨_, hs, {}, by dsimp [prostMsgEncodeDynTagCapSpec]; omega,
          msg_enc_poly_decoder_cap_atom_ok m.Block tag mp vp bp dq pb cap bs hpl hctx (enc_len_poly_decoder_ok m.Block mp dq pb hctx)⟩
      · exact ⟨_, hs, {}, by dsimp [prostMsgEncodeDynTagCapSpec]; omega,
          msg_enc_proto_poly_decoder_cap_atom_ok m.Block tag mp vp bp dq pb cap bs hpl hctx (hpd_ok mp dq pb)⟩
  | 40 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨mp, vp, bp, dq, pb, cap, bs, hs⟩ | ⟨mp, vp, bp, dq, pb, cap, bs, hs⟩
      · exact ⟨_, hs, {}, by dsimp [prostMsgEncodeFixedTagCapSpec]; omega,
          msg_enc_poly_encoder_cap_atom_ok m.Block mp vp bp dq pb cap bs hpl hctx (enc_len_poly_encoder_ok m.Block mp dq pb hctx)⟩
      · exact ⟨_, hs, {}, by dsimp [prostMsgEncodeFixedTagCapSpec]; omega,
          msg_enc_proto_poly_encoder_cap_atom_ok m.Block mp vp bp dq pb cap bs hpl hctx (hpe_ok mp dq pb)⟩
  | 41 => ce_atom ⟨tag, mp, vp, bp, dq, ed, cap, bs, hs⟩, prostMsgEncodeDynTagCapSpec, omega, msg_enc_epoch_direction_cap_atom_ok m.Block tag mp vp bp dq ed cap bs hpl hctx
  | 42 => ce_atom ⟨mp, vp, bp, dq, u, cap, bs, hs⟩, prostMsgEncodeFixedTagCapSpec, omega,
      msg_enc_ek_sent_ct1_received_cap_atom_ok m.Block mp vp bp dq u cap bs hpl hctx (enc_len_uc_ek_sent_ct1_recv_ok m.Block mp dq u hctx)
  | 43 => ce_atom ⟨mp, vp, bp, dq, u, cap, bs, hs⟩, prostMsgEncodeFixedTagCapSpec, omega,
      msg_enc_ct1_sent_cap_atom_ok m.Block mp vp bp dq u cap bs hpl hctx (enc_len_uc_ct1_sent_ok m.Block mp dq u hctx)
  | 44 => ce_atom ⟨sp, oc, bs, pa, sa, hs⟩, ratchetDoReserveSpec, (exact hrv),
      ratchet_do_reserve_ok m sp oc bs pa sa hpl hctx hrt_ctx hm_ctx deps.runtime
  | 45 => ce_enc (enc_len_uc_ct1_sent_ek_recv_ok m.Block sp dq v hctx)
  | 46 => ce_enc (enc_len_uc_ct2_sent_ok m.Block sp dq v hctx)
  | 47 => ce_enc (enc_len_epoch_ok m.Block sp dq v hctx)
  | 48 => ce_enc (enc_len_uc_keys_unsampled_ok m.Block sp dq v hctx)
  | 49 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨sp, dq, v, hs⟩ | ⟨sp, dq, v, hs⟩
      · exact ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_poly_encoder_ok m.Block sp dq v hctx⟩
      · exact ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, hpe_ok sp dq v⟩
  | 50 => ce_enc (enc_len_uc_header_recv_ok m.Block sp dq v hctx)
  | 51 => ce_enc (enc_len_v1_state_ok m.Block sp dq v hpl hctx)
  | 52 => ce_enc (enc_len_chain_ok m.Block sp dq v hpl hctx)
  | 53 => ce_enc (enc_len_ch_ct1_sampled_ok m.Block sp dq v hpl hctx)
  | 54 => ce_enc (enc_len_uc_ct1_sent_ok m.Block sp dq v hctx)
  | 55 => ce_enc (enc_len_uc_header_sent_ok m.Block sp dq v hctx)
  | 56 =>
    cases h; exact calleeEntryOk_abi_atom rfl (hnoVen _) fun _ hdisj => by
      rcases hdisj with ⟨sp, dq, v, hs⟩ | ⟨sp, dq, v, hs⟩
      · exact ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, enc_len_poly_decoder_ok m.Block sp dq v hctx⟩
      · exact ⟨_, hs, {}, by dsimp [prostEncodedLenSpec]; omega, hpd_ok sp dq v⟩
  | 57 => ce_enc (enc_len_ch_header_sent_ok m.Block sp dq v hpl hctx)
  | 58 => ce_enc (enc_len_uc_ek_sent_ok m.Block sp dq v hctx)
  | 59 => ce_enc (enc_len_uc_ek_sent_ct1_recv_ok m.Block sp dq v hctx)
  | 60 => ce_enc (enc_len_uc_no_header_recv_ok m.Block sp dq v hctx)
  | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 =>
    cases h; exact calleeEntryOk_data
  | _ + 76 => cases h

/-! ## 2. Shared Epilogue & Exit Block Lemmas (`B99..B102`, `B14`) -/

theorem b102_ret_ok (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (retQ : List Val → SepProp) (P : SepProp) (hP : P ⊢ |==> retQ []) :
    IRReaches cliSpqrSendIR callees ab retQ 102 [] P := by
  ir_sep_apply hP; ir_enter; exact Entails.of_eq (sepConj_emp _)

theorem b100_drop_chain_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optCh : Option ChainPB) (pa sa : Nat) (R : SepProp)
    (hret : (ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ []) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 100 []
      (OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗ m.Heap pa sa ∗ R) := by
  cases optCh with
  | none =>
    ir_enter; dsimp only [OptChainPBOwn]
    ir_exists tail; ir_pure_left ⟨_, htail_len⟩; ir_steps; ir_branch_bv hbr
    · ir_sep_rw [show (ptsToU64 (ab 0 + 0x60#64) .full Protocol.DefsLayout.vecNoneNicheWord ∗
          ptsTo (ab 0 + 0x60#64 + 8#64) .full tail) ⊢ |==> ptsToUninit (ab 0 + 0x60#64) 0x50 from by
          iStart as [h0 h1]; iReclaimMerge [h0 h1] as hu; iModIntro; iExact hu]
      exact b102_ret_ok _ _ _ _ (Entails.trans (by sep_perm) hret)
    · exfalso; simp [Protocol.DefsLayout.vecNoneNicheWord] at hbr
  | some ch =>
    ir_enter; dsimp only [OptChainPBOwn, ChainPBOwn]
    ir_exists cap; ir_exists bufPtr; ir_pure_left hch; ir_steps; ir_branch_bv hbr
    · exfalso; exact (by have := hch.2.2.1; bv_omega : BitVec.ofNat 64 cap + 1#64 ≠ 0#64) (by simpa using hbr)
    · ir_enter
      have hpack :
          (ptsToU64 (ab 0 + 0x60#64) .full (BitVec.ofNat 64 cap) ∗
           ptsToU64 (ab 0 + 0x60#64 + 8#64) .full bufPtr ∗
           ptsToU64 (ab 0 + 0x60#64 + 0x10#64) .full (BitVec.ofNat 64 ch.links.length) ∗
           (if cap = 0 then emp else
             SpqrSendDefs.ChainEpochPBSliceOwn m.Block bufPtr .full ch.links ∗
             (if Dfrac.full = .full then
                ptsToUninit (bufPtr + BitVec.ofNat 64 (ch.links.length * 112)) ((cap - ch.links.length) * 112) ∗
                m.Block bufPtr (cap * 112)
              else emp)) ∗
           SpqrByteVecOwn m.Block (ab 0 + 0x60#64 + 0x18#64) .full ch.nextRoot ∗
           ptsToU64 (ab 0 + 0x60#64 + 0x30#64) .full ch.currentEpoch ∗
           ptsToU64 (ab 0 + 0x60#64 + 0x38#64) .full ch.sendEpoch ∗
           SpqrSendDefs.OptChainParamsPBOwn (ab 0 + 0x60#64 + 0x40#64) .full ch.params ∗
           ptsToU32 (ab 0 + 0x60#64 + 0x4c#64) .full ch.direction) ⊢
          ChainPBOwn m.Block (ab 0 + 0x60#64) .full ch := by
        unfold ChainPBOwn
        iStart as h; iExists cap, bufPtr; iSplit; · exact hch
        iExact h
      ir_sep_rw [hpack]
      ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x60#64) 0x50 (ChainPBOwn m.Block (ab 0 + 0x60#64) .full ch) pa sa (48 + m.freeStackNeed))
      · ir_steps; exact b102_ret_ok _ _ _ _ (Entails.trans (by sep_perm) hret)
      · exact ⟨ab 0 + 0x60#64, ch, pa, sa, rfl⟩

theorem b99_check_chain_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (x23 : BitVec 64) (optCh : Option ChainPB) (pa sa : Nat) (R : SepProp)
    (hret_skip : x23 + 1#64 ≠ 0#64 → (OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ [])
    (hret_drop : x23 + 1#64 = 0#64 → (ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ []) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  ir_branch_bv hbr
  · exact b102_ret_ok _ _ _ _ (hret_skip (by simpa using hbr))
  · exact b100_drop_chain_ok pl m F K B abortPre callocStack ab retQ optCh pa sa R (hret_drop (by simpa using hbr))

/-! ## 3. Shared VDec-V1 Memory, Packing, Reclamation, & Arithmetic Helpers -/

theorem ptsToUninit_split_at (p q : BitVec 64) (m n : Nat)
    (hq : p + BitVec.ofNat 64 m = q) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit q n) := by
  subst hq; exact ptsToUninit_add h

theorem ptsToUninit_split2 (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
  ptsToUninit_add h

theorem ptsToUninit_join2 (p q : BitVec 64) (m n : Nat)
    (hq : p + BitVec.ofNat 64 m = q) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit q n) = ptsToUninit p (m + n) := by
  subst hq; exact (ptsToUninit_add h).symm

theorem ptsTo_split2_dq (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n0 n1 : Nat)
    (hlen : bs.length = n0 + n1) (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take n0) ∗ ptsTo (p + BitVec.ofNat 64 n0) dq (bs.drop n0)) := by
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take n0) (bs2 := bs.drop n0)
    (by simp [hlen]; omega)
  rw [List.take_append_drop] at h
  rwa [show (bs.take n0).length = n0 by simp [hlen]] at h

theorem ptsTo_split2 (p : BitVec 64) (bs : List (BitVec 8)) (n0 n1 : Nat)
    (hlen : bs.length = n0 + n1) (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n0) ∗ ptsTo (p + BitVec.ofNat 64 n0) .full (bs.drop n0)) :=
  ptsTo_split2_dq p .full bs n0 n1 hlen hbnd

theorem ptsTo_join2_dq (p q : BitVec 64) (dq : Dfrac) (b0 b1 : List (BitVec 8)) (n0 n1 : Nat)
    (hq : p + BitVec.ofNat 64 n0 = q) (h0 : b0.length = n0) (h1 : b1.length = n1)
    (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    (ptsTo p dq b0 ∗ ptsTo q dq b1) = ptsTo p dq (b0 ++ b1) := by
  subst hq
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := b0) (bs2 := b1) (by rw [h0, h1]; omega)
  rw [h0] at h; exact h.symm

theorem ptsTo_join2 (p q : BitVec 64) (b0 b1 : List (BitVec 8)) (n0 n1 : Nat)
    (hq : p + BitVec.ofNat 64 n0 = q) (h0 : b0.length = n0) (h1 : b1.length = n1)
    (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    (ptsTo p .full b0 ∗ ptsTo q .full b1) = ptsTo p .full (b0 ++ b1) :=
  ptsTo_join2_dq p q .full b0 b1 n0 n1 hq h0 h1 hbnd

theorem q16_roundtrip {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [h]

theorem w64_roundtrip {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [h]

theorem ptsToU64_pair_eq_ptsTo16 (p q : BitVec 64) (v0 v1 : BitVec 64)
    (hq : p + 8#64 = q) (hbnd : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 p .full v0 ∗ ptsToU64 q .full v1) =
      ptsTo p .full (leBytes64 v0 ++ leBytes64 v1) := by
  unfold ptsToU64
  exact ptsTo_join2 p q (leBytes64 v0) (leBytes64 v1) 8 8 hq (by simp [leBytes64])
    (by simp [leBytes64]) hbnd

theorem ptsTo16_eq_ptsToU64_pair (p q : BitVec 64) (v0 v1 : BitVec 64)
    (hq : p + 8#64 = q) (hbnd : p.toNat + 16 ≤ 2 ^ 64) :
    ptsTo p .full (leBytes64 v0 ++ leBytes64 v1) =
      (ptsToU64 p .full v0 ∗ ptsToU64 q .full v1) :=
  (ptsToU64_pair_eq_ptsTo16 p q v0 v1 hq hbnd).symm

theorem repack_3x16_q16 (p p1 p2 : BitVec 64) (bs : List (BitVec 8))
    (h1 : p + 16#64 = p1) (h2 : p + 32#64 = p2) (hlen : bs.length = 48)
    (hbd : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
     ptsTo p1 .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
     ptsTo p2 .full (leBytes128 (word128OfBytesLE ((bs.drop 16).drop 16) 0))) =
    ptsTo p .full bs := by
  rw [q16_roundtrip (by simp [hlen]), q16_roundtrip (by simp [hlen]), q16_roundtrip (by simp [hlen])]
  have j1 := ptsTo_join2 p1 p2 ((bs.drop 16).take 16) ((bs.drop 16).drop 16) 16 16
    (by rw [← h1, ← h2, BitVec.add_assoc]; rfl) (by simp [hlen]) (by simp [hlen])
    (by rw [← h1]; bv_omega)
  rw [List.take_append_drop] at j1
  have j2 := ptsTo_join2 p p1 (bs.take 16) (bs.drop 16) 16 32 h1 (by simp [hlen])
    (by simp [hlen]) hbd
  rw [List.take_append_drop] at j2; rw [j1, j2]

theorem ptsTo_join_5x16 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 80) (hbd : p.toNat + 80 ≤ 2 ^ 64) :
    (ptsTo p .full ((((bs.take 64).take 48).take 32).take 16) ∗
     ptsTo (p + 16#64) .full ((((bs.take 64).take 48).take 32).drop 16) ∗
     ptsTo (p + 32#64) .full (((bs.take 64).take 48).drop 32) ∗
     ptsTo (p + 48#64) .full ((bs.take 64).drop 48) ∗
     ptsTo (p + 64#64) .full (bs.drop 64)) = ptsTo p .full bs := by
  have j1 := ptsTo_join2 p (p + 16#64) ((((bs.take 64).take 48).take 32).take 16)
    ((((bs.take 64).take 48).take 32).drop 16) 16 16 rfl (by simp [hlen]) (by simp [hlen]) (by omega)
  rw [List.take_append_drop] at j1
  have j2 := ptsTo_join2 p (p + 32#64) (((bs.take 64).take 48).take 32)
    (((bs.take 64).take 48).drop 32) 32 16 rfl (by simp [hlen]) (by simp [hlen]) (by omega)
  rw [List.take_append_drop] at j2
  have j3 := ptsTo_join2 p (p + 48#64) ((bs.take 64).take 48) ((bs.take 64).drop 48)
    48 16 rfl (by simp [hlen]) (by simp [hlen]) (by omega)
  rw [List.take_append_drop] at j3
  have j4 := ptsTo_join2 p (p + 64#64) (bs.take 64) (bs.drop 64)
    64 16 rfl (by simp [hlen]) (by simp [hlen]) hbd
  rw [List.take_append_drop] at j4
  rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, j4]

theorem chunk_idx_ext (idx : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 idx) = idx := by bv_omega

theorem ncExtraPre_intro (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (B : CliSpqrSendBudgets) {pa sa : Nat}
    (hp : B.nextChunkPhys ≤ pa) (hs : B.nextChunkSlots ≤ sa) :
    (SpqrOnceStorageInv pl ∗ heap pa sa) ⊢ NextChunkExtraPre pl heap B pa sa :=
  pure_sepConj_intro_left ⟨hp, hs⟩ Entails.rfl

theorem optEs_none_intro (block : BitVec 64 → Nat → SepProp) (sp x27 : BitVec 64) :
    ptsToUninit (sp + 0x580#64) 16 ⊢
      SpqrSendCutPoints.OptEsSlotAt0c00 block sp Protocol.DefsLayout.vecNoneNicheWord x27 none :=
  pure_sepConj_intro_left rfl Entails.rfl

theorem spqrByteVecOwn_unfold (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs =
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full bs ∗
           (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
             block bufPtr cap))) := by
  unfold SpqrByteVecOwn Protocol.DefsLayout.RustVecU8Own; simp only [ite_true]

theorem pack_spqrByteVecOwn (block : BitVec 64 → Nat → SepProp) (slot bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hc : slot.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (slot + 8#64) .full bufPtr ∗
     ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     (if cap = 0 then emp
      else ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block bufPtr cap)) ⊢ SpqrByteVecOwn block slot .full bs := by
  rw [spqrByteVecOwn_unfold]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left hc Entails.rfl

theorem pack_spqrByteVecOwn_exact (block : BitVec 64 → Nat → SepProp) (slot bufPtr : BitVec 64)
    (n : Nat) (bs : List (BitVec 8)) (hlen : bs.length = n) (hnz : n ≠ 0) (h63 : n < 2 ^ 63)
    (hsb : slot.toNat + 24 ≤ 2 ^ 64) (hbnz : bufPtr ≠ 0#64) (hbb : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsToU64 slot .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (slot + 8#64) .full bufPtr ∗
     ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 n) ∗
     ptsTo bufPtr .full bs ∗ block bufPtr n) ⊢ SpqrByteVecOwn block slot .full bs := by
  iStart as [h0 [h1 [h2 [h3 h4]]]]
  iApply (pack_spqrByteVecOwn block slot bufPtr n bs ⟨hsb, by omega, h63, hbnz, hbb⟩)
  simp only [hnz, ite_false, hlen, Nat.sub_self, AtomSep.ptsToUninit_zero]; iFrame

theorem ptsTo_full_to_uninit_len (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (h : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  rw [← h]; exact ptsTo_uninit_of_full p bs

theorem ptsToU64_to_uninit (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64; simpa [leBytes64] using ptsTo_uninit_of_full p (leBytes64 v)

theorem ptsToU32_to_uninit (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  unfold ptsToU32; simpa [leBytes32] using ptsTo_uninit_of_full p (leBytes32 v)

theorem ptsToU8_to_uninit (p : BitVec 64) (v : BitVec 8) :
    ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 := by
  unfold ptsToU8; simpa using ptsTo_uninit_of_full p [v]

theorem byteVec_buf_to_uninit (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr cap := by
  iStart as [h0 h1]; iMod (ptsTo_uninit_of_full ptr bs) with [h0] as hu0
  rw [show cap = bs.length + (cap - bs.length) by omega, ptsToUninit_add (by omega)]
  iModIntro; iFrame

theorem uninit_pair (p : BitVec 64) (n k : Nat) (h : n + k ≤ 2 ^ 64) :
    (ptsToUninit p n ∗ ptsToUninit (p + BitVec.ofNat 64 n) k) = ptsToUninit p (n + k) :=
  (@ptsToUninit_add p n k h).symm

theorem optNiche_to_uninit (p v : BitVec 64) (tail : List (BitVec 8)) (sz : Nat)
    (hlen : tail.length = sz) (h : 8 + sz ≤ 2 ^ 64) :
    (ptsToU64 p .full v ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p (8 + sz) := by
  subst hlen; iStart as [h0 h1]; iReclaimMerge [h0 h1] as hu; iModIntro; iExact hu

theorem vecHdr_to_uninit (p c ptr l : BitVec 64) :
    (ptsToU64 p .full c ∗ ptsToU64 (p + 8#64) .full ptr ∗ ptsToU64 (p + 16#64) .full l) ⊢
      |==> ptsToUninit p 24 := by
  iStart as [h0 [h1 h2]]; iReclaimMerge [h0 h1 h2] as hu; iModIntro; iExact hu

theorem polyDecFields_to_uninit (p : BitVec 64) (ptsN polys : BitVec 32) (ic : BitVec 8)
    (pad : List (BitVec 8)) (hpad : pad.length = 7) :
    (ptsToUninit p 24 ∗ ptsToU32 (p + 0x18#64) .full ptsN ∗ ptsToU32 (p + 0x1c#64) .full polys ∗
      ptsToU8 (p + 0x20#64) .full ic ∗ ptsTo (p + 0x21#64) .full pad) ⊢
      |==> ptsToUninit p 0x28 := by
  iStart as [h0 [h1 [h2 [h3 h4]]]]; iReclaimMerge [h0 h1 h2 h3 h4] as hu; iModIntro; iExact hu

theorem optChainParams_to_uninit (p : BitVec 64)
    (opt : Option CryptoVerification.LibsignalSpqrV1.ChainParamsPB) :
    SpqrSendDefs.OptChainParamsPBOwn p .full opt ⊢ |==> ptsToUninit p 12 := by
  cases opt with
  | none =>
    iStart as h; dsimp only [SpqrSendDefs.OptChainParamsPBOwn]
    iDestruct h as ⟨%t, [%hp [h0 h1]]⟩; rcases hp with ⟨_, ht⟩
    iReclaimMerge [h0 h1] as hu; iModIntro; iExact hu
  | some cp =>
    iStart as h; dsimp only [SpqrSendDefs.OptChainParamsPBOwn]
    iDestruct h as [%_h [h0 [h1 h2]]]; iReclaimMerge [h0 h1 h2] as hu; iModIntro; iExact hu

theorem cap_mul24_bv (cap : Nat) (hcap : cap * 24 < 2 ^ 63) :
    (BitVec.ofNat 64 cap + BitVec.ofNat 64 cap <<< 1) <<< 3 = BitVec.ofNat 64 (cap * 24) :=
  SpqrSendDropBase.bv_cap_mul24 hcap

theorem xor_msb_ge_of_lt (n : Nat) (hn : n < 2 ^ 63) :
    ¬ (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64 < 0xb#64) := by
  intro hlt
  have h1 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
    have hbit : n.testBit 63 = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn]; rfl
    simp [hbit]
  have h2 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).toNat < 11 := by
    simpa [BitVec.lt_def] using hlt
  have h3 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).getLsbD 63 = false := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (by omega : _ < 2 ^ 63)]; rfl
  rw [h3] at h1; cases h1

theorem cc_xor_msb_false (n : Nat) (hn : n < 2 ^ 63) :
    ConditionHolds .CC
      (AtomSep.subPState (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64) 0xb#64) = false := by
  rw [AtomSep.conditionHolds_CC_subPState]
  have hnot := xor_msb_ge_of_lt n hn
  exact decide_eq_false (fun h => hnot (BitVec.lt_def.mpr h))

theorem cliSpqrSendCallees_symAddr_62 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCallees pl m F K B abortPre callocStack).symAddr 62 =
      pl.atomAddr SpqrSendPlacement.spqrSendCoinsJtAtom.id := by
  simp [cliSpqrSendCallees, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    cliSpqrSendMachCFG, SpqrSendPlacement.spqrSendCoinsJtAtom]; rfl

theorem cliSpqrSendCallees_symAddr_66 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack).symAddr 66 =
      pl.symAddr Protocol.Placement.maxLogLevelFilterSym := by
  simp [cliSpqrSendCalleesWithMlKem, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    cliSpqrSendMachCFG, Protocol.Placement.maxLogLevelFilterSym]

end LibsignalBinary.Proofs.Cli.SpqrSendVDecBase

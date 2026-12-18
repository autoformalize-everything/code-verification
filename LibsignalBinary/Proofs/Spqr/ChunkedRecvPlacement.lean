/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Kdf
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolySortedSet -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Chunked Receive & `States::recv` Shared Contracts (`ChunkedRecvPlacement`)

Shared atom abbreviations, `SpqrRecvPlacement`, `SpqrRecvCodeCtx`, `StatesWf` invariants,
relocatability & niche-tag lemmas, parameterized external dependency bundle `SpqrRecvDeps`,
result envelopes, and canonical `AbiSpec` contracts for all 11 internal `send_ct` / `send_ek`
receive transitions and `States::recv` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustAllocZeroedSym rustDeallocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec rdlReallocGrowSpec
)
open CryptoGames.HMAC (hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error Epoch EpochSecret Chunk Pt Point Poly SortedSetPt
  PolyEncoder PolyDecoder EncodingError Authenticator MlKem
  States StatesResult Message V1State
  isNonZero hkdfMaxOkmLen hkdfToSliceUnchecked sckaKeyInfoPrefix
  spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  NoHeaderReceived HeaderReceived Ct1Sent Ct1SentEkReceived Ct2Sent
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (
  KeysUnsampled EkSent EkSentCt1Received
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendCt (
  NoHeaderReceivedRecvChunk Ct1AcknowledgedRecvChunk
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (
  HeaderSentRecvChunk EkSentCt1ReceivedRecvChunk
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord extMemcpySym extMaxLogLevelFilterSym
  spqrAuthUpdateSym spqrPolyEncoderEncodeBytesSym
  spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym
  extLibcruxHmacSym extMlKemValidatePkSym extMlKemEncaps2Sym extMlKemDecapsSym
  SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn ChunkOwn
  PointSliceOwn PolySliceOwn PolyEncoderOwn SortedSetSliceOwn PolyDecoderOwn
  SpqrErrorOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_ptsTo relocatable_ptsToU8 relocatable_ptsToU32 relocatable_ptsToU64
  relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_pointSliceOwn relocatable_polySliceOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  PolyDecoderWf PolyEncoderEncodeResOwn
)
open LibsignalBinary.Proofs.Spqr.PolySortedSet (
  polyAddChunkVal polyAddChunkVal_wf
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (
  spqrDoReserveAtom spqrFinishGrowAtom
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  PolyEncoderTag64Own
  UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn
  UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn
  StatesOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom
)
open LibsignalBinary.Generated.Spqr (
  rNvMs3_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct2Sampled15recv_next_epochAtom
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_20EkReceivedCt1Sampled12recv_ct1_ackAtom
  rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ctNtB5_7Ct1Sent7recv_ekAtom
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ctNtB5_17Ct1SentEkReceived8send_ct2Atom
  rNvNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ct16send_ct2_encoderAtom
  rNvMs_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB4_16NoHeaderReceived14recv_hdr_chunkAtom
  rNvMs2_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_15Ct1Acknowledged13recv_ek_chunkAtom
  rNvMs_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB4_11KeysSampled14recv_ct1_chunkAtom
  rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_10HeaderSent14recv_ct1_chunkAtom
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_11Ct1Received14recv_ct2_chunkAtom
  rNvMs2_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_17EkSentCt1Received14recv_ct2_chunkAtom
  spqr_rNvMNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6statesNtB2_6States4recvAtom
  rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs9vWyNfiRYgx_4spqrAtom
  rNvNtCs9vWyNfiRYgx_4spqr4util11is_non_zeroAtom
  rNvNtCs9vWyNfiRYgx_4spqr3kdf13hkdf_to_sliceAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueAINtCs1dPkQXKE7Y9_10sorted_vec9SortedSetNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtEj10_EB1kAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ct10Ct2SampledEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ct20EkReceivedCt1SampledEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek10HeaderSentEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek11Ct1ReceivedEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek17EkSentCt1ReceivedEBIAtom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_137Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_140Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_144Atom
  cst32_off0Atom
)

/-! ## 1. Atom Abbreviations, `.rodata` Constants, Placement, & Persistent Context -/

abbrev ct2SampledRecvNextEpochAtom :=
  rNvMs3_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct2Sampled15recv_next_epochAtom
abbrev ekRecvCt1SampledRecvCt1AckAtom :=
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_20EkReceivedCt1Sampled12recv_ct1_ackAtom
abbrev ct1SentRecvEkAtom :=
  rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ctNtB5_7Ct1Sent7recv_ekAtom
abbrev ct1SentEkRecvSendCt2Atom :=
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ctNtB5_17Ct1SentEkReceived8send_ct2Atom
abbrev sendCt2EncoderAtom :=
  rNvNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ct16send_ct2_encoderAtom
abbrev noHdrRecvHdrChunkAtom :=
  rNvMs_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB4_16NoHeaderReceived14recv_hdr_chunkAtom
#derive_code_word_tree noHdrRecvHdrChunkAtom
abbrev ct1AckRecvEkChunkAtom :=
  rNvMs2_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_15Ct1Acknowledged13recv_ek_chunkAtom
abbrev keysSampledRecvCt1ChunkAtom :=
  rNvMs_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB4_11KeysSampled14recv_ct1_chunkAtom
abbrev headerSentRecvCt1ChunkAtom :=
  rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_10HeaderSent14recv_ct1_chunkAtom
abbrev ct1RecvRecvCt2ChunkAtom :=
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_11Ct1Received14recv_ct2_chunkAtom
abbrev ekSentCt1RecvRecvCt2ChunkAtom :=
  rNvMs2_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_17EkSentCt1Received14recv_ct2_chunkAtom
#derive_code_word_tree ekSentCt1RecvRecvCt2ChunkAtom

abbrev statesRecvJtAtom :=
  spqr_rNvMNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6statesNtB2_6States4recvAtom

abbrev sliceConcatAtom :=
  rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs9vWyNfiRYgx_4spqrAtom
abbrev isNonZeroAtom :=
  rNvNtCs9vWyNfiRYgx_4spqr4util11is_non_zeroAtom
abbrev hkdfToSliceAtom :=
  rNvNtCs9vWyNfiRYgx_4spqr3kdf13hkdf_to_sliceAtom

abbrev dropGluePoly16Atom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtom
abbrev dropGlueSortedSet16Atom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueAINtCs1dPkQXKE7Y9_10sorted_vec9SortedSetNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtEj10_EB1kAtom
abbrev dropGlueChunkedCt2SampledAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ct10Ct2SampledEBIAtom
abbrev dropGlueChunkedEkRecvCt1SampledAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ct20EkReceivedCt1SampledEBIAtom
abbrev dropGlueChunkedHeaderSentAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek10HeaderSentEBIAtom
abbrev dropGlueChunkedCt1RecvAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek11Ct1ReceivedEBIAtom
abbrev dropGlueChunkedEkSentCt1RecvAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek17EkSentCt1ReceivedEBIAtom

abbrev ctLabelAtom := lanon_ee2a7c9dd87421076c4efda6f1cccc03_137Atom
abbrev hdrLabelAtom := lanon_ee2a7c9dd87421076c4efda6f1cccc03_140Atom
abbrev sckaLabelAtom := lanon_ee2a7c9dd87421076c4efda6f1cccc03_144Atom
abbrev zeroSalt32Atom := cst32_off0Atom

theorem ctLabelAtom_bytes : ctLabelAtom.bytes = Authenticator.ctLabel := by decide
theorem hdrLabelAtom_bytes : hdrLabelAtom.bytes = Authenticator.hdrLabel := by decide
theorem sckaLabelAtom_bytes : sckaLabelAtom.bytes = sckaKeyInfoPrefix := by decide
theorem zeroSalt32Atom_bytes : zeroSalt32Atom.bytes = List.replicate 32 0#8 := by decide

/-- All `.call26` / `.jump26` offsets in `statesRecvAtom`. -/
@[expose] def statesRecvCallOffsets : List Nat :=
  [0xd0, 0x114, 0x1e4, 0x1f8, 0x248, 0x25c, 0x270, 0x284, 0x298, 0x2a4, 0x384, 0x474,
   0x494, 0x4b4, 0x4d4, 0x4f4, 0x504, 0x538, 0x5e8, 0x600, 0x64c, 0x660, 0x66c, 0x680,
   0x6bc, 0x6d0, 0x6e4, 0x6f0, 0x850, 0x938, 0xa1c, 0xafc, 0xb10, 0xcdc, 0xf80, 0xf98,
   0x10e8, 0x120c, 0x1318, 0x14c4, 0x15d4, 0x16c4, 0x1754, 0x1768, 0x1908, 0x1a24, 0x1b58,
   0x1c78, 0x1d24, 0x1d8c, 0x1e3c, 0x1e48, 0x1e54, 0x1e74, 0x1ee4, 0x1f20, 0x2004, 0x2018,
   0x2020, 0x2100, 0x2280, 0x2374, 0x250c, 0x2568, 0x2570, 0x266c, 0x268c, 0x2788, 0x279c,
   0x27ec, 0x2890, 0x2920, 0x29f4, 0x2ae4, 0x2bf0, 0x2d5c, 0x2ddc, 0x2de8]

/-- Veneer-absence invariants across all 11 `ChunkedRecv` functions, `do_reserve_and_handle`,
`finish_grow`, and `States::recv`. -/
structure SpqrRecvPlacement (pl : LinkPlacement) : Prop where
  ven_do_reserve : pl.veneerAt spqrDoReserveAtom.id 0x54 = none := by decide
  ven_fg_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none := by decide
  ven_fg_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none := by decide
  ven_fg_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none := by decide
  ven_ct2_next :
    ∀ off ∈ [0x50, 0x6c, 0x78],
      pl.veneerAt ct2SampledRecvNextEpochAtom.id off = none := by decide
  ven_ek_recv_ack :
    ∀ off ∈ [0x38, 0x70, 0x84, 0x98, 0xb4, 0xd0],
      pl.veneerAt ekRecvCt1SampledRecvCt1AckAtom.id off = none := by decide
  ven_ct1_recv_ek :
    ∀ off ∈ [0x48, 0x78, 0x8c, 0xa0, 0xb4, 0xc8, 0x154, 0x188],
      pl.veneerAt ct1SentRecvEkAtom.id off = none := by decide
  ven_send_ct2 :
    ∀ off ∈ [0x16c, 0x1ec, 0x1f0, 0x1fc, 0x214, 0x268, 0x26c, 0x278, 0x2b4, 0x330, 0x354,
             0x368, 0x3a4, 0x3b8, 0x3cc, 0x40c, 0x430, 0x444, 0x470, 0x47c, 0x488],
      pl.veneerAt ct1SentEkRecvSendCt2Atom.id off = none := by decide
  ven_send_ct2_enc :
    ∀ off ∈ [0x34, 0x40, 0x58, 0x74, 0x90, 0xbc, 0xe4, 0xf8, 0x144, 0x150],
      pl.veneerAt sendCt2EncoderAtom.id off = none := by decide
  ven_no_hdr :
    ∀ off ∈ [0x6c, 0x78, 0x84, 0xb0, 0xc4, 0xf4, 0x104, 0x114, 0x128, 0x12c, 0x138, 0x278,
             0x2a0, 0x2b4, 0x2ec, 0x2f8, 0x308, 0x410, 0x428, 0x440, 0x45c, 0x470, 0x4a8,
             0x4bc, 0x4d0, 0x4d8, 0x57c, 0x5a0, 0x5b8, 0x5d8, 0x5e8],
      pl.veneerAt noHdrRecvHdrChunkAtom.id off = none := by decide
  ven_ct1_ack :
    ∀ off ∈ [0x5c, 0x68, 0x74, 0x94, 0xfc, 0x140, 0x154, 0x168, 0x180, 0x198, 0x1ec, 0x200, 0x248],
      pl.veneerAt ct1AckRecvEkChunkAtom.id off = none := by decide
  ven_keys_sampled :
    ∀ off ∈ [0xb4, 0xe8, 0x104, 0x114, 0x140, 0x160, 0x17c, 0x1a8],
      pl.veneerAt keysSampledRecvCt1ChunkAtom.id off = none := by decide
  ven_hdr_sent :
    ∀ off ∈ [0x64, 0x70, 0x7c, 0xe4, 0xf4, 0x108, 0x134, 0x15c, 0x16c, 0x1a0, 0x1c0],
      pl.veneerAt headerSentRecvCt1ChunkAtom.id off = none := by decide
  ven_ct1_recv :
    ∀ off ∈ [0xa4, 0xd4, 0xec, 0x108],
      pl.veneerAt ct1RecvRecvCt2ChunkAtom.id off = none := by decide
  ven_ek_sent_ct1 :
    ∀ off ∈ [0x50, 0x5c, 0x68, 0x94, 0xa8, 0xd8, 0xec, 0xfc, 0x110, 0x114, 0x120, 0x194,
             0x1dc, 0x1e0, 0x1ec, 0x238, 0x240, 0x24c, 0x280, 0x294, 0x31c, 0x344, 0x358,
             0x394, 0x3a0, 0x3b0, 0x4c4, 0x4dc, 0x4f8, 0x50c, 0x51c, 0x534, 0x548, 0x55c,
             0x570, 0x584, 0x594, 0x5d4, 0x5dc, 0x60c, 0x618, 0x65c, 0x670, 0x680, 0x698,
             0x6ac, 0x6c0, 0x6d0, 0x838, 0x84c, 0x870, 0x888, 0x8a4, 0x8c8, 0x8d8, 0x8e4],
      pl.veneerAt ekSentCt1RecvRecvCt2ChunkAtom.id off = none := by decide
  ven_states_recv :
    ∀ off ∈ statesRecvCallOffsets,
      pl.veneerAt statesRecvAtom.id off = none := by decide

/-- Persistent `.text` and `.rodata` bundle for `ChunkedRecv*` and `StatesRecv*`. -/
@[expose] def SpqrRecvCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded spqrDoReserveAtom pl ∗
  CodeAtomLoaded spqrFinishGrowAtom pl ∗
  CodeAtomLoaded ct2SampledRecvNextEpochAtom pl ∗
  CodeAtomLoaded ekRecvCt1SampledRecvCt1AckAtom pl ∗
  CodeAtomLoaded ct1SentRecvEkAtom pl ∗
  CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl ∗
  CodeAtomLoaded sendCt2EncoderAtom pl ∗
  CodeAtomLoaded noHdrRecvHdrChunkAtom pl ∗
  CodeAtomLoaded ct1AckRecvEkChunkAtom pl ∗
  CodeAtomLoaded keysSampledRecvCt1ChunkAtom pl ∗
  CodeAtomLoaded headerSentRecvCt1ChunkAtom pl ∗
  CodeAtomLoaded ct1RecvRecvCt2ChunkAtom pl ∗
  CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl ∗
  CodeAtomLoaded statesRecvAtom pl ∗
  RODataAtomLoaded statesRecvJtAtom pl ∗
  RODataAtomLoaded ctLabelAtom pl ∗
  RODataAtomLoaded hdrLabelAtom pl ∗
  RODataAtomLoaded sckaLabelAtom pl ∗
  RODataAtomLoaded zeroSalt32Atom pl

instance instSepPersistentSpqrRecvCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrRecvCodeCtx pl) := by
  unfold SpqrRecvCodeCtx
  infer_instance

/-! ## 2. `StatesWf`, Log Filter, Niche Inequality, & `Relocatable` Lemmas -/

/-- Well-formedness of an active `PolyDecoder`: sorted `SortedSet<Pt>` buckets and
`2 * ptsNeeded ≤ MAX_MALLOC_REQ`. -/
@[expose] def DecoderRecvWf (dec : PolyDecoder) : Prop :=
  PolyDecoderWf dec ∧ 2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ

/-- Well-formedness invariant across all `PolyDecoder`s embedded in `st`. -/
@[expose] def StatesWf {F : ShaCompress} : States spqrPolyApi (spqrAuthApi F) → Prop
  | .keysUnsampled _ => True
  | .keysSampled _ => True
  | .headerSent s => DecoderRecvWf s.receiving_ct1
  | .ct1Received _ => True
  | .ekSentCt1Received s => DecoderRecvWf s.receiving_ct2
  | .noHeaderReceived s => DecoderRecvWf s.receiving_hdr
  | .headerReceived s => DecoderRecvWf s.receiving_ek
  | .ct1Sampled s => DecoderRecvWf s.receiving_ek
  | .ekReceivedCt1Sampled _ => True
  | .ct1Acknowledged s => DecoderRecvWf s.receiving_ek
  | .ct2Sampled _ => True

/-- `MAX_MALLOC_REQ` bound on `rootKey` when `EkSentCt1Received::recv_ct2_chunk` invokes
`Authenticator::update` (`self.rootKey ++ ss`, `32` B). -/
@[expose] def StatesRootKeyMaxOk {F : ShaCompress} : States spqrPolyApi (spqrAuthApi F) → Prop
  | .ekSentCt1Received s => s.uc.auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ
  | _ => True

/-- Global `log::MAX_LOG_LEVEL_FILTER ≤ 1` (`Off` / `Error`) skipping `log::warn!` and `log::info!`
formatting calls in `Ct1SentEkReceived::send_ct2` and `States::recv`. -/
@[expose] def LogFilterOff (pl : LinkPlacement) (dqLog : Dfrac) (logVal : BitVec 64) : SepProp :=
  ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal

/-- Second `u64` niche word `-2` (`0xfffffffffffffffe`) used by 3-way `Result<RecvChunk, Error>`
envelopes whose `Ok` enum already uses `-1` (`vecNoneNicheWord`). -/
@[expose] def resultErrNicheWord : BitVec 64 := 0xfffffffffffffffe#64

theorem cap_ne_niche_words {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap ≠ vecNoneNicheWord ∧ BitVec.ofNat 64 cap ≠ resultErrNicheWord := by
  have h1 : vecNoneNicheWord.toNat = 2 ^ 64 - 1 := by decide
  have h2 : resultErrNicheWord.toNat = 2 ^ 64 - 2 := by decide
  have hc : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := congrArg BitVec.toNat e; omega
  · have := congrArg BitVec.toNat e; omega

/-- Any `PolyEncoderOwn` starts with `leBytes32 0#32 ++ pad0` or `leBytes32 1#32 ++ pad0`, so its
leading `u64` word has low 32 bits `0` or `1` and can never equal `2#64` (even for arbitrary
uninitialized `pad0`). -/
theorem polyEncoder_word0_ne_two {tag : BitVec 32} (htag : tag = 0#32 ∨ tag = 1#32)
    {pad0 : List (BitVec 8)} (_hpad : pad0.length = 4) :
    word64OfBytesLE (leBytes32 tag ++ pad0) 0 ≠ 2#64 := by
  intro heq
  have hbit := congrArg (fun w : BitVec 64 => w.getLsbD 1) heq
  rcases htag with rfl | rfl
  · have hb0 : leBytes32 0#32 = [0#8, 0#8, 0#8, 0#8] := by decide
    rw [hb0] at hbit
    unfold word64OfBytesLE word32OfBytesLE at hbit
    simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
      BitVec.getLsbD_append] at hbit
    simp at hbit
  · have hb1 : leBytes32 1#32 = [1#8, 0#8, 0#8, 0#8] := by decide
    rw [hb1] at hbit
    unfold word64OfBytesLE word32OfBytesLE at hbit
    simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
      BitVec.getLsbD_append] at hbit
    simp at hbit

/-- Peel one `Except` bind `(m >>= f) = .ok b` into `∃ a, m = .ok a ∧ f a = .ok b`. -/
theorem except_bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) :
    ∃ a : α, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem decodedMessageLoop_length (dec : PolyDecoder) (pvs : List (List Pt)) :
    ∀ (rem i : Nat) (polys : List (Option Poly)) (acc out : List (BitVec 8))
      {polys' : List (Option Poly)},
      dec.decodedMessageLoop pvs i rem polys acc = .ok (polys', out) →
      out.length = acc.length + 2 * rem
  | 0, _, _, _, _, _, h => by
    unfold PolyDecoder.decodedMessageLoop at h
    cases h
    omega
  | rem + 1, i, polys, acc, out, _, h => by
    unfold PolyDecoder.decodedMessageLoop at h
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    all_goals try (first | cases h | split at h)
    all_goals try (first | cases h | split at h)
    all_goals try (first | cases h | split at h)
    all_goals try (first | cases h | split at h)
    all_goals try (first | cases h | split at h)
    all_goals try (first | cases h | split at h)
    all_goals try (first | cases h | split at h)
    all_goals try (first | cases h | split at h)
    all_goals try (first | cases h | split at h)
    all_goals
      have ih := decodedMessageLoop_length dec pvs rem (i + 1) _ _ out h
      simp only [List.length_append, CryptoVerification.LibsignalSpqrV1.u16ToBeBytes,
        List.length_cons, List.length_nil] at ih
      omega

/-- Whenever `dec.decodedMessage` returns `.ok (some out)`, `out.length = 2 * dec.ptsNeeded`. -/
theorem decodedMessage_some_length {dec : PolyDecoder} {out : List (BitVec 8)}
    (h : dec.decodedMessage = .ok (some out)) :
    out.length = 2 * dec.ptsNeeded := by
  unfold PolyDecoder.decodedMessage at h
  cases hc : dec.isComplete
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    rcases except_bind_ok h with ⟨⟨retNone, pvs⟩, _, h1⟩
    dsimp only at h1
    cases hrn : retNone
    · simp only [hrn, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hmul : dec.ptsNeeded * 2 > CryptoVerification.LibsignalSpqrV1.USIZE_MAX
      · simp [hmul] at h1
      · simp only [hmul, ↓reduceIte] at h1
        rcases except_bind_ok h1 with ⟨⟨polys', out'⟩, hloop, hret⟩
        cases hret
        have hlen := decodedMessageLoop_length dec pvs dec.ptsNeeded 0
          (List.replicate 16 none) [] out' hloop
        simpa using hlen
    · simp only [hrn, ↓reduceIte] at h1
      cases h1
  · simp only [hc, ↓reduceIte] at h
    cases h

/-- Physical heap cost of allocating `req` bytes when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocPhysCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocPhysCost req

/-- Slot heap cost of allocating `req` bytes when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocSlotsCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocSlotsCost req

theorem req_le_max_of_phys_avail {req physAvail : Nat}
    (hcost : mallocPhysCost req ≤ physAvail)
    (hbound : req ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ) :
    req ≤ MAX_MALLOC_REQ := by
  rcases hbound with h | hpa
  · exact h
  · unfold mallocPhysCost at hcost
    by_cases hlt : req < MMAP_THRESHOLD
    · unfold MMAP_THRESHOLD at hlt; unfold MAX_MALLOC_REQ; omega
    · simp only [hlt, ↓reduceIte] at hcost
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize at hcost
      omega

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

theorem relocatable_polyEncoderTag64Own (block : BitVec 64 → Nat → SepProp)
    (enc : PolyEncoder) :
    Relocatable 0x190 (fun p => PolyEncoderTag64Own block p .full enc) := by
  cases hs : enc.s with
  | points pts =>
    have hbody : ∀ pad1 : List (BitVec 8), pad1.length = 4 → pts.length = 16 →
        Relocatable 0x190 (fun p =>
          ptsToU64 p .full 0#64 ∗
          PointSliceOwn block (p + 8#64) .full pts ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗
          ptsTo (p + 0x18c#64) .full pad1) := by
      intro pad1 hp1 hpts
      have hslice := relocatable_pointSliceOwn block pts
      rw [hpts] at hslice
      have h392 := Relocatable.seq (relocatable_ptsToU64 0#64) hslice
      have h396 := Relocatable.seq h392 (relocatable_ptsToU32 enc.idx)
      have h400 := Relocatable.seq h396 (relocatable_ptsTo pad1 hp1)
      refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h400
      · change (((ptsToU64 p .full 0#64 ∗ PointSliceOwn block (p + 8#64) .full pts) ∗
          ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1) ⊢ _
        sep_perm
      · change _ ⊢ (((ptsToU64 p .full 0#64 ∗ PointSliceOwn block (p + 8#64) .full pts) ∗
          ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1)
        sep_perm
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun pad1 =>
        Relocatable.bound_left (Relocatable.pure_left (pad1.length = 4 ∧ pts.length = 16)
          fun ⟨hp1, hpts⟩ => hbody pad1 hp1 hpts))
    constructor
    · apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; intro hbnd
      apply pure_sepConj_elim_left; rintro ⟨hp1, hpts⟩
      unfold PolyEncoderTag64Own
      simp only [hs]
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hp1⟩)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1 ∗
        (ptsToU64 p .full 0#64 ∗ PointSliceOwn block (p + 8#64) .full pts)) ?_
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hpts))
    · unfold PolyEncoderTag64Own
      simp only [hs]
      apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗
        (ptsToU64 p .full 0#64 ∗ PointSliceOwn block (p + 8#64) .full pts ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1)) ?_
      apply pure_sepConj_elim_left; intro hpts
      apply Entails.trans _ (sepExists_intro _ pad1)
      exact Entails.trans (pure_intro_left ⟨hp1, hpts⟩) (pure_intro_left hbnd)
  | polys polys =>
    have hbody : ∀ pad1 : List (BitVec 8), pad1.length = 4 → polys.length = 16 →
        Relocatable 0x190 (fun p =>
          ptsToU64 p .full 1#64 ∗
          PolySliceOwn block (p + 8#64) .full polys ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗
          ptsTo (p + 0x18c#64) .full pad1) := by
      intro pad1 hp1 hpolys
      have hslice := relocatable_polySliceOwn block polys
      rw [hpolys] at hslice
      have h392 := Relocatable.seq (relocatable_ptsToU64 1#64) hslice
      have h396 := Relocatable.seq h392 (relocatable_ptsToU32 enc.idx)
      have h400 := Relocatable.seq h396 (relocatable_ptsTo pad1 hp1)
      refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h400
      · change (((ptsToU64 p .full 1#64 ∗ PolySliceOwn block (p + 8#64) .full polys) ∗
          ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1) ⊢ _
        sep_perm
      · change _ ⊢ (((ptsToU64 p .full 1#64 ∗ PolySliceOwn block (p + 8#64) .full polys) ∗
          ptsToU32 (p + 0x188#64) .full enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1)
        sep_perm
    refine Relocatable.congr (fun p _ => ?_)
      (Relocatable.sepExists fun pad1 =>
        Relocatable.bound_left (Relocatable.pure_left (pad1.length = 4 ∧ polys.length = 16)
          fun ⟨hp1, hpolys⟩ => hbody pad1 hp1 hpolys))
    constructor
    · apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; intro hbnd
      apply pure_sepConj_elim_left; rintro ⟨hp1, hpolys⟩
      unfold PolyEncoderTag64Own
      simp only [hs]
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hp1⟩)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1 ∗
        (ptsToU64 p .full 1#64 ∗ PolySliceOwn block (p + 8#64) .full polys)) ?_
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hpolys))
    · unfold PolyEncoderTag64Own
      simp only [hs]
      apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp1⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗
        (ptsToU64 p .full 1#64 ∗ PolySliceOwn block (p + 8#64) .full polys ∗
          ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1)) ?_
      apply pure_sepConj_elim_left; intro hpolys
      apply Entails.trans _ (sepExists_intro _ pad1)
      exact Entails.trans (pure_intro_left ⟨hp1, hpolys⟩) (pure_intro_left hbnd)

theorem relocatable_unchunkedNoHdrOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : NoHeaderReceived (spqrAuthApi F)) :
    Relocatable 0x38 (fun p => UnchunkedNoHeaderReceivedOwn block p .full u) := by
  unfold UnchunkedNoHeaderReceivedOwn
  exact Relocatable.bound_left (Relocatable.seq (relocatable_authenticatorOwn block u.auth)
    (relocatable_ptsToU64 u.epoch))

theorem relocatable_unchunkedEkSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : EkSent (spqrAuthApi F)) :
    Relocatable 0x50 (fun p => UnchunkedEkSentOwn block p .full u) := by
  unfold UnchunkedEkSentOwn
  refine Relocatable.bound_left ?_
  have h1 := Relocatable.seq (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.dk)
  have h2 := Relocatable.seq h1 (relocatable_ptsToU64 u.epoch)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h2
  · change ((AuthenticatorOwn block p .full u.auth ∗ SpqrByteVecOwn block (p + 0x30#64) .full u.dk) ∗
      ptsToU64 (p + 0x48#64) .full u.epoch) ⊢ _
    sep_perm
  · change _ ⊢ ((AuthenticatorOwn block p .full u.auth ∗ SpqrByteVecOwn block (p + 0x30#64) .full u.dk) ∗
      ptsToU64 (p + 0x48#64) .full u.epoch)
    sep_perm

theorem relocatable_unchunkedEkSentCt1Own {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : EkSentCt1Received (spqrAuthApi F)) :
    Relocatable 0x68 (fun p => UnchunkedEkSentCt1ReceivedOwn block p .full u) := by
  unfold UnchunkedEkSentCt1ReceivedOwn
  refine Relocatable.bound_left ?_
  have h1 := Relocatable.seq (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.dk)
  have h2 := Relocatable.seq h1 (relocatable_spqrByteVecOwn block u.ct1)
  have h3 := Relocatable.seq h2 (relocatable_ptsToU64 u.epoch)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h3
  · change (((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.dk) ∗
      SpqrByteVecOwn block (p + 0x48#64) .full u.ct1) ∗
      ptsToU64 (p + 0x60#64) .full u.epoch) ⊢ _
    sep_perm
  · change _ ⊢ (((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.dk) ∗
      SpqrByteVecOwn block (p + 0x48#64) .full u.ct1) ∗
      ptsToU64 (p + 0x60#64) .full u.epoch)
    sep_perm

theorem relocatable_unchunkedCt1SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : Ct1Sent (spqrAuthApi F)) :
    Relocatable 0x80 (fun p => UnchunkedCt1SentOwn block p .full u) := by
  unfold UnchunkedCt1SentOwn
  refine Relocatable.bound_left ?_
  have h1 := Relocatable.seq (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.hdr)
  have h2 := Relocatable.seq h1 (relocatable_spqrByteVecOwn block u.es)
  have h3 := Relocatable.seq h2 (relocatable_spqrByteVecOwn block u.ct1)
  have h4 := Relocatable.seq h3 (relocatable_ptsToU64 u.epoch)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h4
  · change ((((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.hdr) ∗
      SpqrByteVecOwn block (p + 0x48#64) .full u.es) ∗
      SpqrByteVecOwn block (p + 0x60#64) .full u.ct1) ∗
      ptsToU64 (p + 0x78#64) .full u.epoch) ⊢ _
    sep_perm
  · change _ ⊢ ((((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.hdr) ∗
      SpqrByteVecOwn block (p + 0x48#64) .full u.es) ∗
      SpqrByteVecOwn block (p + 0x60#64) .full u.ct1) ∗
      ptsToU64 (p + 0x78#64) .full u.epoch)
    sep_perm

theorem relocatable_unchunkedCt2SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : Ct2Sent (spqrAuthApi F)) :
    Relocatable 0x38 (fun p => UnchunkedCt2SentOwn block p .full u) := by
  unfold UnchunkedCt2SentOwn
  exact Relocatable.bound_left (Relocatable.seq (relocatable_authenticatorOwn block u.auth)
    (relocatable_ptsToU64 u.epoch))

theorem relocatable_chunkedHeaderSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x370 (fun p => ChunkedHeaderSentOwn block p .full s) := by
  unfold ChunkedHeaderSentOwn
  refine Relocatable.bound_left ?_
  have h1 := Relocatable.seq (relocatable_polyEncoderOwn block s.sending_ek)
    (relocatable_unchunkedEkSentOwn block s.uc)
  have h2 := Relocatable.seq h1 (relocatable_polyDecoderOwn block s.receiving_ct1)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h2
  · change ((PolyEncoderOwn block p .full s.sending_ek ∗
      UnchunkedEkSentOwn block (p + 0x190#64) .full s.uc) ∗
      PolyDecoderOwn block (p + 0x1e0#64) .full s.receiving_ct1) ⊢ _
    sep_perm
  · change _ ⊢ ((PolyEncoderOwn block p .full s.sending_ek ∗
      UnchunkedEkSentOwn block (p + 0x190#64) .full s.uc) ∗
      PolyDecoderOwn block (p + 0x1e0#64) .full s.receiving_ct1)
    sep_perm

theorem relocatable_chunkedCt1RecvOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x1f8 (fun p => ChunkedCt1ReceivedOwn block p .full s) := by
  unfold ChunkedCt1ReceivedOwn
  exact Relocatable.bound_left (Relocatable.seq
    (relocatable_polyEncoderOwn block s.sending_ek)
    (relocatable_unchunkedEkSentCt1Own block s.uc))

theorem relocatable_chunkedEkSentCt1Own {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x1f8 (fun p => ChunkedEkSentCt1ReceivedOwn block p .full s) := by
  unfold ChunkedEkSentCt1ReceivedOwn
  exact Relocatable.bound_left (Relocatable.seq
    (relocatable_unchunkedEkSentCt1Own block s.uc)
    (relocatable_polyDecoderOwn block s.receiving_ct2))

theorem relocatable_chunkedCt2SampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled
      spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x1c8 (fun p => ChunkedCt2SampledOwn block p .full s) := by
  unfold ChunkedCt2SampledOwn
  exact Relocatable.bound_left (Relocatable.seq
    (relocatable_polyEncoderOwn block s.sending_ct2)
    (relocatable_unchunkedCt2SentOwn block s.uc))

end LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement

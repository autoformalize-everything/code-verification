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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# Shared Foundation for SPQR `prost` Varint, `encoded_len`, & `encode` Proofs (`ProtoVarintBase`)

Shared atom abbreviations, placement and code-context bundles, pre-reserved `Vec<u8>` buffer
ownership (`SpqrByteVecCapOwn`), abstract `Bytes::from<Vec<u8>>` contracts, internal `message::encode`
`AbiSpec`s, and pure `encodedLen` bridge theorems for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit Reaches
  pers_dup sepConj_mono sepConj_mono_right sepConj_elim_left
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (
  LinkPlacement AtomId CodeAtom ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB VersionNegotiationPB
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint32Field encodeUint64Field encodeInt32Field
  encodeBoolField encodeBytesUncond encodeBytesField encodeRepeatedBytes
  encodeMessage encodeOptMessage encodeState
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen u32VarintFieldEncodedLen u64VarintFieldEncodedLen i32VarintFieldEncodedLen
  bytesFieldEncodedLen authenticatorPBEncodedLen u32VarintFieldEncodedLen_eq_proto
  u64VarintFieldEncodedLen_eq_proto bytesFieldEncodedLen_eq_proto
  authenticatorPBEncodedLen_eq_proto protoEncodedLenVarint_eq_varintLen
)
open LibsignalBinary.Proofs.Wire.Prost (ProstDecodeErrorInnerOwn prostDecodeErrorFromSpec)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrDecodeVarintSlowSym extProstDecodeErrorFromSym extBytesFromVecSym extMemcpySym
  SpqrByteVecOwn SpqrByteVecSliceOwn ProtoAuthenticatorOwn EpochDirectionPBOwn
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrFinishGrowAtom spqrDoReserveAtom)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  PolynomialEncoderPBOwn PolynomialDecoderPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn UnchunkedCt1SentPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstKindNonOwning ProstDecodeErrOwn)
open LibsignalBinary.Generated.Spqr (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECs9vWyNfiRYgx_4spqrAtom
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs9vWyNfiRYgx_4spqrAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes15encode_repeatedINtNtCshlmZ2E5RoO1_5alloc3vec3VechEBW_ECs9vWyNfiRYgx_4spqrAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs9vWyNfiRYgx_4spqrAtom
  rNvXsV_NtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchetNtB5_5ChainNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXs3_NtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5chainNtB5_5EpochNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXs5_NtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchetNtB5_17PolynomialEncoderNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXsd_NtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchetNtB5_17PolynomialDecoderNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXs3_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_13KeysUnsampledNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXsb_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_10HeaderSentNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXsj_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_6EkSentNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXsr_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_17EkSentCt1ReceivedNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXsz_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_16NoHeaderReceivedNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXsH_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_14HeaderReceivedNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXsX_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_7Ct1SentNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXs15_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB6_17Ct1SentEkReceivedNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXs1d_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB6_7Ct2SentNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXsj_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunkedNtB5_10HeaderSentNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXsX_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunkedNtB5_10Ct1SampledNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXsP_NtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchetNtB5_7V1StateNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  spqr_rNvXsP_NtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchetNtB5_7V1StateNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet11ChainParamsINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBUAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet13AuthenticatorINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBUAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialDecoderINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBUAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBUAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5chain5epoch14EpochDirectionINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBYAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17EkSentCt1ReceivedINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBYAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked7Ct1SentINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBYAtom
  rNvYNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateNtNtCslxaXlBbp2xk_5prost7message7Message13encode_to_vecB8Atom
  spqr_rNvYNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateNtNtCslxaXlBbp2xk_5prost7message7Message13encode_to_vecB8Atom
)

/-! ## 1. Atom Abbreviations, Placement, & Persistent `.text`/`.rodata` Bundles -/

abbrev decodeVarintAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtom
abbrev encodeVarintAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECs9vWyNfiRYgx_4spqrAtom
abbrev skipFieldAtom := rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs9vWyNfiRYgx_4spqrAtom
#derive_code_word_tree skipFieldAtom
abbrev bytesEncodeRepeatedAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes15encode_repeatedINtNtCshlmZ2E5RoO1_5alloc3vec3VechEBW_ECs9vWyNfiRYgx_4spqrAtom
abbrev bytesMergeAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs9vWyNfiRYgx_4spqrAtom
#derive_code_word_tree bytesMergeAtom

abbrev encLenChainAtom := rNvXsV_NtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchetNtB5_5ChainNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenEpochAtom := rNvXs3_NtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5chainNtB5_5EpochNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenPolyEncoderAtom := rNvXs5_NtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchetNtB5_17PolynomialEncoderNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenPolyDecoderAtom := rNvXsd_NtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchetNtB5_17PolynomialDecoderNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenUcKeysUnsampledAtom := rNvXs3_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_13KeysUnsampledNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenUcHeaderSentAtom := rNvXsb_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_10HeaderSentNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenUcEkSentAtom := rNvXsj_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_6EkSentNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenUcEkSentCt1RecvAtom := rNvXsr_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_17EkSentCt1ReceivedNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenUcNoHeaderRecvAtom := rNvXsz_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_16NoHeaderReceivedNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenUcHeaderRecvAtom := rNvXsH_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_14HeaderReceivedNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenUcCt1SentAtom := rNvXsX_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB5_7Ct1SentNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenUcCt1SentEkRecvAtom := rNvXs15_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB6_17Ct1SentEkReceivedNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenUcCt2SentAtom := rNvXs1d_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunkedNtB6_7Ct2SentNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenChHeaderSentAtom := rNvXsj_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunkedNtB5_10HeaderSentNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenChCt1SampledAtom := rNvXsX_NtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunkedNtB5_10Ct1SampledNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenV1StateAtom := rNvXsP_NtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchetNtB5_7V1StateNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenV1StateJtAtom := spqr_rNvXsP_NtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchetNtB5_7V1StateNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom

abbrev msgEncChainParamsAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet11ChainParamsINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBUAtom
abbrev msgEncAuthenticatorAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet13AuthenticatorINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBUAtom
abbrev msgEncPolyDecoderAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialDecoderINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBUAtom
abbrev msgEncPolyEncoderAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBUAtom
abbrev msgEncEpochDirectionAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5chain5epoch14EpochDirectionINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBYAtom
abbrev msgEncUcEkSentCt1RecvAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17EkSentCt1ReceivedINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBYAtom
abbrev msgEncUcCt1SentAtom := rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked7Ct1SentINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBYAtom

abbrev pqRatchetEncodeToVecAtom := rNvYNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateNtNtCslxaXlBbp2xk_5prost7message7Message13encode_to_vecB8Atom
abbrev pqRatchetEncodeToVecJtAtom := spqr_rNvYNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateNtNtCslxaXlBbp2xk_5prost7message7Message13encode_to_vecB8Atom

@[expose] def skipFieldOffs : List Nat := [0x6c, 0x9c, 0xc8, 0xec]
@[expose] def bytesEncRepOffs : List Nat := [0x48, 0x6c, 0x78, 0xac, 0xd8]
@[expose] def bytesMergeOffs : List Nat := [0x30, 0x78, 0xb4, 0xc8, 0x164, 0x1f0, 0x244, 0x2b0]
@[expose] def decodeVarintOffs : List Nat := [0x1c8, 0x1e0]
@[expose] def encodeVarintOffs : List Nat :=
  [0x64, 0xd4, 0x144, 0x1b4, 0x244, 0x274, 0x324, 0x36c, 0x3b4, 0x414]
@[expose] def encLenV1StateOffs : List Nat :=
  [0x7c, 0xbc, 0x104, 0x144, 0x178, 0x198, 0x1d8, 0x208, 0x258, 0x298,
   0x2f4, 0x334, 0x390, 0x3d0, 0x400, 0x434, 0x474, 0x4a8, 0x4e8]
@[expose] def msgEncChainParamsOffs : List Nat := [0x28, 0x74, 0xb8, 0xcc, 0x100]
@[expose] def msgEncAuthenticatorOffs : List Nat := [0x94, 0xcc, 0xf4, 0x134, 0x15c]
@[expose] def msgEncPolyDecoderOffs : List Nat := [0x24, 0x2c, 0x34, 0x68, 0x9c, 0xac]
@[expose] def msgEncPolyEncoderOffs : List Nat := [0x40, 0x48, 0x7c, 0x8c, 0xa8]
@[expose] def msgEncEpochDirOffs : List Nat := [0x28, 0xa8, 0xdc, 0x114, 0x13c, 0x17c, 0x1a4]
@[expose] def msgEncUcEkSentCt1RecvOffs : List Nat :=
  [0x44, 0x4c, 0x80, 0x98, 0xd4, 0xfc, 0x140, 0x168]
@[expose] def msgEncUcCt1SentOffs : List Nat :=
  [0x44, 0x4c, 0x80, 0x98, 0xd4, 0xfc, 0x140, 0x168, 0x1ac, 0x1d4]
@[expose] def encodeToVecOffs : List Nat :=
  [0x180, 0x1d0, 0x21c, 0x22c, 0x398, 0x3c4, 0x404, 0x42c, 0x470, 0x4a4, 0x4b8,
   0x4ec, 0x4f4, 0x528, 0x55c, 0x5ac, 0x5b4, 0x5d0, 0x5ec, 0x648, 0x670, 0x6ac,
   0x6c8, 0x6fc, 0x704, 0x7ec, 0x850, 0x8a8, 0x8b0, 0x8e8, 0x8f0, 0x924, 0x93c,
   0x978, 0x9a0, 0x9c0, 0xa0c, 0xa64, 0xa6c, 0xa80, 0xa98, 0xab4, 0xaf0, 0xb90,
   0xc30, 0xc64, 0xc94, 0xcc0, 0xcc8, 0xcfc, 0xd10, 0xd1c, 0xd58, 0xd8c, 0xdc8,
   0xe10, 0xe54, 0xe9c, 0xee4, 0xf2c, 0xf70, 0xfb8, 0xfec, 0xff4, 0x1028, 0x103c,
   0x1060, 0x1094, 0x109c, 0x10d0, 0x10e4, 0x1108, 0x111c, 0x1144, 0x1158, 0x1170,
   0x1188, 0x119c, 0x11bc, 0x11f0, 0x11f8, 0x122c, 0x1244, 0x1280, 0x12a8, 0x12ec,
   0x1314, 0x1344, 0x1378, 0x1380, 0x13b4, 0x13cc, 0x1408, 0x1430, 0x1450, 0x1468,
   0x149c, 0x14a4, 0x14d8, 0x14f0, 0x152c, 0x1554, 0x1598, 0x15c0, 0x1604, 0x162c, 0x1648]

@[expose] def veneersNone (pl : LinkPlacement) (atomId : AtomId) (offs : List Nat) : Bool :=
  offs.all fun off => (pl.veneerAt atomId off).isNone

theorem veneer_none_of_all {pl : LinkPlacement} {atomId : AtomId} {offs : List Nat}
    (hall : veneersNone pl atomId offs = true) {off : Nat}
    (hmem : off ∈ offs := by decide) :
    pl.veneerAt atomId off = none := by
  unfold veneersNone at hall
  rw [List.all_eq_true] at hall
  exact Option.isNone_iff_eq_none.mp (hall off hmem)

/-- Placement hypotheses for all `ProtoVarint*`, `ProtoEncodedLen*`, and `ProtoEncode*` atoms. -/
structure ProtoEncodePlacement (pl : LinkPlacement) : Prop where
  sym_decode_varint_slow :
    pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide
  ven_varint_slow : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide
  ven_do_reserve_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none := by decide
  ven_fg_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none := by decide
  ven_fg_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none := by decide
  ven_fg_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none := by decide
  ven_decode_varint : veneersNone pl decodeVarintAtom.id decodeVarintOffs = true := by decide
  ven_encode_varint : veneersNone pl encodeVarintAtom.id encodeVarintOffs = true := by decide
  ven_skip_field : veneersNone pl skipFieldAtom.id skipFieldOffs = true := by decide
  ven_bytes_enc_rep : veneersNone pl bytesEncodeRepeatedAtom.id bytesEncRepOffs = true := by decide
  ven_bytes_merge : veneersNone pl bytesMergeAtom.id bytesMergeOffs = true := by decide
  ven_enc_len_chain : pl.veneerAt encLenChainAtom.id 0x7c = none := by decide
  ven_enc_len_ch_hdr : veneersNone pl encLenChHeaderSentAtom.id [0x20, 0x5c, 0xc0] = true := by decide
  ven_enc_len_ch_ct1 : veneersNone pl encLenChCt1SampledAtom.id [0x20, 0x5c, 0xc0] = true := by decide
  ven_enc_len_v1 : veneersNone pl encLenV1StateAtom.id encLenV1StateOffs = true := by decide
  ven_msg_enc_cp : veneersNone pl msgEncChainParamsAtom.id msgEncChainParamsOffs = true := by decide
  ven_msg_enc_auth : veneersNone pl msgEncAuthenticatorAtom.id msgEncAuthenticatorOffs = true := by decide
  ven_msg_enc_dec : veneersNone pl msgEncPolyDecoderAtom.id msgEncPolyDecoderOffs = true := by decide
  ven_msg_enc_enc : veneersNone pl msgEncPolyEncoderAtom.id msgEncPolyEncoderOffs = true := by decide
  ven_msg_enc_dir : veneersNone pl msgEncEpochDirectionAtom.id msgEncEpochDirOffs = true := by decide
  ven_msg_enc_uc_ekct1 : veneersNone pl msgEncUcEkSentCt1RecvAtom.id msgEncUcEkSentCt1RecvOffs = true := by decide
  ven_msg_enc_uc_ct1 : veneersNone pl msgEncUcCt1SentAtom.id msgEncUcCt1SentOffs = true := by decide
  ven_encode_to_vec : veneersNone pl pqRatchetEncodeToVecAtom.id encodeToVecOffs = true := by decide

/-- Loaded code bundle for `ProtoVarint*` (`decode_varint`, `encode_varint`, `skip_field`, `bytes::*`). -/
@[expose] def ProtoVarintCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded decodeVarintSlowAtom pl ∗
  CodeAtomLoaded spqrFinishGrowAtom pl ∗
  CodeAtomLoaded spqrDoReserveAtom pl ∗
  CodeAtomLoaded decodeVarintAtom pl ∗
  CodeAtomLoaded encodeVarintAtom pl ∗
  CodeAtomLoaded skipFieldAtom pl ∗
  CodeAtomLoaded bytesEncodeRepeatedAtom pl ∗
  CodeAtomLoaded bytesMergeAtom pl

instance instSepPersistentProtoVarintCodeCtx (pl : LinkPlacement) :
    SepPersistent (ProtoVarintCodeCtx pl) := by
  unfold ProtoVarintCodeCtx; infer_instance

/-- Loaded code + `.rodata` jump-table bundle for all 16 `Message::encoded_len` atoms. -/
@[expose] def ProtoEncodedLenCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded encLenChainAtom pl ∗
  CodeAtomLoaded encLenEpochAtom pl ∗
  CodeAtomLoaded encLenPolyEncoderAtom pl ∗
  CodeAtomLoaded encLenPolyDecoderAtom pl ∗
  CodeAtomLoaded encLenUcKeysUnsampledAtom pl ∗
  CodeAtomLoaded encLenUcHeaderSentAtom pl ∗
  CodeAtomLoaded encLenUcEkSentAtom pl ∗
  CodeAtomLoaded encLenUcEkSentCt1RecvAtom pl ∗
  CodeAtomLoaded encLenUcNoHeaderRecvAtom pl ∗
  CodeAtomLoaded encLenUcHeaderRecvAtom pl ∗
  CodeAtomLoaded encLenUcCt1SentAtom pl ∗
  CodeAtomLoaded encLenUcCt1SentEkRecvAtom pl ∗
  CodeAtomLoaded encLenUcCt2SentAtom pl ∗
  CodeAtomLoaded encLenChHeaderSentAtom pl ∗
  CodeAtomLoaded encLenChCt1SampledAtom pl ∗
  CodeAtomLoaded encLenV1StateAtom pl ∗
  RODataAtomLoaded encLenV1StateJtAtom pl

instance instSepPersistentProtoEncodedLenCodeCtx (pl : LinkPlacement) :
    SepPersistent (ProtoEncodedLenCodeCtx pl) := by
  unfold ProtoEncodedLenCodeCtx; infer_instance

/-- Loaded code + `.rodata` bundle for all 7 `message::encode` atoms and `PqRatchetState::encode_to_vec`. -/
@[expose] def ProtoEncodeCodeCtx (pl : LinkPlacement) : SepProp :=
  ProtoVarintCodeCtx pl ∗
  ProtoEncodedLenCodeCtx pl ∗
  CodeAtomLoaded msgEncChainParamsAtom pl ∗
  CodeAtomLoaded msgEncAuthenticatorAtom pl ∗
  CodeAtomLoaded msgEncPolyDecoderAtom pl ∗
  CodeAtomLoaded msgEncPolyEncoderAtom pl ∗
  CodeAtomLoaded msgEncEpochDirectionAtom pl ∗
  CodeAtomLoaded msgEncUcEkSentCt1RecvAtom pl ∗
  CodeAtomLoaded msgEncUcCt1SentAtom pl ∗
  CodeAtomLoaded pqRatchetEncodeToVecAtom pl ∗
  RODataAtomLoaded pqRatchetEncodeToVecJtAtom pl

instance instSepPersistentProtoEncodeCodeCtx (pl : LinkPlacement) :
    SepPersistent (ProtoEncodeCodeCtx pl) := by
  unfold ProtoEncodeCodeCtx; infer_instance

/-! ## 2. Framing, `.rodata` Jump-Table, Error-Envelope, & Allocator Budget Helpers -/

theorem reaches_pull_exists_4 {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right,
      sepExists_sepConj_right]
  exact Reaches.exists_left hk

theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
      (by omega) hrel hlen

theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {callerAtom : CodeAtom} {atom : ObjDataAtom} {pl : LinkPlacement}
    {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hsplit : state ⊢ state ∗ ctx) (hcode : ctx ⊢ CodeAtomLoaded callerAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded callerAtom pl) →
      (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    Reaches onExit pc state post := by
  have hout : ctx ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl))
        (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  have hpre : state ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ⊢ ctx :=
    sepConj_elim_left _ _
  exact hk hsub (Entails.trans hsub hcode) (by omega)

theorem prostDecodeErrOwn_of_inner_zero (block : BitVec 64 → Nat → SepProp)
    (errPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (hkind : ProstKindNonOwning kindBytes) :
    ProstDecodeErrorInnerOwn block errPtr kindBytes 0 [] ⊢
      ProstDecodeErrOwn block errPtr 0 := by
  unfold ProstDecodeErrorInnerOwn ProstDecodeErrOwn
  apply sepExists_elim; intro stackPtr
  apply pure_sepConj_elim_left; intro ⟨hne, hal, hva, h64, hlen⟩
  refine Entails.trans ?_ (sepExists_intro _ kindBytes)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ [])
  refine pure_sepConj_intro_left ⟨hne, hkind, Nat.le_refl 0, Nat.le_refl 0⟩ ?_
  unfold ProstDecodeErrorInnerOwn
  refine Entails.trans ?_ (sepExists_intro _ stackPtr)
  exact pure_sepConj_intro_left ⟨hne, hal, hva, h64, hlen⟩ Entails.rfl

/-- Monotone upper bound on `mallocPhysCost req` / `reallocPhysCost req` for all `req ≤ maxReq`. -/
@[expose] def reserveStepPhys (maxReq : Nat) : Nat :=
  Nat.max 1081344 (Arm64.Process.pageAlignUp (maxReq + 20) + 16384)

theorem mallocPhysCost_le_reserveStepPhys {req maxReq : Nat} (hle : req ≤ maxReq) :
    mallocPhysCost req ≤ reserveStepPhys maxReq := by
  unfold mallocPhysCost reserveStepPhys
  by_cases hlt : req < MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  · simp only [hlt, ↓reduceIte]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega

theorem reallocPhysCost_le_reserveStepPhys {req maxReq : Nat} (hle : req ≤ maxReq) :
    reallocPhysCost req ≤ reserveStepPhys maxReq :=
  mallocPhysCost_le_reserveStepPhys hle

theorem mallocSlotsCost_le_32 (req : Nat) : mallocSlotsCost req ≤ 32 := by
  unfold mallocSlotsCost; split <;> omega

theorem reallocSlotsCost_le_36 (req : Nat) : reallocSlotsCost req ≤ 36 := by
  unfold reallocSlotsCost mallocSlotsCost; split <;> omega

/-! ## 3. Pre-Reserved `Vec<u8>` Ownership (`SpqrByteVecCapOwn`) & Buffer Manipulation Lemmas -/

/-- Pre-reserved `Vec<u8>` header (`[cap @ +0x00, bufPtr @ +0x08, bs.length @ +0x10]`) and buffer
slice without hiding `cap` or carrying `block`/`heap`. -/
@[expose] def SpqrByteVecCapOwn (hdrPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : SepProp :=
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
    bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
  (if cap = 0 then emp
   else ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length))

theorem spqrByteVecCapOwn_zero_to_own (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) :
    SpqrByteVecCapOwn hdrPtr bufPtr 0 [] ⊢ SpqrByteVecOwn block hdrPtr .full [] := by
  unfold SpqrByteVecCapOwn SpqrByteVecOwn
  apply pure_sepConj_elim_left; intro ⟨h1, h2, h3, h4, h5⟩
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5⟩ Entails.rfl

theorem spqrByteVecCapOwn_pos_to_own (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hpos : 0 < cap) :
    (SpqrByteVecCapOwn hdrPtr bufPtr cap bs ∗ block bufPtr cap) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  have hne : cap ≠ 0 := by omega
  unfold SpqrByteVecCapOwn SpqrByteVecOwn
  simp only [hne, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (ptsTo bufPtr .full bs ∗
        (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap)))) ?_
  apply pure_sepConj_elim_left; intro hp
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hne, ↓reduceIte]
  exact pure_sepConj_intro_left hp Entails.rfl

theorem bv_add_ofNat_assoc (p : BitVec 64) (a b : Nat) (hab : a + b ≤ 2 ^ 64) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  by_cases hlt : a + b < 2 ^ 64
  · have ha : a < 2 ^ 64 := by omega
    have hb : b < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hlt]
  · have heq : a + b = 2 ^ 64 := by omega
    by_cases ha0 : a = 0
    · subst ha0; simp at heq; subst heq; rfl
    · by_cases hb0 : b = 0
      · subst hb0; simp at heq; subst heq; rfl
      · have ha : a < 2 ^ 64 := by omega
        have hb : b < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, heq, Nat.mod_self]

theorem uninit_split_at (bufPtr : BitVec 64) (used k cap : Nat)
    (hle : used + k ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    ptsToUninit (bufPtr + BitVec.ofNat 64 used) (cap - used) =
      (ptsToUninit (bufPtr + BitVec.ofNat 64 used) k ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (used + k)) (cap - (used + k))) := by
  have hsub : cap - used = k + (cap - (used + k)) := by omega
  have hsum : k + (cap - (used + k)) ≤ 2 ^ 64 := by omega
  rw [hsub, ptsToUninit_add hsum, bv_add_ofNat_assoc bufPtr used k (by omega)]

theorem ptsTo_append_at (bufPtr : BitVec 64) (bs extra : List (BitVec 8))
    (hbd : bufPtr.toNat + (bs.length + extra.length) ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full extra) =
      ptsTo bufPtr .full (bs ++ extra) := by
  have hsum : bs.length + extra.length ≤ 2 ^ 64 := by omega
  rw [ptsTo_append hsum]

/-! ## 4. Abstract `Bytes::from<Vec<u8>>` Bundle & Pre-Reserved Encoding `AbiSpec`s -/

/-- Abstract `Bytes::from<Vec<u8>>` contract on an empty `Vec<u8>` (`cap = 0, len = 0`). -/
@[expose] def spqrBytesFromVecEmptySpec (vtEmpty vecHdrPtr bufPtr sretPtr : BitVec 64)
    (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecHdrPtr ∧ rb.x8 = sretPtr ∧
      vecHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToU64 vecHdrPtr .full 0#64 ∗ ptsToU64 (vecHdrPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecHdrPtr + 16#64) .full 0#64 ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsToU64 vecHdrPtr .full 0#64 ∗ ptsToU64 (vecHdrPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecHdrPtr + 16#64) .full 0#64 ∗ ptsToU64 sretPtr .full vtEmpty ∗
    ptsToU64 (sretPtr + 8#64) .full 1#64 ∗ ptsToU64 (sretPtr + 16#64) .full 0#64 ∗
    ptsToU64 (sretPtr + 24#64) .full 0#64

/-- Abstract `Bytes::from<Vec<u8>>` contract on an even-aligned full `Vec<u8>` (`cap = len ≠ 0`). -/
@[expose] def spqrBytesFromVecEvenSpec (vtEven vecHdrPtr bufPtr sretPtr len : BitVec 64)
    (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecHdrPtr ∧ rb.x8 = sretPtr ∧ len ≠ 0#64 ∧ bufPtr.getLsbD 0 = false ∧
      vecHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToU64 vecHdrPtr .full len ∗ ptsToU64 (vecHdrPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecHdrPtr + 16#64) .full len ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsToU64 vecHdrPtr .full len ∗ ptsToU64 (vecHdrPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecHdrPtr + 16#64) .full len ∗ ptsToU64 sretPtr .full vtEven ∗
    ptsToU64 (sretPtr + 8#64) .full bufPtr ∗ ptsToU64 (sretPtr + 16#64) .full len ∗
    ptsToU64 (sretPtr + 24#64) .full (bufPtr ||| 1#64)

/-- Abstract `STATIC_VTABLE.drop` contract on empty `Bytes` (`data = 0, ptr = 1, len = 0`). -/
@[expose] def spqrBytesDropEmptySpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = 0#64 ∧ rb.x1 = 1#64 ∧ rb.x2 = 0#64⌝
  post := fun _ _ => emp

/-- Abstract `PROMOTABLE_EVEN_VTABLE.drop` contract at `off = cap, len = 0`. -/
@[expose] def spqrBytesDropEvenSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64)
    (cap physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = (bufPtr ||| 1#64) ∧ rb.x1 = bufPtr + BitVec.ofNat 64 cap ∧ rb.x2 = 0#64 ∧
      bufPtr.getLsbD 0 = false ∧ bufPtr ≠ 0#64 ∧
      1 ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToUninit bufPtr cap ∗ block bufPtr cap ∗ heap physAvail slotsAvail
  post := fun _ _ => heap (physAvail + freePhysRefund cap) slotsAvail

/-- Parameterized `Bytes::from<Vec<u8>>` + vtable-drop dependency bundle for `bytes::merge`. -/
structure SpqrBytesFromVecDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed : Nat) : Prop where
  vt_empty_slot : ctx ⊢ ⌜(vtEmpty + 32#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty
  vt_even_slot : ctx ⊢ ⌜(vtEven + 32#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (vtEven + 32#64) .discarded fnDropEven
  from_empty_ok : ∀ vecHdrPtr bufPtr sretPtr : BitVec 64,
    AbiCallOk onExit (pl.symAddr extBytesFromVecSym) ctx
      (spqrBytesFromVecEmptySpec vtEmpty vecHdrPtr bufPtr sretPtr fromStackNeed)
  from_even_ok : ∀ vecHdrPtr bufPtr sretPtr len : BitVec 64,
    AbiCallOk onExit (pl.symAddr extBytesFromVecSym) ctx
      (spqrBytesFromVecEvenSpec vtEven vecHdrPtr bufPtr sretPtr len fromStackNeed)
  drop_empty_ok : AbiCallOk onExit fnDropEmpty ctx (spqrBytesDropEmptySpec dropStackNeed)
  drop_even_ok : ∀ (bufPtr : BitVec 64) (cap pa sa : Nat),
    AbiCallOk onExit fnDropEven ctx
      (spqrBytesDropEvenSpec heap block bufPtr cap pa sa dropStackNeed)

/-- Pre-reserved `encode_varint(val @ x0, vecPtr @ x1)` (`0` heap allocations). -/
@[expose] def prostEncodeVarintCapSpec (val vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
    SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val)

#derive_abi_frames prostEncodeVarintCapSpec

/-- Pre-reserved `bytes::encode_repeated(tag @ w0, slicePtr @ x1, sliceLen @ x2, vecPtr @ x3)`. -/
@[expose] def prostBytesEncodeRepeatedCapSpec (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = slicePtr ∧
      rb.x2 = BitVec.ofNat 64 vss.length ∧ rb.x3 = vecPtr ∧
      1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
      slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
      bs.length + (encodeRepeatedBytes tag vss).length ≤ cap⌝ ∗
    SpqrByteVecSliceOwn block slicePtr dq vss ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    SpqrByteVecSliceOwn block slicePtr dq vss ∗
    SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeRepeatedBytes tag vss)

/-- Pre-reserved `ChainParams::encode(tag @ w0, maxJump @ w1, maxOooKeys @ w2, vecPtr @ x3)`. -/
@[expose] def prostMsgEncodeChainParamsCapSpec (tag : BitVec 32) (p : ChainParamsPB)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1.truncate 32 = p.maxJump ∧
      rb.x2.truncate 32 = p.maxOooKeys ∧ rb.x3 = vecPtr ∧
      1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
      bs.length + (encodeMessage ChainParamsPB.encodeRaw tag p).length ≤ cap⌝ ∗
    SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p)

#derive_abi_frames prostMsgEncodeChainParamsCapSpec

/-- Generic pre-reserved `message::encode` with hardcoded field tag (`x0 = msgPtr, x1 = vecPtr`). -/
@[expose] def prostMsgEncodeFixedTagCapSpec (msgPtr vecPtr bufPtr : BitVec 64)
    (ownPred : SepProp) (outBytes : List (BitVec 8)) (cap : Nat)
    (bs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = msgPtr ∧ rb.x1 = vecPtr ∧ bs.length + outBytes.length ≤ cap⌝ ∗
    ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes)

#derive_abi_frames prostMsgEncodeFixedTagCapSpec

/-- Generic pre-reserved `message::encode` with dynamic field tag (`w0 = tag, x1 = msgPtr, x2 = vecPtr`). -/
@[expose] def prostMsgEncodeDynTagCapSpec (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (ownPred : SepProp) (outBytes : List (BitVec 8)) (cap : Nat)
    (bs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = msgPtr ∧ rb.x2 = vecPtr ∧
      1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + outBytes.length ≤ cap⌝ ∗
    ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes)

#derive_abi_frames prostMsgEncodeDynTagCapSpec

/-! ## 5. Pure `encodedLen` Models & `LibsignalSpqrV1.Proto` Bridge Theorems -/

@[expose] def repeatedBytesBodiesLen (vss : List (List (BitVec 8))) : Nat :=
  vss.foldl (fun acc v => acc + (varintLen (BitVec.ofNat 64 v.length) + v.length)) 0

@[expose] def repeatedBytesFieldEncodedLen (vss : List (List (BitVec 8))) : Nat :=
  repeatedBytesBodiesLen vss + vss.length

private theorem repeatedBytes_foldl_add (init : Nat) (vss : List (List (BitVec 8))) :
    vss.foldl (fun acc v => acc + (varintLen (BitVec.ofNat 64 v.length) + v.length)) init =
      init + repeatedBytesBodiesLen vss := by
  unfold repeatedBytesBodiesLen
  induction vss generalizing init with
  | nil => simp
  | cons v rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + _), ih (varintLen (BitVec.ofNat 64 v.length) + v.length)]
    omega

theorem repeatedBytesBodiesLen_cons (v : List (BitVec 8)) (rest : List (List (BitVec 8))) :
    repeatedBytesBodiesLen (v :: rest) =
      (varintLen (BitVec.ofNat 64 v.length) + v.length) + repeatedBytesBodiesLen rest := by
  unfold repeatedBytesBodiesLen
  simp only [List.foldl_cons, Nat.zero_add]
  exact repeatedBytes_foldl_add _ rest

theorem encodeKey_len_one (tag : BitVec 32) (wt : WireType)
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeKey tag wt).length = 1 := by
  have hlt : ((tag <<< 3) ||| wt.toU32).zeroExtend 64 < 0x80#64 := by
    rcases htag with ⟨_, h2⟩
    rw [BitVec.le_def] at h2
    change tag.toNat ≤ 15 at h2
    rw [BitVec.lt_def, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_or]
    have hsh : (tag <<< 3).toNat < 2 ^ 7 := by
      rw [BitVec.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]; omega
    have hwt : wt.toU32.toNat < 2 ^ 7 := by cases wt <;> decide
    exact Nat.or_lt_two_pow hsh hwt
  dsimp only [encodeKey, encodeVarint, CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux]
  split
  · rfl
  · contradiction

theorem repeatedBytesFieldEncodedLen_eq_proto (tag : BitVec 32)
    (vss : List (List (BitVec 8))) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeRepeatedBytes tag vss).length = repeatedBytesFieldEncodedLen vss := by
  unfold repeatedBytesFieldEncodedLen
  induction vss with
  | nil => rfl
  | cons v rest ih =>
    change (encodeBytesUncond tag v ++ encodeRepeatedBytes tag rest).length =
      repeatedBytesBodiesLen (v :: rest) + (v :: rest).length
    rw [List.length_append, List.length_cons, repeatedBytesBodiesLen_cons, ih]
    unfold encodeBytesUncond
    simp only [List.length_append, encodeKey_len_one tag .lengthDelimited htag,
      ← protoEncodedLenVarint_eq_varintLen,
      CryptoVerification.LibsignalSpqrV1.Proto.encodedLenVarint]
    omega

@[expose] def boolFieldEncodedLen (b : Bool) : Nat :=
  if b then 2 else 0

theorem boolFieldEncodedLen_eq_proto (tag : BitVec 32) (b : Bool)
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeBoolField tag b).length = boolFieldEncodedLen b := by
  unfold encodeBoolField boolFieldEncodedLen
  cases b
  · rfl
  · simp [encodeKey_len_one tag .varint htag]

theorem encodeMessage_length {M : Type} (encRaw : M → List (BitVec 8))
    (tag : BitVec 32) (m : M) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeMessage encRaw tag m).length =
      1 + varintLen (BitVec.ofNat 64 (encRaw m).length) + (encRaw m).length := by
  unfold encodeMessage
  simp only [List.length_append, encodeKey_len_one tag .lengthDelimited htag,
    ← protoEncodedLenVarint_eq_varintLen,
    CryptoVerification.LibsignalSpqrV1.Proto.encodedLenVarint]

theorem encodeOptMessage_length {M : Type} (encRaw : M → List (BitVec 8))
    (tag : BitVec 32) (opt : Option M) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeOptMessage encRaw tag opt).length =
      match opt with
      | none => 0
      | some m => 1 + varintLen (BitVec.ofNat 64 (encRaw m).length) + (encRaw m).length := by
  cases opt with
  | none => rfl
  | some m => exact encodeMessage_length encRaw tag m htag

@[expose] def optAuthenticatorFieldEncodedLen : Option ProtoAuthenticator → Nat
  | none => 0
  | some a =>
    let inner := authenticatorPBEncodedLen a
    1 + varintLen (BitVec.ofNat 64 inner) + inner

theorem optAuthenticatorFieldEncodedLen_eq_proto (tag : BitVec 32)
    (opt : Option ProtoAuthenticator) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeOptMessage ProtoAuthenticator.encodeRaw tag opt).length =
      optAuthenticatorFieldEncodedLen opt := by
  rw [encodeOptMessage_length ProtoAuthenticator.encodeRaw tag opt htag]
  cases opt with
  | none => rfl
  | some a =>
    have ha : (ProtoAuthenticator.encodeRaw a).length = authenticatorPBEncodedLen a :=
      authenticatorPBEncodedLen_eq_proto a
    simp [optAuthenticatorFieldEncodedLen, ha]

theorem polyEncoder_encodedLen_eq (m : PolynomialEncoder) :
    PolynomialEncoder.encodedLen m =
      u32VarintFieldEncodedLen m.idx +
        repeatedBytesFieldEncodedLen m.pts +
        repeatedBytesFieldEncodedLen m.polys := by
  unfold PolynomialEncoder.encodedLen PolynomialEncoder.encodeRaw
  simp only [List.length_append,
    u32VarintFieldEncodedLen_eq_proto 1#32 m.idx ⟨by decide, by decide⟩,
    repeatedBytesFieldEncodedLen_eq_proto 2#32 m.pts ⟨by decide, by decide⟩,
    repeatedBytesFieldEncodedLen_eq_proto 3#32 m.polys ⟨by decide, by decide⟩]

theorem polyDecoder_encodedLen_eq (m : PolynomialDecoder) :
    PolynomialDecoder.encodedLen m =
      u32VarintFieldEncodedLen m.ptsNeeded +
        u32VarintFieldEncodedLen m.polys +
        repeatedBytesFieldEncodedLen m.pts +
        boolFieldEncodedLen m.isComplete := by
  unfold PolynomialDecoder.encodedLen PolynomialDecoder.encodeRaw
  simp only [List.length_append,
    u32VarintFieldEncodedLen_eq_proto 1#32 m.ptsNeeded ⟨by decide, by decide⟩,
    u32VarintFieldEncodedLen_eq_proto 2#32 m.polys ⟨by decide, by decide⟩,
    repeatedBytesFieldEncodedLen_eq_proto 3#32 m.pts ⟨by decide, by decide⟩,
    boolFieldEncodedLen_eq_proto 4#32 m.isComplete ⟨by decide, by decide⟩]

end LibsignalBinary.Proofs.Spqr.ProtoVarintBase

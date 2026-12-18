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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `pqrpb` & `States` Drop-Glue Placement & Reclamation Helpers (`ProtoDropBase`)

Shared atom abbreviations, veneer-absence placement bundle, persistent `.text`/`.rodata` context,
`dropGlueSliceEpochPbSpec`, fixed-budget `AbiCallOk` adapters, and deallocation-ready slot/slice
reclamation lemmas for `ProtoDropPb`, `ProtoDropStates`, and `ProtoDrop`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDropBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved Dfrac
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit Reaches
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left pers_dup
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  bupd_intro bupd_mono bupd_frame_l bupd_sepConj
  ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtom CodeAtomLoaded ObjDataAtom RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (Poly Point SortedSetPt ChainEpochPB)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn
  gf16ListLeBytes ptListLeBytes
  PolyOwn PointOwn SortedSetPtOwn
  PolySliceOwn PointSliceOwn SortedSetSliceOwn
  ChainEpochPBSliceOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Generated.Spqr (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueAINtCs1dPkQXKE7Y9_10sorted_vec9SortedSetNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtEj10_EB1kAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderEBGAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueSNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5chain5EpochEBJAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5ChainEEB12Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17Ct1SentEkReceivedEBKAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked10HeaderSentEBKAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked11Ct1ReceivedEBKAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked14HeaderReceivedEBKAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked16NoHeaderReceivedEBKAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked17EkSentCt1ReceivedEBKAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state10InnerStateEEB14Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateEBGAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek6EkSentEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ct10Ct2SampledEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ct20EkReceivedCt1SampledEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek10HeaderSentEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek11Ct1ReceivedEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek17EkSentCt1ReceivedEBIAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states6StatesEBIAtom
  spqr_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state10InnerStateEEB14Atom
  spqr_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states6StatesEBIAtom
)

/-! ## 1. Atom Abbreviations, Placement, & Persistent `.text`/`.rodata` Bundle -/

abbrev dropGlueSortedSet16Atom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueAINtCs1dPkQXKE7Y9_10sorted_vec9SortedSetNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtEj10_EB1kAtom
abbrev dropGluePoly16Atom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtom
abbrev dropGluePolyEncoderAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderEBGAtom
abbrev dropGlueProtoPolyEncoderAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtom
abbrev dropGlueSliceEpochPbAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueSNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5chain5EpochEBJAtom
abbrev dropGlueOptChainPbAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5ChainEEB12Atom
abbrev dropGluePbUnchunkedCt1SentEkReceivedAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17Ct1SentEkReceivedEBKAtom
abbrev dropGluePbChunkedHeaderSentAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked10HeaderSentEBKAtom
abbrev dropGluePbChunkedCt1ReceivedAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked11Ct1ReceivedEBKAtom
abbrev dropGluePbChunkedHeaderReceivedAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked14HeaderReceivedEBKAtom
abbrev dropGluePbChunkedNoHeaderReceivedAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked16NoHeaderReceivedEBKAtom
abbrev dropGluePbChunkedEkSentCt1ReceivedAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state7chunked17EkSentCt1ReceivedEBKAtom
abbrev dropGluePbInnerStateAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state10InnerStateEEB14Atom
#derive_code_word_tree dropGluePbInnerStateAtom
abbrev dropGluePqRatchetStatePbAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateEBGAtom
abbrev dropGlueUnchunkedCt1SentAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentEBIAtom
abbrev dropGlueUnchunkedEkSentAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek6EkSentEBIAtom
abbrev dropGlueChunkedCt2SampledAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ct10Ct2SampledEBIAtom
abbrev dropGlueChunkedEkReceivedCt1SampledAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ct20EkReceivedCt1SampledEBIAtom
abbrev dropGlueChunkedHeaderSentAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek10HeaderSentEBIAtom
abbrev dropGlueChunkedCt1ReceivedAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek11Ct1ReceivedEBIAtom
abbrev dropGlueChunkedEkSentCt1ReceivedAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ek17EkSentCt1ReceivedEBIAtom
abbrev dropGlueStatesAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states6StatesEBIAtom
abbrev dropGluePbInnerStateJtAtom := spqr_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state10InnerStateEEB14Atom
abbrev dropGlueStatesJtAtom := spqr_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states6StatesEBIAtom

/-- Veneer-absence invariants across all 22 `pqrpb` and `States` `drop_glue` code atoms. -/
structure ProtoDropPlacement (pl : LinkPlacement) : Prop where
  ven_sorted16 : ∀ off ∈ [0x24, 0x3c, 0x54, 0x6c, 0x84, 0x9c, 0xb4, 0xcc,
      0xe4, 0xfc, 0x114, 0x12c, 0x144, 0x15c, 0x174, 0x194],
    pl.veneerAt dropGlueSortedSet16Atom.id off = none := by decide
  ven_poly16 : ∀ off ∈ [0x24, 0x3c, 0x54, 0x6c, 0x84, 0x9c, 0xb4, 0xcc,
      0xe4, 0xfc, 0x114, 0x12c, 0x144, 0x15c, 0x174, 0x194],
    pl.veneerAt dropGluePoly16Atom.id off = none := by decide
  ven_poly_enc : pl.veneerAt dropGluePolyEncoderAtom.id 0x04 = none := by decide
  ven_proto_enc : ∀ off ∈ [0x40, 0x60, 0x90, 0xbc],
    pl.veneerAt dropGlueProtoPolyEncoderAtom.id off = none := by decide
  ven_slice_epb : ∀ off ∈ [0x40, 0x54, 0x70, 0x84],
    pl.veneerAt dropGlueSliceEpochPbAtom.id off = none := by decide
  ven_opt_chain_pb : ∀ off ∈ [0x28, 0x40, 0x60],
    pl.veneerAt dropGlueOptChainPbAtom.id off = none := by decide
  ven_pb_uc_ct1_ek : ∀ off ∈ [0x28, 0x3c, 0x50, 0x64, 0x80],
    pl.veneerAt dropGluePbUnchunkedCt1SentEkReceivedAtom.id off = none := by decide
  ven_pb_ch_hdr_sent : ∀ off ∈ [0x38, 0x4c, 0x60, 0x74, 0xb0, 0xd8],
    pl.veneerAt dropGluePbChunkedHeaderSentAtom.id off = none := by decide
  ven_pb_ch_ct1_recv : ∀ off ∈ [0x34, 0x48, 0x5c, 0x70, 0x8c],
    pl.veneerAt dropGluePbChunkedCt1ReceivedAtom.id off = none := by decide
  ven_pb_ch_hdr_recv : ∀ off ∈ [0x38, 0x4c, 0x60, 0x9c, 0xc4],
    pl.veneerAt dropGluePbChunkedHeaderReceivedAtom.id off = none := by decide
  ven_pb_ch_no_hdr : ∀ off ∈ [0x34, 0x48, 0x84, 0xac],
    pl.veneerAt dropGluePbChunkedNoHeaderReceivedAtom.id off = none := by decide
  ven_pb_ch_ek_ct1 : ∀ off ∈ [0x38, 0x4c, 0x60, 0x74, 0xb0, 0xd8],
    pl.veneerAt dropGluePbChunkedEkSentCt1ReceivedAtom.id off = none := by decide
  ven_pb_inner : ∀ off ∈ [0x6c, 0x80, 0x9c, 0xdc, 0x10c, 0x130, 0x144, 0x154,
      0x174, 0x1b4, 0x1dc, 0x1f0, 0x204, 0x230, 0x250, 0x274, 0x290, 0x2b0],
    pl.veneerAt dropGluePbInnerStateAtom.id off = none := by decide
  ven_pb_pq_state : ∀ off ∈ [0x28, 0x40, 0x58, 0x6c, 0x9c],
    pl.veneerAt dropGluePqRatchetStatePbAtom.id off = none := by decide
  ven_uc_ct1_sent : ∀ off ∈ [0x20, 0x34, 0x48, 0x5c, 0x78],
    pl.veneerAt dropGlueUnchunkedCt1SentAtom.id off = none := by decide
  ven_uc_ek_sent : ∀ off ∈ [0x20, 0x34, 0x50],
    pl.veneerAt dropGlueUnchunkedEkSentAtom.id off = none := by decide
  ven_ch_ct2_samp : ∀ off ∈ [0x20, 0x34, 0x44],
    pl.veneerAt dropGlueChunkedCt2SampledAtom.id off = none := by decide
  ven_ch_ek_ct1_samp : ∀ off ∈ [0x20, 0x34, 0x48, 0x5c, 0x70, 0x80],
    pl.veneerAt dropGlueChunkedEkReceivedCt1SampledAtom.id off = none := by decide
  ven_ch_hdr_sent : ∀ off ∈ [0x20, 0x34, 0x48, 0x50, 0x60],
    pl.veneerAt dropGlueChunkedHeaderSentAtom.id off = none := by decide
  ven_ch_ct1_recv : ∀ off ∈ [0x20, 0x34, 0x48, 0x5c, 0x6c],
    pl.veneerAt dropGlueChunkedCt1ReceivedAtom.id off = none := by decide
  ven_ch_ek_ct1 : ∀ off ∈ [0x20, 0x34, 0x48, 0x5c, 0x6c],
    pl.veneerAt dropGlueChunkedEkSentCt1ReceivedAtom.id off = none := by decide
  ven_states : ∀ off ∈ [0x50, 0x60, 0x68, 0x78, 0x8c, 0xa8, 0xb8, 0xc0, 0xc8,
      0xd8, 0xec, 0x100, 0x110, 0x124, 0x138, 0x14c, 0x15c, 0x170, 0x184, 0x194, 0x1a4],
    pl.veneerAt dropGlueStatesAtom.id off = none := by decide

/-- Persistent `.text` and `.rodata` bundle for all 22 `pqrpb` and `States` `drop_glue` atoms. -/
@[expose] def ProtoDropCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded dropGlueSortedSet16Atom pl ∗ CodeAtomLoaded dropGluePoly16Atom pl ∗
  CodeAtomLoaded dropGluePolyEncoderAtom pl ∗ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl ∗
  CodeAtomLoaded dropGlueSliceEpochPbAtom pl ∗ CodeAtomLoaded dropGlueOptChainPbAtom pl ∗
  CodeAtomLoaded dropGluePbUnchunkedCt1SentEkReceivedAtom pl ∗
  CodeAtomLoaded dropGluePbChunkedHeaderSentAtom pl ∗
  CodeAtomLoaded dropGluePbChunkedCt1ReceivedAtom pl ∗
  CodeAtomLoaded dropGluePbChunkedHeaderReceivedAtom pl ∗
  CodeAtomLoaded dropGluePbChunkedNoHeaderReceivedAtom pl ∗
  CodeAtomLoaded dropGluePbChunkedEkSentCt1ReceivedAtom pl ∗
  CodeAtomLoaded dropGluePbInnerStateAtom pl ∗ CodeAtomLoaded dropGluePqRatchetStatePbAtom pl ∗
  CodeAtomLoaded dropGlueUnchunkedCt1SentAtom pl ∗ CodeAtomLoaded dropGlueUnchunkedEkSentAtom pl ∗
  CodeAtomLoaded dropGlueChunkedCt2SampledAtom pl ∗
  CodeAtomLoaded dropGlueChunkedEkReceivedCt1SampledAtom pl ∗
  CodeAtomLoaded dropGlueChunkedHeaderSentAtom pl ∗
  CodeAtomLoaded dropGlueChunkedCt1ReceivedAtom pl ∗
  CodeAtomLoaded dropGlueChunkedEkSentCt1ReceivedAtom pl ∗
  CodeAtomLoaded dropGlueStatesAtom pl ∗
  RODataAtomLoaded dropGluePbInnerStateJtAtom pl ∗ RODataAtomLoaded dropGlueStatesJtAtom pl

instance instSepPersistentProtoDropCodeCtx (pl : LinkPlacement) :
    SepPersistent (ProtoDropCodeCtx pl) := by unfold ProtoDropCodeCtx; infer_instance

/-! ## 2. Slice `drop_glue` `AbiSpec` & Fixed-Budget Consequence Adapters -/

/-- `AbiSpec` for `core::ptr::drop_glue<&mut [pqrpb::chain::Epoch]>(basePtr @ x0, len @ x1)`. -/
@[expose] def dropGlueSliceEpochPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpochPB)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ rb.x1 = BitVec.ofNat 64 es.length ∧
      es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
    ChainEpochPBSliceOwn block basePtr .full es ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter : Nat,
      ⌜physAvail ≤ physAfter⌝ ∗ ptsToUninit basePtr (es.length * 112) ∗ heap physAfter slotsAvail

#derive_abi_frames dropGlueSliceEpochPbSpec

@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

#derive_abi_frames freeBlockNoRefundSpec

theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req physAvail slotsAvail deallocSN : Nat)
    (hdealloc : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p r pa sa deallocSN)) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req physAvail slotsAvail deallocSN) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail deallocSN)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (hdealloc ptr req physAvail slotsAvail)
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

@[expose] def dropGlueFixedSpec (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := (dropGlueSpec heap ptr size ownPred physAvail slotsAvail stackNeed).pre
  post := fun _ _ => ptsToUninit ptr size ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueFixedSpec

theorem dropGlue_of_fixed {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp}
    {ptr : BitVec 64} {size : Nat} {ownPred : SepProp} {pa sa sn : Nat}
    (hok : AbiCallOk onExit entry ctx (dropGlueFixedSpec heap ptr size ownPred pa sa sn)) :
    AbiCallOk onExit entry ctx (dropGlueSpec heap ptr size ownPred pa sa sn) := by
  refine AbiCallOk.conseq (spec := dropGlueFixedSpec heap ptr size ownPred pa sa sn)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hok
  dsimp only [dropGlueFixedSpec, dropGlueSpec]
  exact Entails.trans (pure_sepConj_intro_left (Nat.le_refl pa) Entails.rfl)
    (sepExists_intro (fun physAfter => ⌜pa ≤ physAfter⌝ ∗ ptsToUninit ptr size ∗ heap physAfter sa) pa)

theorem fixed_of_dropGlue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entry : BitVec 64} {ctx : SepProp} (m : MallocngIface onExit pl)
    {ptr : BitVec 64} {size : Nat} {ownPred : SepProp} {pa sa sn : Nat}
    (hok : AbiCallOk onExit entry ctx (dropGlueSpec m.Heap ptr size ownPred pa sa sn)) :
    AbiCallOk onExit entry ctx (dropGlueFixedSpec m.Heap ptr size ownPred pa sa sn) := by
  refine AbiCallOk.conseq (spec := dropGlueSpec m.Heap ptr size ownPred pa sa sn)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hok
  apply sepExists_elim; intro physAfter; apply pure_sepConj_elim_left; intro hle
  exact sepConj_mono_right _ (m.Heap_mono hle (Nat.le_refl _))

@[expose] def dropGlueSliceEpochPbFixedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpochPB)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := (dropGlueSliceEpochPbSpec heap block basePtr es physAvail slotsAvail stackNeed).pre
  post := fun _ _ => ptsToUninit basePtr (es.length * 112) ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueSliceEpochPbFixedSpec

theorem sliceEpochPb_of_fixed {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {basePtr : BitVec 64} {es : List ChainEpochPB} {pa sa sn : Nat}
    (hok : AbiCallOk onExit entry ctx
      (dropGlueSliceEpochPbFixedSpec heap block basePtr es pa sa sn)) :
    AbiCallOk onExit entry ctx (dropGlueSliceEpochPbSpec heap block basePtr es pa sa sn) := by
  refine AbiCallOk.conseq (spec := dropGlueSliceEpochPbFixedSpec heap block basePtr es pa sa sn)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hok
  dsimp only [dropGlueSliceEpochPbFixedSpec, dropGlueSliceEpochPbSpec]
  exact Entails.trans (pure_sepConj_intro_left (Nat.le_refl pa) Entails.rfl)
    (sepExists_intro
      (fun physAfter => ⌜pa ≤ physAfter⌝ ∗ ptsToUninit basePtr (es.length * 112) ∗ heap physAfter sa)
      pa)

theorem fixed_of_sliceEpochPb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entry : BitVec 64} {ctx : SepProp} (m : MallocngIface onExit pl)
    {basePtr : BitVec 64} {es : List ChainEpochPB} {pa sa sn : Nat}
    (hok : AbiCallOk onExit entry ctx
      (dropGlueSliceEpochPbSpec m.Heap m.Block basePtr es pa sa sn)) :
    AbiCallOk onExit entry ctx
      (dropGlueSliceEpochPbFixedSpec m.Heap m.Block basePtr es pa sa sn) := by
  refine AbiCallOk.conseq (spec := dropGlueSliceEpochPbSpec m.Heap m.Block basePtr es pa sa sn)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hok
  apply sepExists_elim; intro physAfter; apply pure_sepConj_elim_left; intro hle
  exact sepConj_mono_right _ (m.Heap_mono hle (Nat.le_refl _))

/-! ## 3. Deallocation-Ready Slot/Slice & Reclamation Helpers -/

theorem reclaim_flatVec_buf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bufPtr : BitVec 64} {elemBytes : List (BitVec 8)}
    {cap len elemSize : Nat} (helem : elemBytes.length = len * elemSize)
    (hle : len ≤ cap) (hbnd : cap * elemSize < 2 ^ 63) :
    (ptsTo bufPtr .full elemBytes ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (len * elemSize)) ((cap - len) * elemSize) ∗
        m.Block bufPtr (cap * elemSize))) ⊢
      |==> (ptsToUninit bufPtr (cap * elemSize) ∗ m.Block bufPtr (cap * elemSize)) := by
  have hrec := m.reclaim_vec_prefix (ptr := bufPtr) (bs := elemBytes) (req := cap * elemSize)
    (by rw [helem]; exact Nat.mul_le_mul_right elemSize hle) (by omega)
  rw [helem, ← Nat.sub_mul] at hrec; simpa [sepConj_assoc] using hrec

theorem reclaim_byteVec_buf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    {cap : Nat} (hle : bs.length ≤ cap) (hbnd : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        m.Block bufPtr cap)) ⊢
      |==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) := by
  simpa [sepConj_assoc] using
    m.reclaim_vec_prefix (ptr := bufPtr) (bs := bs) (req := cap) hle (by omega)

@[expose] def FlatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (basePtr : BitVec 64) : List (List (BitVec 8)) → SepProp
  | [] => emp
  | bs :: rest =>
    SpqrFlatVecOwn block elemSize elemAlign basePtr .full bs ∗
    FlatVecSliceOwn block elemSize elemAlign (basePtr + 24#64) rest

theorem polySliceOwn_eq_flatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (polys : List Poly) :
    PolySliceOwn block basePtr .full polys =
      FlatVecSliceOwn block 2 2 basePtr (polys.map fun p => gf16ListLeBytes p.coefficients) := by
  induction polys generalizing basePtr with
  | nil => rfl
  | cons _ _ ih => simp only [PolySliceOwn, List.map_cons, FlatVecSliceOwn, PolyOwn, ih]

theorem pointSliceOwn_eq_flatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (pts : List Point) :
    PointSliceOwn block basePtr .full pts =
      FlatVecSliceOwn block 2 2 basePtr (pts.map fun p => gf16ListLeBytes p.value) := by
  induction pts generalizing basePtr with
  | nil => rfl
  | cons _ _ ih => simp only [PointSliceOwn, List.map_cons, FlatVecSliceOwn, PointOwn, ih]

theorem sortedSetSliceOwn_eq_flatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (sets : List SortedSetPt) :
    SortedSetSliceOwn block basePtr .full sets =
      FlatVecSliceOwn block 4 2 basePtr (sets.map fun s => ptListLeBytes s.vec) := by
  induction sets generalizing basePtr with
  | nil => rfl
  | cons _ _ ih => simp only [SortedSetSliceOwn, List.map_cons, FlatVecSliceOwn, SortedSetPtOwn, ih]

@[expose] def DropSlotReady (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (slotPtr : BitVec 64) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ lenWord : BitVec 64,
    ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
    ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
    ptsToU64 (slotPtr + 16#64) .full lenWord ∗
    (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize))

@[expose] def DropSliceReady (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (basePtr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | n + 1 => DropSlotReady block elemSize basePtr ∗ DropSliceReady block elemSize (basePtr + 24#64) n

theorem flatVecOwn_to_dropSlotReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {elemSize elemAlign : Nat} {hdrPtr : BitVec 64}
    {bs : List (BitVec 8)} :
    SpqrFlatVecOwn m.Block elemSize elemAlign hdrPtr .full bs ⊢
      |==> DropSlotReady m.Block elemSize hdrPtr := by
  unfold SpqrFlatVecOwn DropSlotReady
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hhdr, helem, hle, hcap63, hreq63, hne, _, _⟩
  by_cases hcap0 : cap = 0
  · subst hcap0; simp only [↓reduceIte]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 (bs.length / elemSize)))
    simp only [↓reduceIte]; exact pure_sepConj_intro_left ⟨hhdr, hcap63, hreq63, hne⟩ Entails.rfl
  · simp only [hcap0, ↓reduceIte]
    have hrec := reclaim_flatVec_buf (bufPtr := bufPtr) m helem hle hreq63
    let hdr := ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 (bs.length / elemSize))
    refine Entails.trans (by dsimp only [hdr]; sep_perm)
      (Entails.trans (Entails.trans (sepConj_mono_right hdr hrec) (bupd_frame_l hdr _)) (bupd_mono ?_))
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 (bs.length / elemSize)))
    simp only [hcap0, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨hhdr, hcap63, hreq63, hne⟩ (by dsimp only [hdr]; sep_perm)

theorem flatVecSliceOwn_to_dropSliceReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {elemSize elemAlign : Nat} :
    ∀ (basePtr : BitVec 64) (bss : List (List (BitVec 8))),
      FlatVecSliceOwn m.Block elemSize elemAlign basePtr bss ⊢
        |==> DropSliceReady m.Block elemSize basePtr bss.length
  | _, [] => by simp only [FlatVecSliceOwn, List.length_nil, DropSliceReady]; exact bupd_intro _
  | basePtr, _ :: rest => by
    simp only [FlatVecSliceOwn, List.length_cons, DropSliceReady]
    exact Entails.trans (sepConj_mono_left _ (flatVecOwn_to_dropSlotReady m))
      (Entails.trans (sepConj_mono_right _ (flatVecSliceOwn_to_dropSliceReady m (basePtr + 24#64) rest))
        (bupd_sepConj _ _))

theorem byteVecOwn_to_dropSlotReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {hdrPtr : BitVec 64} {bs : List (BitVec 8)} :
    SpqrByteVecOwn m.Block hdrPtr .full bs ⊢ |==> DropSlotReady m.Block 1 hdrPtr := by
  unfold SpqrByteVecOwn DropSlotReady
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hhdr, hle, hcap63, hne, _⟩
  by_cases hcap0 : cap = 0
  · subst hcap0; simp only [↓reduceIte]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 bs.length))
    simp only [↓reduceIte, Nat.zero_mul]
    exact pure_sepConj_intro_left ⟨hhdr, hcap63, hcap63, hne⟩ Entails.rfl
  · simp only [hcap0, ↓reduceIte]
    have hrec := reclaim_byteVec_buf (bufPtr := bufPtr) m hle hcap63
    let hdr := ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length)
    refine Entails.trans (by dsimp only [hdr]; sep_perm)
      (Entails.trans (Entails.trans (sepConj_mono_right hdr hrec) (bupd_frame_l hdr _)) (bupd_mono ?_))
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 bs.length))
    simp only [hcap0, ↓reduceIte, Nat.mul_one]
    exact pure_sepConj_intro_left ⟨hhdr, hcap63, hcap63, hne⟩ (by dsimp only [hdr]; sep_perm)

theorem byteVecSliceOwn_to_dropSliceReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    ∀ (basePtr : BitVec 64) (vecs : List (List (BitVec 8))),
      SpqrByteVecSliceOwn m.Block basePtr .full vecs ⊢
        |==> DropSliceReady m.Block 1 basePtr vecs.length
  | _, [] => by simp only [SpqrByteVecSliceOwn, List.length_nil, DropSliceReady]; exact bupd_intro _
  | basePtr, _ :: rest => by
    simp only [SpqrByteVecSliceOwn, List.length_cons, DropSliceReady]
    exact Entails.trans (sepConj_mono_left _ (byteVecOwn_to_dropSlotReady m))
      (Entails.trans (sepConj_mono_right _ (byteVecSliceOwn_to_dropSliceReady m (basePtr + 24#64) rest))
        (bupd_sepConj _ _))

theorem hdr24_to_uninit (ptr w0 w1 w2 : BitVec 64) :
    (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 16#64) .full w2) ⊢
      |==> ptsToUninit ptr 24 := by
  have hu0 := ptsTo_uninit_of_full ptr (leBytes64 w0)
  have hu1 := ptsTo_uninit_of_full (ptr + 8#64) (leBytes64 w1)
  have hu2 := ptsTo_uninit_of_full (ptr + 16#64) (leBytes64 w2)
  refine Entails.trans
    (Entails.trans (sepConj_mono_left _ hu0)
      (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu1)
        (Entails.trans (sepConj_mono_right _ hu2) (bupd_sepConj _ _)))) (bupd_sepConj _ _)))
    (bupd_mono ?_)
  have ha16 : ptr + 16#64 = (ptr + 8#64) + BitVec.ofNat 64 8 := by rw [BitVec.add_assoc]; rfl
  have ha8 : ptr + 8#64 = ptr + BitVec.ofNat 64 8 := rfl
  change (ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 8 ∗ ptsToUninit (ptr + 16#64) 8) ⊢
    ptsToUninit ptr 24
  rw [ha16, ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
    ha8, ← ptsToUninit_add (by decide : 8 + (8 + 8) ≤ 2 ^ 64)]
  exact Entails.rfl

theorem merge_slot_uninit (basePtr slotPtr w0 w1 w2 : BitVec 64) (off nextOff : Nat)
    (hslot : slotPtr = basePtr + BitVec.ofNat 64 off)
    (hnext : off + 24 = nextOff) (hbnd : basePtr.toNat + nextOff ≤ 2 ^ 64) :
    (ptsToUninit basePtr off ∗ ptsToU64 slotPtr .full w0 ∗
      ptsToU64 (slotPtr + 8#64) .full w1 ∗ ptsToU64 (slotPtr + 16#64) .full w2) ⊢
      |==> ptsToUninit basePtr nextOff := by
  subst hnext hslot
  refine Entails.trans (by sep_perm)
    (Entails.trans
      (Entails.trans
        (sepConj_mono_right (ptsToUninit basePtr off)
          (hdr24_to_uninit (basePtr + BitVec.ofNat 64 off) w0 w1 w2))
        (bupd_frame_l (ptsToUninit basePtr off) _))
      (bupd_mono ?_))
  rw [← ptsToUninit_add (by omega : off + 24 ≤ 2 ^ 64)]; exact Entails.rfl

theorem pair_u32_pad4_to_uninit8 (ptr : BitVec 64) (w : BitVec 32)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU32 ptr .full w ∗ ptsTo (ptr + 4#64) .full pad) ⊢ |==> ptsToUninit ptr 8 := by
  have hu0 : ptsToU32 ptr .full w ⊢ |==> ptsToUninit ptr 4 := ptsTo_uninit_of_full ptr (leBytes32 w)
  have hu1 : ptsTo (ptr + 4#64) .full pad ⊢ |==> ptsToUninit (ptr + 4#64) 4 := by
    simpa [hpad] using ptsTo_uninit_of_full (ptr + 4#64) pad
  refine Entails.trans
    (Entails.trans (sepConj_mono_left _ hu0)
      (Entails.trans (sepConj_mono_right _ hu1) (bupd_sepConj _ _))) (bupd_mono ?_)
  have ha4 : ptr + 4#64 = ptr + BitVec.ofNat 64 4 := rfl
  rw [ha4, ← ptsToUninit_add (by decide : 4 + 4 ≤ 2 ^ 64)]; exact Entails.rfl

theorem u64_tail_to_uninit (ptr w : BitVec 64) (tail : List (BitVec 8)) (sz : Nat)
    (htail : 8 + tail.length = sz) (hsz : sz ≤ 2 ^ 64 := by omega) :
    (ptsToU64 ptr .full w ∗ ptsTo (ptr + 8#64) .full tail) ⊢ |==> ptsToUninit ptr sz := by
  subst htail
  have hu0 : ptsToU64 ptr .full w ⊢ |==> ptsToUninit ptr 8 := ptsTo_uninit_of_full ptr (leBytes64 w)
  have hu1 := ptsTo_uninit_of_full (ptr + 8#64) tail
  refine Entails.trans
    (Entails.trans (sepConj_mono_left _ hu0)
      (Entails.trans (sepConj_mono_right _ hu1) (bupd_sepConj _ _))) (bupd_mono ?_)
  have ha8 : ptr + 8#64 = ptr + BitVec.ofNat 64 8 := rfl
  rw [ha8, ← ptsToUninit_add hsz]; exact Entails.rfl

theorem decoder_tail16_to_uninit (ptr : BitVec 64) (w : BitVec 64) (b : BitVec 8)
    (pad : List (BitVec 8)) (hpad : pad.length = 7) :
    (ptsToU64 ptr .full w ∗ ptsToU8 (ptr + 8#64) .full b ∗ ptsTo (ptr + 9#64) .full pad) ⊢
      |==> ptsToUninit ptr 16 := by
  have hu0 : ptsToU64 ptr .full w ⊢ |==> ptsToUninit ptr 8 := ptsTo_uninit_of_full ptr (leBytes64 w)
  have hu1 : ptsToU8 (ptr + 8#64) .full b ⊢ |==> ptsToUninit (ptr + 8#64) 1 :=
    ptsTo_uninit_of_full (ptr + 8#64) [b]
  have hu2 : ptsTo (ptr + 9#64) .full pad ⊢ |==> ptsToUninit (ptr + 9#64) 7 := by
    simpa [hpad] using ptsTo_uninit_of_full (ptr + 9#64) pad
  refine Entails.trans
    (Entails.trans (sepConj_mono_left _ hu0)
      (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu1)
        (Entails.trans (sepConj_mono_right _ hu2) (bupd_sepConj _ _)))) (bupd_sepConj _ _)))
    (bupd_mono ?_)
  have ha9 : ptr + 9#64 = (ptr + 8#64) + BitVec.ofNat 64 1 := by rw [BitVec.add_assoc]; rfl
  have ha8 : ptr + 8#64 = ptr + BitVec.ofNat 64 8 := rfl
  rw [ha9, ← ptsToUninit_add (by decide : 1 + 7 ≤ 2 ^ 64),
    ha8, ← ptsToUninit_add (by decide : 8 + (1 + 7) ≤ 2 ^ 64)]
  exact Entails.rfl

theorem reaches_bupd_after {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hreach : Reaches onExit pc Q post) (hbupd : P ⊢ |==> Q) : Reaches onExit pc P post :=
  Reaches.bupd_left hbupd hreach

theorem unpack_dropSlotReady {onExit : ProcessOutcome → Prop} {pc slotPtr : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {A R : SepProp}
    {post : BitVec 64 → SepProp}
    (hk : ∀ (cap : Nat) (bufPtr lenWord : BitVec 64),
      slotPtr.toNat + 24 ≤ 2 ^ 64 → cap < 2 ^ 63 → cap * elemSize < 2 ^ 63 → bufPtr ≠ 0#64 →
      Reaches onExit pc
        (A ∗ (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
          ptsToU64 (slotPtr + 16#64) .full lenWord) ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize)) ∗
          R) post) :
    Reaches onExit pc (A ∗ DropSlotReady block elemSize slotPtr ∗ R) post := by
  refine Reaches.mono_pre (P' := DropSlotReady block elemSize slotPtr ∗ (A ∗ R)) (by sep_perm) ?_
  unfold DropSlotReady
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun lenWord => ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left fun ⟨h24, hc, hr, hne⟩ =>
    Reaches.mono_pre (by sep_perm) (hk cap bufPtr lenWord h24 hc hr hne)

theorem unpack_dropSlotReady5 {onExit : ProcessOutcome → Prop} {pc slotPtr : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {elemSize rem : Nat}
    {A1 A2 A3 A4 R : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (cap : Nat) (bufPtr lenWord : BitVec 64),
      slotPtr.toNat + 24 ≤ 2 ^ 64 → cap < 2 ^ 63 → cap * elemSize < 2 ^ 63 → bufPtr ≠ 0#64 →
      Reaches onExit pc
        (A1 ∗ A2 ∗ A3 ∗ A4 ∗
          ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
          ptsToU64 (slotPtr + 16#64) .full lenWord ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize)) ∗
          DropSliceReady block elemSize (slotPtr + 24#64) rem ∗ R) post) :
    Reaches onExit pc
      (A1 ∗ A2 ∗ A3 ∗ A4 ∗ DropSliceReady block elemSize slotPtr (rem + 1) ∗ R) post := by
  dsimp only [DropSliceReady]
  refine Reaches.mono_pre
    (P' := (A1 ∗ A2 ∗ A3 ∗ A4) ∗ DropSlotReady block elemSize slotPtr ∗
      (DropSliceReady block elemSize (slotPtr + 24#64) rem ∗ R)) (by sep_perm) ?_
  refine unpack_dropSlotReady fun cap bufPtr lenWord h24 hc hr hne => ?_
  exact Reaches.mono_pre (by sep_perm) (hk cap bufPtr lenWord h24 hc hr hne)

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

/-! ## 4. BitVec Shift, Niche, & Callee-Saved Helpers -/

theorem cap_ofNat64_eq_zero_iff {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == 0#64) = true ↔ cap = 0 := by
  rw [beq_iff_eq]; constructor
  · intro h; have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at ht; exact ht
  · rintro rfl; rfl

theorem ofNat64_add_k_ne_zero {n k : Nat} (hn : n < 2 ^ 63) (hk : 1 ≤ k) (hk3 : k ≤ 3) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 k == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq
  have ht := congrArg BitVec.toNat heq
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h0,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n + k < 2 ^ 64)] at ht; omega

theorem callee_saved_regs_eq {rb rb' : MachineRegs} (h : CalleeSavedPreserved rb rb') :
    { rb' with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
               x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
               x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } = rb' := by
  cases rb'; cases h; simp_all

theorem cs_trans {a b c : MachineRegs}
    (h1 : CalleeSavedPreserved a b) (h2 : CalleeSavedPreserved b c) :
    CalleeSavedPreserved a c := by
  cases h1; cases h2; constructor <;> simp_all

theorem lsl1_cap_toNat {cap : Nat} (hreq : cap * 2 < 2 ^ 63) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide False) = true then BitVec.ofNat 64 cap >>> 63
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM && decide False) = true then
       (BitVec.ofNat 64 cap).sshiftRight 63
     else (BitVec.ofNat 64 cap <<< 1) &&& 0xfffffffffffffffe#64).toNat = cap * 2 := by
  change ((BitVec.ofNat 64 cap <<< 1) &&& 0xfffffffffffffffe#64).toNat = cap * 2
  have hand : ∀ x : BitVec 64, ((x <<< 1) &&& 0xfffffffffffffffe#64) = (x <<< 1) := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases hk0 : k = 0
    · subst hk0; rfl
    · have hall : ∀ i : Fin 64, i.val ≠ 0 → (0xfffffffffffffffe#64).getLsbD i.val = true := by decide
      rw [hall ⟨k, hk⟩ hk0, Bool.and_true]
  rw [hand, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cap * 2 ^ 1 < 2 ^ 64)]
  omega

theorem lsl2_cap_toNat {cap : Nat} (hreq : cap * 4 < 2 ^ 63) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide False) = true then BitVec.ofNat 64 cap >>> 62
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM && decide False) = true then
       (BitVec.ofNat 64 cap).sshiftRight 62
     else (BitVec.ofNat 64 cap <<< 2) &&& 0xfffffffffffffffc#64).toNat = cap * 4 := by
  change ((BitVec.ofNat 64 cap <<< 2) &&& 0xfffffffffffffffc#64).toNat = cap * 4
  have hand : ∀ x : BitVec 64, ((x <<< 2) &&& 0xfffffffffffffffc#64) = (x <<< 2) := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases hk2 : k = 0 ∨ k = 1
    · rcases hk2 with rfl | rfl <;> rfl
    · have hall : ∀ i : Fin 64, ¬ (i.val = 0 ∨ i.val = 1) →
          (0xfffffffffffffffc#64).getLsbD i.val = true := by decide
      rw [hall ⟨k, hk⟩ hk2, Bool.and_true]
  rw [hand, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cap * 2 ^ 2 < 2 ^ 64)]
  omega

theorem mul24_cap_toNat {cap : Nat} (hreq : cap * 24 < 2 ^ 63) :
    (let x8_3 := BitVec.ofNat 64 cap +
        (if (ShiftType.LSL == ShiftType.LSL) = true then BitVec.ofNat 64 cap <<< 1
         else if (ShiftType.LSL == ShiftType.LSR) = true then BitVec.ofNat 64 cap >>> 1
         else if (ShiftType.LSL == ShiftType.ASR) = true then (BitVec.ofNat 64 cap).sshiftRight 1
         else (BitVec.ofNat 64 cap).rotateRight 1)
     if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide False) = true then x8_3 >>> 61
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM && decide False) = true then x8_3.sshiftRight 61
     else (x8_3 <<< 3) &&& 0xfffffffffffffff8#64).toNat = cap * 24 := by
  change (((BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3) &&&
    0xfffffffffffffff8#64).toNat = cap * 24
  have hand : ∀ x : BitVec 64, ((x <<< 3) &&& 0xfffffffffffffff8#64) = (x <<< 3) := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases hk3 : k = 0 ∨ k = 1 ∨ k = 2
    · rcases hk3 with rfl | rfl | rfl <;> rfl
    · have hall : ∀ i : Fin 64, ¬ (i.val = 0 ∨ i.val = 1 ∨ i.val = 2) →
          (0xfffffffffffffff8#64).getLsbD i.val = true := by decide
      rw [hall ⟨k, hk⟩ hk3, Bool.and_true]
  rw [hand, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cap * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : cap + cap * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (cap + cap * 2 ^ 1) * 2 ^ 3 < 2 ^ 64)]
  omega

theorem lsl7_sub_lsl4 {cap : Nat} (h : cap * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4) =
      BitVec.ofNat 64 (cap * 112) := by
  apply BitVec.eq_of_toNat_eq
  have hmod : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h7 : (BitVec.ofNat 64 cap <<< 7).toNat = cap * 128 := by
    rw [BitVec.toNat_shiftLeft, hmod, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have h4 : (BitVec.ofNat 64 cap <<< 4).toNat = cap * 16 := by
    rw [BitVec.toNat_shiftLeft, hmod, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hle : BitVec.ofNat 64 cap <<< 4 ≤ BitVec.ofNat 64 cap <<< 7 := by
    rw [BitVec.le_def, h4, h7]; omega
  rw [BitVec.toNat_sub_of_le hle, h7, h4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

end LibsignalBinary.Proofs.Spqr.ProtoDropBase

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.VDec.SpqrMergeV1StateDecomp
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedInlined144A

/-!
# SPQR v1.6.0 `V1State` `prost::encoding::message::merge` Top-Level V2 Proof (`ProtoMergeV1State`)

End-to-end ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2`) proof of `mergeV1StateAtom` (`depth = 100`,
`maxStack = 4`, all 11 jump-table arms + inline error-drop paths) in `LibsignalBinary`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1State

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU64 ptsToUninit
  length_leBytes64 length_leBytes128
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_merge_step bupd_frame_l bupd_frame_r bupd_mono bupd_trans)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_extract_slice)
open AtomSep.ABI.V2 (CallSpec CallSig)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin protoPrefixStep_v1State_mergeField)
open LibsignalBinary.Generated.Spqr (
  cst8_off48Atom cst16_off0Atom cst16_off10Atom cst16_off20Atom cst16_off30Atom
  cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoAuthenticatorOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word
  OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeAuthenticatorAtom mergePolyDecoderAtom mergePolyEncoderAtom
  mergeUnchunkedEkSentCt1ReceivedAtom mergeUnchunkedCt1SentAtom
  mergeChunkedKeysUnsampledAtom mergeChunkedKeysSampledAtom mergeChunkedHeaderSentAtom
  mergeChunkedCt1ReceivedAtom mergeChunkedEkSentCt1ReceivedAtom mergeChunkedNoHeaderReceivedAtom
  mergeChunkedHeaderReceivedAtom mergeChunkedCt1SampledAtom mergeChunkedEkRecvCt1SampledAtom
  mergeChunkedCt1AcknowledgedAtom mergeChunkedCt2SampledAtom
  mergeV1StateAtom mergeV1StateJtAtom decodeVarintAtom skipFieldAtom
  dropOptInnerStateAtom dropPolyEncoderPbAtom dropChunkedHeaderSentPbAtom
  dropChunkedCt1ReceivedPbAtom dropChunkedHeaderReceivedPbAtom dropChunkedNoHeaderReceivedPbAtom
  dropChunkedEkSentCt1ReceivedPbAtom dropUnchunkedCt1SentEkReceivedPbAtom
  ProstSubCursorOwn prostSubCursorOwn_init prostDecodeErrOwn_mono
  prostErrStepPhys prostErrStepSlots decodeVarint_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6
  decodeKey_err_of_zero_tag decodeKey_ok_of_checks skipField_suffix mergeMessage_suffix
  mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps
  prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax optDecMax v1InnerMaxVecLen v1MaxVecLen)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU
  loopBudgetU_init loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_exit_ok loopU_err_of_eof loopU_err_of_dk loopU_step_not_canon loopU_err_of_field
  loopU_ok_of_field
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_message_merge_u_ok
  err_from_uninit_u_ok err_push_wrap_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  chunkedKUStepCanon chunkedKSStepCanon chunkedHSStepCanon chunkedCRStepCanon
  chunkedESCRStepCanon chunkedNHRStepCanon chunkedHRStepCanon chunkedCSStepCanon
  chunkedERCSStepCanon chunkedCAStepCanon chunkedC2SStepCanon v1StateStepCanon
  spqrProtoCodecDepsToU need_ge_varint_u loopBudgetU_varint_le
  entry_err_wt_is_linear entry_dv_ok_or_lin entry_err_dv_is_linear entry_err_len_is_linear)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (v1StateCallOffs v1DropContract V1MergeDepsU
  v1_sub_need_le_u v1_sub_ok_loopU v1_sub_err_rem_u)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (V1Word0Spec v1StatePBOwn_peek_word0_spec
  chunkedKeysSampled_eq_ct1Received unchunkedCt1Sent_eq_ct1SentEkReceived
  chunkedKS_mergeMessage_vec_le chunkedHS_mergeMessage_vec_le chunkedCR_mergeMessage_vec_le
  chunkedESCR_mergeMessage_vec_le chunkedNHR_mergeMessage_vec_le chunkedHR_mergeMessage_vec_le
  chunkedCS_mergeMessage_vec_le chunkedERCS_mergeMessage_vec_le chunkedCA_mergeMessage_vec_le
  chunkedC2S_mergeMessage_vec_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (qChunk u64At ptsToQ ptsTo_eq_ptsToQ
  ptsTo_eq_ptsToQ_u64 ptsTo_56_ku uninitChunks ptsToUninit_eq_chunks)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (
  relocatable_chunkedKeysUnsampled relocatable_chunkedKeysSampled relocatable_chunkedHeaderSent
  relocatable_chunkedCt1Received relocatable_chunkedEkSentCt1Received
  relocatable_chunkedNoHeaderReceived relocatable_chunkedHeaderReceived
  relocatable_chunkedCt1Sampled relocatable_chunkedEkReceivedCt1Sampled
  relocatable_chunkedCt1Acknowledged relocatable_chunkedCt2Sampled)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs)
open LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine (
  unchunkedEkSentCt1ReceivedCallOffs unchunkedCt1SentCallOffs
  chunkedCt1ReceivedCallOffs chunkedEkSentCt1ReceivedCallOffs
  chunkedCt1SampledCallOffs chunkedCt1AcknowledgedCallOffs
  chunkedKeysUnsampledCallOffs chunkedNoHeaderReceivedCallOffs chunkedCt2SampledCallOffs
  chunkedKeysSampledCallOffs chunkedHeaderSentCallOffs
  chunkedHeaderReceivedCallOffs chunkedEkRecvCt1SampledCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedInlined144A (
  merge_chunked_keys_unsampled_unified_atom_ok
  merge_chunked_no_header_received_unified_atom_ok
  merge_chunked_ct2_sampled_unified_atom_ok
  merge_chunked_keys_sampled_unified_atom_ok
  merge_chunked_header_received_unified_atom_ok
  merge_chunked_header_sent_unified_atom_ok
  merge_chunked_ek_received_ct1_sampled_unified_atom_ok
  merge_chunked_ct1_received_unified_atom_ok
  merge_chunked_ek_sent_ct1_received_unified_atom_ok
  merge_chunked_ct1_sampled_unified_atom_ok
  merge_chunked_ct1_acknowledged_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  checkCall_ofFn_c
  subDecodeVarintV2Spec fnSpecAt_subDecodeVarint
  subSkipFieldV2Spec fnSpecAt_subSkipField
  subMessageMergeV2Spec fnSpecAt_subMessageMerge
  prostErrFromUninitV2Spec fnSpecAt_errFromUninit
  prostErrPushWrapV2Spec fnSpecAt_errPushWrap
  dropGlueV2Spec fnSpecAt_dropGlue
  freeBlockNoRefundV2Spec fnSpecAt_freeBlockNoRefund
  fnSpecAt_atom_add_zero
  ptsTo_u64_to_uninit ptsTo_u128_to_uninit add_bnd_v2
  pmPost liftFn_prostMerge_abiCallOk pm_ret_ok pm_ret_err
  ptsTo_nil_intro uninit_split_at uninit_rejoin_at uninit_split_8
  uninit_48_for_err8 uninit_48_for_err10 uninit_48_for_err16
  ptsToU64_to_raw raw_to_ptsToU64
  pm_join2_b8 pm_errKind_tail_ok pm_err_ptr_ne_zero
  forget_bufCursor_v2 forget_subCursor_v2
  pm_ofNat_le_of_ls pm_ofNat_gt_of_ls pm_ofNat_ne_of_subPState pm_ofNat_eq_of_subPState
  pm_le_of_sub_cs pm_lt_of_not_cs pm_wt_ne2 pm_wt_eq2
  pm_tag_trunc32_zext64)
open GeneratedLean.VDec.SpqrMergeV1StateDecomp (
  spqrMergeV1StateMachCFG spqrMergeV1StateHints spqrMergeV1StateIR spqrMergeV1State_decompiled)

export LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (merge_v1_vec_le)

attribute [local irreducible] qChunk u64At

/-! ## 1. Placement, Local Code/Jump-Table Context, Cross-Module `.rodata`, & Drop Glue Bundles -/

/-- No-veneer invariants across `mergeV1StateAtom` and all 16 transitive `SpqrAtoms` merge callees. -/
public structure ProtoMergeV1Placement (pl : LinkPlacement) : Prop where
  ven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs := by decide
  ven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs := by decide
  ven_pe : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs := by decide
  ven_uc_escr : AtomNoVeneers pl mergeUnchunkedEkSentCt1ReceivedAtom.id
    unchunkedEkSentCt1ReceivedCallOffs := by decide
  ven_uc_cs : AtomNoVeneers pl mergeUnchunkedCt1SentAtom.id unchunkedCt1SentCallOffs := by decide
  ven_ku : AtomNoVeneers pl mergeChunkedKeysUnsampledAtom.id chunkedKeysUnsampledCallOffs := by decide
  ven_ks : AtomNoVeneers pl mergeChunkedKeysSampledAtom.id chunkedKeysSampledCallOffs := by decide
  ven_hs : AtomNoVeneers pl mergeChunkedHeaderSentAtom.id chunkedHeaderSentCallOffs := by decide
  ven_cr : AtomNoVeneers pl mergeChunkedCt1ReceivedAtom.id chunkedCt1ReceivedCallOffs := by decide
  ven_escr : AtomNoVeneers pl mergeChunkedEkSentCt1ReceivedAtom.id
    chunkedEkSentCt1ReceivedCallOffs := by decide
  ven_nhr : AtomNoVeneers pl mergeChunkedNoHeaderReceivedAtom.id
    chunkedNoHeaderReceivedCallOffs := by decide
  ven_hr : AtomNoVeneers pl mergeChunkedHeaderReceivedAtom.id chunkedHeaderReceivedCallOffs := by decide
  ven_cs : AtomNoVeneers pl mergeChunkedCt1SampledAtom.id chunkedCt1SampledCallOffs := by decide
  ven_ercs : AtomNoVeneers pl mergeChunkedEkRecvCt1SampledAtom.id
    chunkedEkRecvCt1SampledCallOffs := by decide
  ven_ca : AtomNoVeneers pl mergeChunkedCt1AcknowledgedAtom.id chunkedCt1AcknowledgedCallOffs := by decide
  ven_c2s : AtomNoVeneers pl mergeChunkedCt2SampledAtom.id chunkedCt2SampledCallOffs := by decide
  ven_v1 : AtomNoVeneers pl mergeV1StateAtom.id v1StateCallOffs := by decide

/-- Persistent `SpqrAtoms` code + local jump-table `.rodata` bundle for `V1State::merge`. -/
@[expose] public def ProtoMergeV1CodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded mergeAuthenticatorAtom pl ∗
  CodeAtomLoaded mergePolyDecoderAtom pl ∗
  CodeAtomLoaded mergePolyEncoderAtom pl ∗
  CodeAtomLoaded mergeUnchunkedEkSentCt1ReceivedAtom pl ∗
  CodeAtomLoaded mergeUnchunkedCt1SentAtom pl ∗
  CodeAtomLoaded mergeChunkedKeysUnsampledAtom pl ∗
  CodeAtomLoaded mergeChunkedKeysSampledAtom pl ∗
  CodeAtomLoaded mergeChunkedHeaderSentAtom pl ∗
  CodeAtomLoaded mergeChunkedCt1ReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedEkSentCt1ReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedNoHeaderReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedHeaderReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedCt1SampledAtom pl ∗
  CodeAtomLoaded mergeChunkedEkRecvCt1SampledAtom pl ∗
  CodeAtomLoaded mergeChunkedCt1AcknowledgedAtom pl ∗
  CodeAtomLoaded mergeChunkedCt2SampledAtom pl ∗
  CodeAtomLoaded mergeV1StateAtom pl ∗
  RODataAtomLoaded mergeV1StateJtAtom pl

public instance instSepPersistentProtoMergeV1CodeCtx (pl : LinkPlacement) :
    SepPersistent (ProtoMergeV1CodeCtx pl) := by
  unfold ProtoMergeV1CodeCtx; infer_instance

/-- Cross-module `SHF_MERGE` `.rodata` hypotheses used by `V1State`'s nested `chunked::*` callees. -/
public structure ProtoMergeV1CrossROData (pl : LinkPlacement) (ctx : SepProp) : Prop where
  h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl
  h_ro_cst16_0 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl
  h_ro_cst16_10 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl
  h_ro_cst16_20 : ctx ⊢ RODataAtomLoaded cst16_off20Atom pl
  h_ro_cst16_30 : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl
  h_ro_cst16_40 : ctx ⊢ RODataAtomLoaded cst16_off40Atom pl
  h_ro_cst16_50 : ctx ⊢ RODataAtomLoaded cst16_off50Atom pl
  h_ro_cst16_60 : ctx ⊢ RODataAtomLoaded cst16_off60Atom pl
  h_ro_cst16_70 : ctx ⊢ RODataAtomLoaded cst16_off70Atom pl

/-- Parameterized `drop_glue` `AbiCallOk` contracts called when overwriting existing `oneof` variants. -/
public structure ProtoMergeV1DropDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Prop where
  drop_opt_inner_ok : v1DropContract onExit pl ctx m.Heap dropOptInnerStateAtom.id
    0xe0 dropInnerStack (V1StatePBOwn m.Block)
  drop_poly_enc_ok : v1DropContract onExit pl ctx m.Heap dropPolyEncoderPbAtom.id
    0x38 dropPolyEncStack (PolynomialEncoderPBOwn m.Block)
  drop_chunked_hs_ok : v1DropContract onExit pl ctx m.Heap dropChunkedHeaderSentPbAtom.id
    0xb0 dropChunkedStack (ChunkedHeaderSentPBOwn m.Block)
  drop_chunked_cr_ok : v1DropContract onExit pl ctx m.Heap dropChunkedCt1ReceivedPbAtom.id
    0xa0 dropChunkedStack (ChunkedCt1ReceivedPBOwn m.Block)
  drop_chunked_hr_ok : v1DropContract onExit pl ctx m.Heap dropChunkedHeaderReceivedPbAtom.id
    0x78 dropChunkedStack (ChunkedHeaderReceivedPBOwn m.Block)
  drop_chunked_nhr_ok : v1DropContract onExit pl ctx m.Heap dropChunkedNoHeaderReceivedPbAtom.id
    0x60 dropChunkedStack (ChunkedNoHeaderReceivedPBOwn m.Block)
  drop_chunked_escr_ok : v1DropContract onExit pl ctx m.Heap dropChunkedEkSentCt1ReceivedPbAtom.id
    0x90 dropChunkedStack (ChunkedEkSentCt1ReceivedPBOwn m.Block)
  drop_unchunked_cser_ok : v1DropContract onExit pl ctx m.Heap dropUnchunkedCt1SentEkReceivedPbAtom.id
    0x80 dropChunkedStack (UnchunkedCt1SentEkReceivedPBOwn m.Block)

/-- Unified `drop_glue` `AbiCallOk` contracts for `V1State::merge`. At `.canon`, only
`drop_opt_inner_ok` is called (on the `none` initial state); all error-path drop hooks are
guarded by `mode = .linear`. -/
public structure ProtoMergeV1DropDepsU (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mode : BudgetMode) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Prop where
  h_canon_dropInner : mode = .canon → dropInnerStack ≤ 5600
  drop_opt_inner_ok : v1DropContract onExit pl ctx heap dropOptInnerStateAtom.id
    0xe0 dropInnerStack (V1StatePBOwn block)
  drop_poly_enc_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropPolyEncoderPbAtom.id 0x38 dropPolyEncStack (PolynomialEncoderPBOwn block)
  drop_chunked_hs_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropChunkedHeaderSentPbAtom.id 0xb0 dropChunkedStack (ChunkedHeaderSentPBOwn block)
  drop_chunked_cr_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropChunkedCt1ReceivedPbAtom.id 0xa0 dropChunkedStack (ChunkedCt1ReceivedPBOwn block)
  drop_chunked_hr_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropChunkedHeaderReceivedPbAtom.id 0x78 dropChunkedStack (ChunkedHeaderReceivedPBOwn block)
  drop_chunked_nhr_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropChunkedNoHeaderReceivedPbAtom.id 0x60 dropChunkedStack (ChunkedNoHeaderReceivedPBOwn block)
  drop_chunked_escr_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropChunkedEkSentCt1ReceivedPbAtom.id 0x90 dropChunkedStack (ChunkedEkSentCt1ReceivedPBOwn block)
  drop_unchunked_cser_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropUnchunkedCt1SentEkReceivedPbAtom.id 0x80 dropChunkedStack (UnchunkedCt1SentEkReceivedPBOwn block)

/-- Stack budget required by `mergeV1StateAtom` (`0x330` frame + callee max). -/
@[expose] public def v1MergeStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (codec : SpqrProtoCodecDeps onExit pl ctx m)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Nat :=
  0x330 + Nat.max (codec.levelStackNeed 2)
    (Nat.max dropInnerStack (Nat.max dropPolyEncStack dropChunkedStack))

/-- Unified stack budget required by `mergeV1StateAtom` (`6416` at `.canon`, `v1MergeStackNeed` at `.linear`). -/
@[expose] public def v1MergeStackNeedU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Nat :=
  0x330 + match mode with
    | .linear => Nat.max (codec.levelStackNeed 2)
        (Nat.max dropInnerStack (Nat.max dropPolyEncStack dropChunkedStack))
    | .canon => 5600

private theorem growVec_min_of_codec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (codec : SpqrProtoCodecDeps onExit pl ctx m) :
    1081344 ≤ codec.growVecPhys ∧ 36 ≤ codec.growVecSlots :=
  ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
   Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩

/-! ## 2. V2 Machine Config, Memory/Copy Helpers, & Shared Exit Blocks -/

private abbrev v1Cfg (pl : LinkPlacement) (mcs : Nat) :=
  CallCfg.ofFn pl spqrMergeV1StateMachCFG spqrMergeV1StateHints mcs

private abbrev v1Mcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : V1MergeDepsU onExit pl ctx mode heap block) : Nat :=
  deps.calleeStackU

private theorem v1Mcs_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : V1MergeDepsU onExit pl ctx mode heap block) :
    deps.stackNeedU - spqrMergeV1StateHints.layout.frameSize = v1Mcs deps := by
  dsimp only [v1Mcs, V1MergeDepsU.stackNeedU, spqrMergeV1StateHints]; omega

private abbrev V1Wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : V1MergeDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (wt : WireType) (bid : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (v1Cfg pl (v1Mcs deps)) spqrMergeV1StateIR ab
    (pmPost V1StatePBOwn V1State.mergeField heap block wt 100 4
      msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () msg bs 100)
      (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () msg bs 100)
      ab 704)
    bid args tailPost

private abbrev V1ErrRes (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (mErr : V1State) (boxPtr : BitVec 64) : SepProp :=
  V1StatePBOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
  ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr 3

private abbrev v1B114Args (pl : LinkPlacement) (msgPtr bufPtrPtr slicePtr boxPtr : BitVec 64)
    (rest0 : List (BitVec 8)) (len : BitVec 64) : List Val :=
  [.i64 boxPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr,
   .i64 msgPtr, .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 0x8000000000000000#64,
   .i64 vecNoneNicheWord, .i64 nicheMinus2Word]

private abbrev v1DropArgs7 (pl : LinkPlacement) (msgPtr bufPtrPtr slicePtr boxPtr : BitVec 64)
    (rest0 : List (BitVec 8)) (len : BitVec 64) : List Val :=
  [.i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 boxPtr, .i64 slicePtr,
   .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr, .i64 nicheMinus2Word]

section V1Bundles
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
  {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)

private structure V1ErrRem (msg : V1State) (bs : List (BitVec 8))
    (physAvail slotsAvail pa sa : Nat) (e : DecodeErr) : Prop where
  hlin : mode = .linear
  hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e
  hp_s : prostErrStepPhys ≤ pa
  hs_s : prostErrStepSlots ≤ sa
  hpa' : physAvail - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited () msg bs 100 ≤ pa - prostErrStepPhys
  hsa' : slotsAvail - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited () msg bs 100 ≤ sa - prostErrStepSlots

private structure V1OkStep (msg : V1State) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
    (physAvail slotsAvail : Nat) (cur : List (BitVec 8))
    (nextM : V1State) (nextCur : List (BitVec 8)) (nextP nextS : Nat) : Prop where
  hlt : nextCur.length < cur.length
  hle : nextCur.length ≤ rest0.length
  hvec : v1MaxVecLen nextM + nextCur.length ≤ deps.codec.maxVecCap
  hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
    mergeLoopBin V1State.mergeField (nextCur.length - (rest0.length - len.toNat)) nextM nextCur (rest0.length - len.toNat) 99
  hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
    deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
    nextM nextCur (rest0.length - len.toNat) 99 nextP nextS

private structure V1LoopCtx (msg : V1State) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (curM : V1State) (cur rest : List (BitVec 8)) (tag : BitVec 32) (wt_f : WireType)
    (curPhys curSlots : Nat) : Prop where
  hab0 : (ab 0).toNat + 704 ≤ 2 ^ 64
  hbs_max : bs.length ≤ deps.codec.maxWireLen
  hdv0 : decodeVarint bs = .ok (len, rest0)
  hr0_le : rest0.length ≤ bs.length
  hlen_le : len.toNat ≤ rest0.length
  hcur_le : cur.length ≤ rest0.length
  hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap
  hgt : rest0.length - len.toNat < cur.length
  hlt_dv : rest.length < cur.length
  hdk : decodeKey cur = .ok ((tag, wt_f), rest)
  hloop_eq : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
    mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99
  hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
    deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
    curM cur (rest0.length - len.toNat) 99 curPhys curSlots

private def V1LoopIH (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (cur : List (BitVec 8)) : Prop :=
  ∀ (nextM : V1State) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
    V1OkStep deps msg bs rest0 len physAvail slotsAvail cur nextM nextCur nextP nextS →
    (ctx ∗ ptsToUninit (ab 0) 704 ∗ V1StatePBOwn block msgPtr .full nextM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗
      heap nextP nextS) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 9
      [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr,
       .i64 msgPtr, .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 0x8000000000000000#64,
       .i64 vecNoneNicheWord, .i64 nicheMinus2Word]

end V1Bundles

private theorem V1ErrRem.mono_phys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} {deps : V1MergeDepsU onExit pl ctx mode heap block}
    {msg : V1State} {bs : List (BitVec 8)} {physAvail slotsAvail pa pa' sa : Nat} {e : DecodeErr}
    (h : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) (hle : pa ≤ pa') :
    V1ErrRem deps msg bs physAvail slotsAvail pa' sa e := by
  rcases h with ⟨hlin, hmm, hp_s, hs_s, hpa', hsa'⟩
  exact ⟨hlin, hmm, by omega, hs_s, by omega, hsa'⟩

private theorem uninit_704_for_err (p : BitVec 64) :
    ptsToUninit p 704 = (ptsToUninit p 224 ∗ ptsToUninit (p + 224#64) 48 ∗ ptsToUninit (p + 272#64) 432) := by
  have h1 := uninit_split_at p 224 480 (by decide)
  have h2 := uninit_split_at (p + 224#64) 48 432 (by decide)
  rw [BitVec.add_assoc] at h2
  rw [show (224#64 + 48#64 : BitVec 64) = 272#64 from rfl] at h2
  rw [h1, h2]

private theorem uninit_704_rejoin_err (p : BitVec 64) :
    (ptsToUninit p 224 ∗ ptsToUninit (p + 224#64) 48 ∗ ptsToUninit (p + 272#64) 432) ⊢ ptsToUninit p 704 :=
  Entails.of_eq (uninit_704_for_err p).symm

private theorem uninit_704_for_slow (p : BitVec 64) :
    ptsToUninit p 704 = (ptsToUninit p 224 ∗ ptsToUninit (p + 224#64) 240 ∗ ptsToUninit (p + 464#64) 240) := by
  have h1 := uninit_split_at p 224 480 (by decide)
  have h2 := uninit_split_at (p + 224#64) 240 240 (by decide)
  rw [BitVec.add_assoc] at h2
  rw [show (224#64 + 240#64 : BitVec 64) = 464#64 from rfl] at h2
  rw [h1, h2]

private theorem uninit_704_rejoin_slow (p : BitVec 64) :
    (ptsToUninit p 224 ∗ ptsToUninit (p + 224#64) 240 ∗ ptsToUninit (p + 464#64) 240) ⊢ ptsToUninit p 704 :=
  Entails.of_eq (uninit_704_for_slow p).symm

private theorem ptsTo_raw_to_uninit (p : BitVec 64) (bs : List (BitVec 8)) {n : Nat} (hlen : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  simpa [hlen] using ptsTo_uninit_of_full p bs

private theorem ptsToU64_to_uninit_v2 (p w : BitVec 64) :
    ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 := by
  unfold AtomSep.ptsToU64; exact ptsTo_u64_to_uninit p w

private theorem ptsTo_56_ku_to_uninit (p : BitVec 64) (raw : List (BitVec 8)) (hlen : raw.length = 56) :
    (ptsToU64 p .full (u64At raw 0) ∗
     ptsToU64 (p + 8#64) .full (u64At raw 8) ∗
     ptsToU64 (p + 0x10#64) .full (u64At raw 16) ∗
     ptsToU64 (p + 0x18#64) .full (u64At raw 24) ∗
     ptsToU64 (p + 0x20#64) .full (u64At raw 32) ∗
     ptsTo (p + 0x28#64) .full (leBytes128 (word128OfBytesLE (raw.drop 40) 0))) ⊢
      |==> ptsToUninit p 56 := by
  rw [← ptsTo_56_ku p raw hlen]
  exact ptsTo_raw_to_uninit p raw hlen

private theorem bv64_add_const_norm (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

local syntax "v1_norm_addrs" : tactic
local macro_rules
  | `(tactic| v1_norm_addrs) => `(tactic| (
      try simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
        VDec.V2.bv_add_ofNat_zero, VDec.V2.bv_add_ofNat_ofNat, bv64_add_const_norm,
        AtomSep.ptsToU64, AtomSep.word128OfBytesLE_leBytes128, AtomSep.word64OfBytesLE_leBytes64]))

private theorem v1_conseq_goal {Δp Δs : AtomSep.IPM.Env SepProp} {Q Q' : SepProp}
    (h : Q' ⊢ Q) (hg : AtomSep.IPM.EnvsEntails Δp Δs Q') : AtomSep.IPM.EnvsEntails Δp Δs Q :=
  AtomSep.IPM.EnvsEntails.conseq_goal h hg

private theorem bv64_ofNat_add8_sub8 (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 (k + 8) + 0xfffffffffffffff8#64 = p + BitVec.ofNat 64 k := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 8 + 0xfffffffffffffff8#64 = 0#64 by decide, BitVec.add_zero]

private theorem v1_loopBudgetU_mono_phys {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {Cp Ep Cs Es k physAvail slotsAvail : Nat}
    {f0 : F} {m0 : M} {bs0 : List (BitVec 8)} {depth : Nat}
    {curF : F} {curM : M} {cur : List (BitVec 8)} {limit depth' pa1 pa2 sa : Nat}
    (hle : pa1 ≤ pa2)
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k physAvail slotsAvail f0 m0 bs0 depth curF curM cur limit depth' pa1 sa) :
    LoopBudgetU mode mf sc Cp Ep Cs Es k physAvail slotsAvail f0 m0 bs0 depth curF curM cur limit depth' pa2 sa := by
  cases mode with
  | linear =>
    dsimp only [LoopBudgetU] at hb ⊢
    rcases hb with ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    unfold ProtoMergeStep.LoopBudget at h1 ⊢
    cases hml : mergeLoopBin mf (cur.length - limit) curM cur limit depth' <;>
      rw [hml] at h1 <;> exact Nat.le_trans h1 hle
  | canon =>
    rcases hb with ⟨finF, totP, totS, remP, remS, h1, h2, h3, h4⟩
    exact ⟨finF, totP, totS, remP, remS, h1, h2, Nat.le_trans h3 hle, h4⟩

private theorem V1OkStep.mono_phys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} {deps : V1MergeDepsU onExit pl ctx mode heap block}
    {msg : V1State} {bs rest0 : List (BitVec 8)} {len : BitVec 64}
    {physAvail slotsAvail : Nat} {cur : List (BitVec 8)}
    {nextM : V1State} {nextCur : List (BitVec 8)} {p1 p2 sa : Nat}
    (hle : p1 ≤ p2)
    (h : V1OkStep deps msg bs rest0 len physAvail slotsAvail cur nextM nextCur p1 sa) :
    V1OkStep deps msg bs rest0 len physAvail slotsAvail cur nextM nextCur p2 sa :=
  ⟨h.hlt, h.hle, h.hvec, h.hloop, v1_loopBudgetU_mono_phys hle h.hb⟩

private theorem v1_bv_add_z_eq {b z : BitVec 64} (hz : z = 0#64) : b + z = b := by
  rw [hz, BitVec.add_zero]

private theorem v1_bv_add_assoc2_eq {b x1 x2 y1 y2 : BitVec 64} (h : x1 + x2 = y1 + y2) :
    (b + x1) + x2 = (b + y1) + y2 := by
  rw [BitVec.add_assoc, BitVec.add_assoc, h]

private theorem v1_bv_add_assoc_eq {b x y z : BitVec 64} (h : x + y = z) : (b + x) + y = b + z := by
  rw [BitVec.add_assoc, h]

private theorem v1_bv_add_congr_eq {b x y : BitVec 64} (h : x = y) : b + x = b + y := by
  rw [h]

private theorem v1_ptsToQ_step_eq {base a : BitVec 64} {raw : List (BitVec 8)} {k i off : Nat} {v : BitVec 128}
    (hoff : off = 16 * i) (ha : a = base + BitVec.ofNat 64 off) (hv : v = qChunk raw i) :
    AtomSep.sepConj (ptsTo a .full (leBytes128 v)) (ptsToQ base raw k (i + 1)) =
      ptsToQ base raw (k + 1) i := by
  subst hoff; subst ha; subst hv; rfl

private theorem v1_ptsToQ_u64_finish_eq {base a8 : BitVec 64} {raw : List (BitVec 8)} {qN off : Nat} {v8 : BitVec 64}
    (hoff : off = 16 * qN) (ha : a8 = base + BitVec.ofNat 64 off) (hv : v8 = u64At raw off)
    (hk : qN < 2 ^ 59) (hlen : raw.length = 16 * qN + 8) :
    AtomSep.sepConj (ptsToQ base raw qN 0) (ptsTo a8 .full (leBytes64 v8)) = ptsTo base .full raw := by
  subst hoff; subst ha; subst hv; exact (ptsTo_eq_ptsToQ_u64 base raw qN hk hlen).symm

private theorem v1_uninit_carve2_at {a1 a2 : BitVec 64} {tot n1 n2 : Nat}
    (ht : tot = n1 + n2) (ha : a1 + BitVec.ofNat 64 n1 = a2) (hb : n1 + n2 < 2 ^ 64) :
    ptsToUninit a1 tot = AtomSep.sepConj (ptsToUninit a1 n1) (ptsToUninit a2 n2) := by
  subst ht; rw [← ha]; exact (ptsToUninit_merge_step (base := a1) (m := n1) (n := n2) (by omega)).symm

private theorem v1_uninit_carve_mid_at {a1 a2 a3 : BitVec 64} {tot pre need post : Nat}
    (ht : tot = pre + need + post)
    (ha2 : a1 + BitVec.ofNat 64 pre = a2)
    (ha3 : a1 + BitVec.ofNat 64 (pre + need) = a3) (hb : pre + need + post < 2 ^ 64) :
    ptsToUninit a1 tot = AtomSep.sepConj (ptsToUninit a1 pre) (AtomSep.sepConj (ptsToUninit a2 need) (ptsToUninit a3 post)) := by
  subst ht; rw [← ha2, ← ha3]
  have h1 := ptsToUninit_merge_step (base := a1) (m := pre) (n := need + post) (by omega)
  have h2 := ptsToUninit_merge_step (base := a1 + BitVec.ofNat 64 pre) (m := need) (n := post) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2
  rw [Nat.add_assoc, ← h1, ← h2]

private theorem v1_uninit_split_eq (p : BitVec 64) (m n tot : Nat) (hsum : m + n = tot) (hb : tot ≤ 2 ^ 64) :
    ptsToUninit p tot = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) := by
  subst hsum; exact uninit_split_at p m n hb

private theorem v1_uninit_rejoin_eq (p : BitVec 64) (m n tot : Nat) (hsum : m + n = tot) (hb : tot ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p tot :=
  Entails.of_eq (v1_uninit_split_eq p m n tot hsum hb).symm

private theorem v1_uninit_rejoin_off (p : BitVec 64) (off m n off2 tot : Nat)
    (hoff : off + m = off2) (hsum : m + n = tot) (hb : tot ≤ 2 ^ 64) :
    (ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n) ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) tot := by
  subst hoff; subst hsum
  have h := ptsToUninit_merge_step (base := p + BitVec.ofNat 64 off) (m := m) (n := n) hb
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact Entails.of_eq h

private theorem v1_val_i64_or_zero_l (x : BitVec 64) : Val.i64 (0#64 ||| x) = Val.i64 x := by simp
private theorem v1_val_i64_or_zero_r (x : BitVec 64) : Val.i64 (x ||| 0#64) = Val.i64 x := by simp
private theorem v1_val_i64_add_comm_eq {a1 a2 r : BitVec 64} (h : a2 + a1 = r) :
    Val.i64 (a1 + a2) = Val.i64 r := by rw [BitVec.add_comm, h]

section V1Ipm
open AtomSep.IPM (Env EnvsEntails)
open AtomSep.IPM.IpmLogic (sepConj)

private theorem v1_ipm_intro_ptsToQ_zero {Δp Δs : Env SepProp} {Q : SepProp}
    (n : String) (base : BitVec 64) (raw : List (BitVec 8)) (qN : Nat)
    (hg : EnvsEntails Δp (Δs.node (.leaf n (ptsToQ base raw 0 qN))) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at hg ⊢; dsimp only [Env.interp, ptsToQ] at hg ⊢
  simpa only [sepConj, AtomSep.sepConj_emp] using hg

private theorem v1_ipm_fold_pair {Δp Δs Δs1 Δs2 : Env SepProp} {P1 P2 R Q : SepProp} (n : String)
    (hp1 : Δs.interp = sepConj P1 Δs1.interp) (hp2 : Δs1.interp = sepConj P2 Δs2.interp)
    (heq : AtomSep.sepConj P1 P2 = R) (hg : EnvsEntails Δp (Δs2.node (.leaf n R)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at hg ⊢; dsimp only [Env.interp] at hg ⊢; rw [hp1, hp2]
  have h : AtomSep.sepConj P1 (AtomSep.sepConj P2 Δs2.interp) = AtomSep.sepConj Δs2.interp R := by
    rw [← heq, ← AtomSep.sepConj_assoc P1 P2 Δs2.interp, AtomSep.sepConj_comm (AtomSep.sepConj P1 P2) Δs2.interp]
  exact (by simpa only [sepConj] using congrArg (AtomSep.sepConj (AtomSep.pers Δp.interp)) h ▸ hg)

private theorem v1_ipm_rewrite_spatial {Δp Δs Δs' : Env SepProp} {P R Q : SepProp} (n : String)
    (hpull : Δs.interp = sepConj P Δs'.interp) (heq : P = R)
    (hg : EnvsEntails Δp (Δs'.node (.leaf n R)) Q) : EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at hg ⊢; dsimp only [Env.interp] at hg ⊢; rw [hpull, heq]
  have h : AtomSep.sepConj R Δs'.interp = AtomSep.sepConj Δs'.interp R := AtomSep.sepConj_comm R Δs'.interp
  exact (by simpa only [sepConj] using congrArg (AtomSep.sepConj (AtomSep.pers Δp.interp)) h ▸ hg)

private theorem v1_ipm_split2_spatial {Δp Δs Δs' : Env SepProp} {P R1 R2 Q : SepProp} (n1 n2 : String)
    (hpull : Δs.interp = sepConj P Δs'.interp) (heq : P = AtomSep.sepConj R1 R2)
    (hg : EnvsEntails Δp ((Δs'.node (.leaf n1 R1)).node (.leaf n2 R2)) Q) : EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at hg ⊢; dsimp only [Env.interp] at hg ⊢; rw [hpull, heq]
  have h : AtomSep.sepConj (AtomSep.sepConj R1 R2) Δs'.interp =
      AtomSep.sepConj (AtomSep.sepConj Δs'.interp R1) R2 := by
    rw [AtomSep.sepConj_comm (AtomSep.sepConj R1 R2) Δs'.interp, ← AtomSep.sepConj_assoc]
  exact (by simpa only [sepConj] using h ▸ hg)

private theorem v1_ipm_split3_spatial {Δp Δs Δs' : Env SepProp} {P R1 R2 R3 Q : SepProp} (n1 n2 n3 : String)
    (hpull : Δs.interp = sepConj P Δs'.interp) (heq : P = AtomSep.sepConj R1 (AtomSep.sepConj R2 R3))
    (hg : EnvsEntails Δp (((Δs'.node (.leaf n1 R1)).node (.leaf n2 R2)).node (.leaf n3 R3)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at hg ⊢; dsimp only [Env.interp] at hg ⊢; rw [hpull, heq]
  have h : AtomSep.sepConj (AtomSep.sepConj R1 (AtomSep.sepConj R2 R3)) Δs'.interp =
      AtomSep.sepConj (AtomSep.sepConj (AtomSep.sepConj Δs'.interp R1) R2) R3 := by
    rw [AtomSep.sepConj_comm (AtomSep.sepConj R1 (AtomSep.sepConj R2 R3)) Δs'.interp,
        ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
  exact (by simpa only [sepConj] using h ▸ hg)

private theorem v1_ipm_step_read_pair {Δp Δs Δs1 Δs2 : Env SepProp} {P1 P2 Q G : SepProp} (n1 n2 : String)
    (hpull1 : Δs.interp = sepConj P1 Δs1.interp) (hpull2 : Δs1.interp = sepConj P2 Δs2.interp)
    (hstep : (P1 ∗ P2 ∗ ((P1 ∗ P2) -∗ Q)) ⊢ G)
    (hg : EnvsEntails Δp ((Δs2.node (.leaf n1 P1)).node (.leaf n2 P2)) Q) : EnvsEntails Δp Δs G := by
  unfold EnvsEntails at hg ⊢; dsimp only [Env.interp] at hg ⊢; rw [hpull1, hpull2]
  have h1 : AtomSep.sepConj (AtomSep.pers Δp.interp) (AtomSep.sepConj P1 (AtomSep.sepConj P2 Δs2.interp)) =
      AtomSep.sepConj P1 (AtomSep.sepConj P2 (AtomSep.sepConj (AtomSep.pers Δp.interp) Δs2.interp)) := by
    rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (AtomSep.pers Δp.interp) P1,
        AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc (AtomSep.pers Δp.interp) P2 Δs2.interp,
        AtomSep.sepConj_comm (AtomSep.pers Δp.interp) P2, AtomSep.sepConj_assoc]
  refine Entails.trans (Entails.of_eq h1)
    (Entails.trans (sepConj_mono_right P1 (sepConj_mono_right P2 (AtomSep.sepImp_intro ?_))) hstep)
  have h2 : AtomSep.sepConj (AtomSep.sepConj (AtomSep.pers Δp.interp) Δs2.interp) (AtomSep.sepConj P1 P2) =
      AtomSep.sepConj (AtomSep.pers Δp.interp) (AtomSep.sepConj (AtomSep.sepConj Δs2.interp P1) P2) := by
    rw [AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc Δs2.interp P1 P2]
  exact (by simpa only [sepConj] using h2 ▸ hg)

private theorem v1_ipm_step_uninit_pair {Δp Δs Δs' : Env SepProp} {P R1 R2 Q G : SepProp} (n1 n2 : String)
    (hpull : Δs.interp = sepConj P Δs'.interp) (hstep : (P ∗ ((R1 ∗ R2) -∗ Q)) ⊢ G)
    (hg : EnvsEntails Δp ((Δs'.node (.leaf n1 R1)).node (.leaf n2 R2)) Q) : EnvsEntails Δp Δs G := by
  unfold EnvsEntails at hg ⊢; dsimp only [Env.interp] at hg ⊢; rw [hpull]
  have h1 : AtomSep.sepConj (AtomSep.pers Δp.interp) (AtomSep.sepConj P Δs'.interp) =
      AtomSep.sepConj P (AtomSep.sepConj (AtomSep.pers Δp.interp) Δs'.interp) := by
    rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (AtomSep.pers Δp.interp) P, AtomSep.sepConj_assoc]
  refine Entails.trans (Entails.of_eq h1) (Entails.trans (sepConj_mono_right P (AtomSep.sepImp_intro ?_)) hstep)
  have h2 : AtomSep.sepConj (AtomSep.sepConj (AtomSep.pers Δp.interp) Δs'.interp) (AtomSep.sepConj R1 R2) =
      AtomSep.sepConj (AtomSep.pers Δp.interp) (AtomSep.sepConj (AtomSep.sepConj Δs'.interp R1) R2) := by
    rw [AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc Δs'.interp R1 R2]
  exact (by simpa only [sepConj] using h2 ▸ hg)

private theorem v1_ipm_step_uninit1 {Δp Δs Δs1 : Env SepProp} {P R Q G : SepProp} (n : String)
    (hpull : Δs.interp = sepConj P Δs1.interp) (hstep : (P ∗ (R -∗ Q)) ⊢ G)
    (hg : EnvsEntails Δp (Δs1.node (.leaf n R)) Q) : EnvsEntails Δp Δs G := by
  unfold EnvsEntails at hg ⊢; dsimp only [Env.interp] at hg ⊢; rw [hpull]
  have h1 : AtomSep.sepConj (AtomSep.pers Δp.interp) (AtomSep.sepConj P Δs1.interp) =
      AtomSep.sepConj P (AtomSep.sepConj (AtomSep.pers Δp.interp) Δs1.interp) := by
    rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (AtomSep.pers Δp.interp) P, AtomSep.sepConj_assoc]
  refine Entails.trans (Entails.of_eq h1) (Entails.trans (sepConj_mono_right P (AtomSep.sepImp_intro ?_)) hstep)
  have h2 : AtomSep.sepConj (AtomSep.sepConj (AtomSep.pers Δp.interp) Δs1.interp) R =
      AtomSep.sepConj (AtomSep.pers Δp.interp) (AtomSep.sepConj Δs1.interp R) :=
    AtomSep.sepConj_assoc _ _ _
  exact (by simpa only [sepConj] using h2 ▸ hg)

private theorem v1_ipm_call_drop3 {Δp Δp1 Δs Δs1 Δs2 : Env SepProp} {C M H Post Q G : SepProp} (nPost : String)
    (hpC : Δp.interp = sepConj C Δp1.interp) (hs1 : Δs.interp = sepConj M Δs1.interp)
    (hs2 : Δs1.interp = sepConj H Δs2.interp) (hstep : ((C ∗ M ∗ H) ∗ (Post -∗ Q)) ⊢ G)
    (hg : EnvsEntails Δp (Δs2.node (.leaf nPost Post)) Q) : EnvsEntails Δp Δs G := by
  unfold EnvsEntails at hg ⊢; dsimp only [Env.interp] at hg ⊢; rw [hs1, hs2]
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (AtomSep.IPM.IpmLogic.pers_dup_box Δp.interp))) ?_
  have hC : AtomSep.IPM.IpmLogic.Entails (AtomSep.IPM.IpmLogic.pers Δp.interp) C := by
    rw [hpC]
    exact AtomSep.IPM.IpmLogic.entails_trans
      (AtomSep.IPM.IpmLogic.entails_of_eq (AtomSep.IPM.IpmLogic.pers_sepConj C Δp1.interp))
      (AtomSep.IPM.IpmLogic.entails_trans
        (AtomSep.IPM.IpmLogic.sepConj_elim_left (AtomSep.IPM.IpmLogic.pers C) (AtomSep.IPM.IpmLogic.pers Δp1.interp))
        (AtomSep.IPM.IpmLogic.pers_elim C))
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hC)) ?_
  have hrearr :
      AtomSep.sepConj (AtomSep.sepConj C (AtomSep.pers Δp.interp)) (AtomSep.sepConj M (AtomSep.sepConj H Δs2.interp)) =
      AtomSep.sepConj (AtomSep.sepConj C (AtomSep.sepConj M H)) (AtomSep.sepConj (AtomSep.pers Δp.interp) Δs2.interp) := by
    rw [AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc (AtomSep.pers Δp.interp) M _,
        AtomSep.sepConj_comm (AtomSep.pers Δp.interp) M, AtomSep.sepConj_assoc M _ _,
        ← AtomSep.sepConj_assoc (AtomSep.pers Δp.interp) H _, AtomSep.sepConj_comm (AtomSep.pers Δp.interp) H,
        AtomSep.sepConj_assoc H _ _, ← AtomSep.sepConj_assoc M H _, ← AtomSep.sepConj_assoc C _ _]
  refine Entails.trans (Entails.of_eq hrearr)
    (Entails.trans (sepConj_mono_right _ (AtomSep.sepImp_intro ?_)) hstep)
  have h2 : AtomSep.sepConj (AtomSep.sepConj (AtomSep.pers Δp.interp) Δs2.interp) Post =
      AtomSep.sepConj (AtomSep.pers Δp.interp) (AtomSep.sepConj Δs2.interp Post) :=
    AtomSep.sepConj_assoc _ _ _
  exact (by simpa only [sepConj] using h2 ▸ hg)

private theorem v1_pull_mkNode_left {l l' r : Env SepProp} {P : SepProp}
    (hl : l.interp = sepConj P l'.interp) : (l.mkNode r).interp = sepConj P (l'.node r).interp := by
  rw [Env.interp_mkNode, hl, Env.interp, AtomSep.IPM.IpmLogic.sepConj_assoc]

private theorem v1_pull_mkNode_left_empty {l r : Env SepProp} {P : SepProp}
    (hl : l.interp = sepConj P Env.empty.interp) : (l.mkNode r).interp = sepConj P r.interp := by
  rw [Env.interp_mkNode, hl, Env.interp, AtomSep.IPM.IpmLogic.sepConj_assoc, AtomSep.IPM.IpmLogic.emp_sepConj]

private theorem v1_pull_mkNode_right {l r r' : Env SepProp} {P : SepProp}
    (hr : r.interp = sepConj P r'.interp) : (l.mkNode r).interp = sepConj P (l.node r').interp := by
  rw [Env.interp_mkNode, hr, Env.interp, AtomSep.IPM.IpmLogic.sepConj_left_comm]

private theorem v1_pull_mkNode_right_empty {l r : Env SepProp} {P : SepProp}
    (hr : r.interp = sepConj P Env.empty.interp) : (l.mkNode r).interp = sepConj P l.interp := by
  rw [Env.interp_mkNode, hr, Env.interp, AtomSep.IPM.IpmLogic.sepConj_emp, AtomSep.IPM.IpmLogic.sepConj_comm]

end V1Ipm

section V1WpOps
variable {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
  {ab : AllocaId → BitVec 64} {rest : List VDec.IR.Op} {env : List Val} {K : List Val → SepProp}

private theorem v1_wpOpsG_call_drop3 {ctx : SepProp} [SepPersistent ctx]
    {sym : VDec.IR.SymId} {argIdx : Nat} {heap : Nat → Nat → SepProp} {ptr : BitVec 64}
    {sz : Nat} {own : SepProp} {pa sa stackNeed : Nat}
    (hchk : cfg.checkCall (some sym) 1 0 (CallSig.c 1 0 stackNeed .sysv) false (cfg.symSimdSig sym).1 0 = true)
    (hspec : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (cfg.symAddr sym) (dropGlueV2Spec heap ptr sz own pa sa stackNeed))
    (harg : VDec.IR.envGet env argIdx = .i64 ptr) (hbnd : ptr.toNat + sz ≤ 2 ^ 64) :
    ((ctx ∗ own ∗ heap pa sa) ∗
     ((∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ ptsToUninit ptr sz ∗ heap pa' sa) -∗
       VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.call sym [argIdx] 0 0 :: rest) env K := by
  have h := VDec.V2.wpOpsG_call (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := ab) (sym := sym) (argIdxs := [argIdx]) (retCount := 0) (vretCount := 0)
    (rest := rest) (env := env) (K := K) (dropGlueV2Spec heap ptr sz own pa sa stackNeed) hchk
  refine Entails.trans ?_ h; rw [AtomSep.sepConj_assoc]; refine sepConj_mono hspec (sepConj_mono ?_ ?_)
  · dsimp only [dropGlueV2Spec, AtomSep.ABI.V2.CallSpec.fn1_void, AtomSep.ABI.V2.CallSpec.a64,
      AtomSep.ABI.V2.CallSpec.listGetD, VDec.IR.envGetList, VDec.V2.abiValsOfVals, List.map]
    rw [harg]; exact AtomSep.pure_sepConj_intro_left ⟨rfl, hbnd⟩ (Entails.refl _)
  · apply AtomSep.sepForall_intro; intro retVals; apply AtomSep.sepImp_intro; rw [AtomSep.sepConj_comm]
    refine AtomSep.pure_sepConj_elim_left fun hval => ?_
    have hnil : retVals = [] := by cases retVals with | nil => rfl | cons _ _ => simp [VDec.IR.retValsValid] at hval
    subst hnil; apply AtomSep.sepImp_intro
    dsimp only [dropGlueV2Spec, AtomSep.ABI.V2.CallSpec.fn1_void, List.reverse_nil, List.nil_append]
    exact AtomSep.sepImp_elim (Entails.refl _)

private theorem v1_wpOpsG_pure_eq {pOp : VDec.IR.PureOp} {pArgs : List Nat} {v : Val}
    (hv : VDec.IR.evalPureOp (VDec.V2.arm64V2Arch.symAddr cfg) ab pOp (VDec.IR.envGetList env pArgs) = v) :
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest (v :: env) K ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.pure pOp pArgs :: rest) env K := by
  rw [← hv]; exact VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch)

private theorem v1_wpOpsG_loadPair64_raw {addrIdx : Nat} {dq : Dfrac} {w1 w2 a1 a2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 8#64 = a2) :
    (ptsTo a1 dq (leBytes64 w1) ∗ ptsTo a2 dq (leBytes64 w2) ∗
     ((ptsTo a1 dq (leBytes64 w1) ∗ ptsTo a2 dq (leBytes64 w2)) -∗
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest (.i64 w2 :: .i64 w1 :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.loadPair64 addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_loadPair64 (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := ab) (addrIdx := addrIdx) (rest := rest) (env := env) (K := K) (dq := dq)
    (bs1 := leBytes64 w1) (bs2 := leBytes64 w2) (length_leBytes64 w1) (length_leBytes64 w2)
  rw [AtomSep.word64OfBytesLE_leBytes64, AtomSep.word64OfBytesLE_leBytes64, ha1, ha2] at h; exact h

private theorem v1_wpOpsG_loadPairQ_raw {addrIdx : Nat} {dq : Dfrac} {w1 w2 : BitVec 128} {a1 a2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 16#64 = a2) :
    (ptsTo a1 dq (leBytes128 w1) ∗ ptsTo a2 dq (leBytes128 w2) ∗
     ((ptsTo a1 dq (leBytes128 w1) ∗ ptsTo a2 dq (leBytes128 w2)) -∗
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest (.v128 w2 :: .v128 w1 :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.loadPairQ addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_loadPairQ (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := ab) (addrIdx := addrIdx) (rest := rest) (env := env) (K := K) (dq := dq)
    (bs1 := leBytes128 w1) (bs2 := leBytes128 w2) (length_leBytes128 w1) (length_leBytes128 w2)
  rw [AtomSep.word128OfBytesLE_leBytes128, AtomSep.word128OfBytesLE_leBytes128, ha1, ha2] at h; exact h

private theorem v1_wpOpsG_load64_raw {addrIdx : Nat} {dq : Dfrac} {w1 a1 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) :
    (ptsTo a1 dq (leBytes64 w1) ∗
     (ptsTo a1 dq (leBytes64 w1) -∗
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest (.i64 w1 :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.load .X64 false true addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := ab) (w := .X64) (signed := false) (out64 := true) (addrIdx := addrIdx)
    (rest := rest) (env := env) (K := K) (dq := dq) (bs := leBytes64 w1) (length_leBytes64 w1)
  dsimp only [VDec.IR.decodeLoadVal] at h; rw [AtomSep.word64OfBytesLE_leBytes64, ha1] at h; exact h

private theorem v1_wpOpsG_loadQ_raw {addrIdx : Nat} {dq : Dfrac} {w1 : BitVec 128} {a1 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) :
    (ptsTo a1 dq (leBytes128 w1) ∗
     (ptsTo a1 dq (leBytes128 w1) -∗
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest (.v128 w1 :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.loadQ addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_loadQ (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := ab) (addrIdx := addrIdx) (rest := rest) (env := env) (K := K) (dq := dq)
    (bs := leBytes128 w1) (length_leBytes128 w1)
  rw [AtomSep.word128OfBytesLE_leBytes128, ha1] at h; exact h

private theorem v1_wpOpsG_store64_uninit_raw {addrIdx valIdx : Nat} {w1 a1 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (hv1 : VDec.IR.envGet env valIdx = .i64 w1) :
    (ptsToUninit a1 8 ∗
     (ptsTo a1 .full (leBytes64 w1) -∗ VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.store .X64 addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_store_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := ab) (w := .X64) (addrIdx := addrIdx) (valIdx := valIdx) (rest := rest) (env := env) (K := K)
  rw [ha1, hv1] at h; exact h

private theorem v1_wpOpsG_storeQ_uninit_raw {addrIdx valIdx : Nat} {w1 : BitVec 128} {a1 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (hv1 : (VDec.IR.envGet env valIdx).as128 = w1) :
    (ptsToUninit a1 16 ∗
     (ptsTo a1 .full (leBytes128 w1) -∗ VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storeQ addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_storeQ_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := ab) (addrIdx := addrIdx) (valIdx := valIdx) (rest := rest) (env := env) (K := K)
  rw [ha1, hv1] at h; exact h

private theorem v1_wpOpsG_storePair64_uninit_raw {addrIdx v1Idx v2Idx : Nat} {w1 w2 a1 a2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 8#64 = a2)
    (hv1 : (VDec.IR.envGet env v1Idx).as64 = w1) (hv2 : (VDec.IR.envGet env v2Idx).as64 = w2) :
    (ptsToUninit a1 16 ∗
     ((ptsTo a1 .full (leBytes64 w1) ∗ ptsTo a2 .full (leBytes64 w2)) -∗
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePair64 addrIdx v1Idx v2Idx :: rest) env K := by
  have h := VDec.V2.wpOpsG_storePair64_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := ab) (addrIdx := addrIdx) (val1Idx := v1Idx) (val2Idx := v2Idx) (rest := rest) (env := env) (K := K)
  rw [ha1, ha2, hv1, hv2] at h; exact h

private theorem v1_wpOpsG_storePairQ_uninit_raw {addrIdx v1Idx v2Idx : Nat} {w1 w2 : BitVec 128} {a1 a2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 16#64 = a2)
    (hv1 : (VDec.IR.envGet env v1Idx).as128 = w1) (hv2 : (VDec.IR.envGet env v2Idx).as128 = w2) :
    (ptsToUninit a1 32 ∗
     ((ptsTo a1 .full (leBytes128 w1) ∗ ptsTo a2 .full (leBytes128 w2)) -∗
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePairQ addrIdx v1Idx v2Idx :: rest) env K := by
  have h := VDec.V2.wpOpsG_storePairQ_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := ab) (addrIdx := addrIdx) (val1Idx := v1Idx) (val2Idx := v2Idx) (rest := rest) (env := env) (K := K)
  rw [ha1, ha2, hv1, hv2] at h; exact h

end V1WpOps

private meta partial def v1EvalNat? (e : Lean.Expr) : Lean.MetaM (Option Nat) := do
  let e := e.consumeMData
  if let some n ← Lean.Meta.getNatValue? e then return some n
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, l, r]) | (``Nat.add, #[l, r]) =>
    if let some lv ← v1EvalNat? l then
      if let some rv ← v1EvalNat? r then return some (lv + rv)
    return none
  | (``HSub.hSub, #[_, _, _, _, l, r]) | (``Nat.sub, #[l, r]) =>
    if let some lv ← v1EvalNat? l then
      if let some rv ← v1EvalNat? r then return some (lv - rv)
    return none
  | _ => return none

private meta partial def v1SplitBaseOff (addr : Lean.Expr) : Lean.MetaM (Lean.Expr × Nat) := do
  let addr := addr.consumeMData
  match addr.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, l, r]) | (``BitVec.add, #[_, l, r]) =>
    let rOff? : Option Nat ← match ← Lean.Meta.getBitVecValue? r with
      | some ⟨_, bv⟩ => pure (some bv.toNat)
      | none => match r.consumeMData.getAppFnArgs with
        | (``BitVec.ofNat, #[_, nE]) => pure ((← v1EvalNat? nE).map (· % (2 ^ 64)))
        | _ => pure none
    if let some rv := rOff? then
      let (b, o) ← v1SplitBaseOff l
      return (b, (o + rv) % (2 ^ 64))
    else return (addr, 0)
  | _ => return (addr, 0)

private meta partial def v1PullEnv? (envE : Lean.Expr) (pred : String → Lean.Expr → Lean.MetaM Bool) :
    Lean.MetaM (Option (String × Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let envE := (← Lean.instantiateMVars envE).consumeMData
  let sepProp := Lean.mkConst ``AtomSep.SepProp
  match envE.getAppFnArgs with
  | (``AtomSep.IPM.Env.leaf, #[_, nameE, p]) =>
    let s := match nameE with | .lit (.strVal s) => s | _ => "_"
    if ← pred s p then
      let emp := Lean.mkApp (Lean.mkConst ``AtomSep.IPM.Env.empty) sepProp
      let prf ← Lean.Meta.mkAppOptM ``AtomSep.IPM.Env.pull_leaf #[some sepProp, none, some nameE, some p]
      return some (s, p, emp, prf)
    else return none
  | (``AtomSep.IPM.Env.node, #[_, l, r]) | (``AtomSep.IPM.Env.mkNode, #[_, l, r]) =>
    let isMk := envE.isAppOf ``AtomSep.IPM.Env.mkNode
    let mkOpt (nm : Lean.Name) (xs : Array (Option Lean.Expr)) :=
      Lean.Meta.mkAppOptM nm (if isMk then xs else #[some sepProp, none] ++ xs)
    if let some (s, p, l', hl) ← v1PullEnv? l pred then
      if l'.isAppOf ``AtomSep.IPM.Env.empty then
        let prf ← mkOpt (if isMk then ``v1_pull_mkNode_left_empty else ``AtomSep.IPM.Env.pull_node_left_empty)
          #[some l, some r, some p, some hl]
        return some (s, p, r, prf)
      else
        let env' := Lean.mkApp3 (Lean.mkConst ``AtomSep.IPM.Env.node) sepProp l' r
        let prf ← mkOpt (if isMk then ``v1_pull_mkNode_left else ``AtomSep.IPM.Env.pull_node_left)
          #[some l, some l', some r, some p, some hl]
        return some (s, p, env', prf)
    else if let some (s, p, r', hr) ← v1PullEnv? r pred then
      if r'.isAppOf ``AtomSep.IPM.Env.empty then
        let prf ← mkOpt (if isMk then ``v1_pull_mkNode_right_empty else ``AtomSep.IPM.Env.pull_node_right_empty)
          #[some l, some r, some p, some hr]
        return some (s, p, l, prf)
      else
        let env' := Lean.mkApp3 (Lean.mkConst ``AtomSep.IPM.Env.node) sepProp l r'
        let prf ← mkOpt (if isMk then ``v1_pull_mkNode_right else ``AtomSep.IPM.Env.pull_node_right)
          #[some l, some r, some r', some p, some hr]
        return some (s, p, env', prf)
    else return none
  | _ => return none

private meta def v1EnvGet? (env : Lean.Expr) (idx : Nat) : Lean.MetaM (Option Lean.Expr) := do
  let mut cur := env
  for _ in [:idx] do
    let (_, cArgs) := (← Lean.Meta.whnf cur).getAppFnArgs
    if cArgs.size < 3 then return none
    cur := cArgs[2]!
  let (_, cArgs) := (← Lean.Meta.whnf cur).getAppFnArgs
  if cArgs.size < 2 then return none
  return some (← Lean.Meta.whnf cArgs[1]!)

private meta def v1SplitAdd1? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, l, r]) | (``BitVec.add, #[_, l, r]) => some (l.consumeMData, r.consumeMData)
  | _ => none

private meta def v1ProveBvAddrEq (lhs rhs : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let lhs := lhs.consumeMData
  let rhs := rhs.consumeMData
  if lhs == rhs then return ← Lean.Meta.mkEqRefl rhs
  let bv0 := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit 0)
  match v1SplitAdd1? lhs, v1SplitAdd1? rhs with
  | some (l1, r1), some (l2, r2) =>
    if l1 == l2 then
      Lean.Meta.mkAppOptM ``v1_bv_add_congr_eq #[some l1, some r1, some r2, some (← Lean.Meta.mkEqRefl r2)]
    else match v1SplitAdd1? l1, v1SplitAdd1? l2 with
      | some (b1, x1), _ =>
        if b1 == l2 then
          Lean.Meta.mkAppOptM ``v1_bv_add_assoc_eq #[some b1, some x1, some r1, some r2, some (← Lean.Meta.mkEqRefl r2)]
        else match v1SplitAdd1? l2 with
          | some (b2, x2) =>
            if b1 == b2 then
              let sumR ← Lean.Meta.mkAppM ``HAdd.hAdd #[x2, r2]
              Lean.Meta.mkAppOptM ``v1_bv_add_assoc2_eq #[some b1, some x1, some r1, some x2, some r2, some (← Lean.Meta.mkEqRefl sumR)]
            else Lean.Meta.mkEqRefl rhs
          | none => Lean.Meta.mkEqRefl rhs
      | none, some (b2, x2) =>
        if b2 == l1 then
          Lean.Meta.mkEqSymm (← Lean.Meta.mkAppOptM ``v1_bv_add_assoc_eq #[some b2, some x2, some r2, some r1, some (← Lean.Meta.mkEqRefl r1)])
        else Lean.Meta.mkEqRefl rhs
      | none, none => Lean.Meta.mkEqRefl rhs
  | none, some (l2, r2) =>
    if lhs == l2 then
      Lean.Meta.mkEqSymm (← Lean.Meta.mkAppOptM ``v1_bv_add_z_eq #[some lhs, some r2, some (← Lean.Meta.mkEqRefl bv0)])
    else Lean.Meta.mkEqRefl rhs
  | some (l1, r1), none =>
    if l1 == rhs then
      Lean.Meta.mkAppOptM ``v1_bv_add_z_eq #[some rhs, some r1, some (← Lean.Meta.mkEqRefl bv0)]
    else Lean.Meta.mkEqRefl rhs
  | none, none => Lean.Meta.mkEqRefl rhs

private meta def v1ProveDec (propTy : Lean.Expr) : Lean.MetaM Lean.Expr := do
  Lean.Meta.mkAppOptM ``of_decide_eq_true #[some propTy, none, some (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))]

private meta def v1MkNode (l r : Lean.Expr) : Lean.Expr :=
  Lean.mkApp3 (Lean.mkConst ``AtomSep.IPM.Env.node) (Lean.mkConst ``AtomSep.SepProp) l r

private meta def v1MkLeaf (name : String) (p : Lean.Expr) : Lean.Expr :=
  Lean.mkApp3 (Lean.mkConst ``AtomSep.IPM.Env.leaf) (Lean.mkConst ``AtomSep.SepProp) (Lean.mkStrLit name) p

private meta def v1AssignGoal (g : Lean.MVarId) (ty newDeltaS newQ prf : Lean.Expr) : Lean.Elab.Tactic.TacticM Unit := do
  let tyArgs := ty.getAppArgs
  let newTy := Lean.mkAppN ty.getAppFn #[tyArgs[0]!, tyArgs[1]!, tyArgs[2]!, newDeltaS, newQ]
  let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar newTy
  g.assign (Lean.mkApp prf g')
  Lean.Elab.Tactic.replaceMainGoal [g'.mvarId!]

private meta def v1UnpackWpOpsG (g : Lean.MVarId) (tag : String) :
    Lean.MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Array Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
  let tyArgs := ty.getAppArgs
  if tyArgs.size < 4 then Lean.throwError s!"{tag}: not EnvsEntails"
  let deltaP := tyArgs[tyArgs.size - 3]!; let deltaS := tyArgs[tyArgs.size - 2]!
  let q := tyArgs[tyArgs.size - 1]!.consumeMData
  let (qNm, args) := q.getAppFnArgs
  if qNm != ``VDec.V2.wpOpsG || args.size < 8 then Lean.throwError s!"{tag}: not wpOpsG"
  let (_, opArgs) := (← Lean.Meta.whnf args[5]!).getAppFnArgs
  if opArgs.size < 2 then Lean.throwError s!"{tag}: empty ops"
  return (ty, deltaP, deltaS, q, args, ← Lean.Meta.whnf opArgs[1]!, opArgs[2]!, args[6]!)

private meta def v1MatchPtsTo (baseE : Lean.Expr) (tOff : Nat) (bsFn : Lean.Name)
    (_ : String) (p : Lean.Expr) : Lean.MetaM Bool := do
  let (fn, pArgs) := p.consumeMData.getAppFnArgs
  if fn == ``AtomSep.ptsTo && pArgs.size >= 3 then
    let (hb, ho) ← v1SplitBaseOff pArgs[0]!
    if ho == tOff && (hb == baseE || (← Lean.Meta.isDefEq hb baseE)) then
      let (bFn, bArgs) := pArgs[2]!.consumeMData.getAppFnArgs
      return bFn == bsFn && bArgs.size >= 1
  return false

private meta def v1MatchUninitEq (baseE : Lean.Expr) (tOff need : Nat)
    (_ : String) (p : Lean.Expr) : Lean.MetaM Bool := do
  let (fn, pArgs) := p.consumeMData.getAppFnArgs
  if fn == ``AtomSep.ptsToUninit && pArgs.size >= 2 then
    let (hb, ho) ← v1SplitBaseOff pArgs[0]!
    if ho == tOff then
      if let some tot ← v1EvalNat? pArgs[1]! then
        if tot == need then return hb == baseE || (← Lean.Meta.isDefEq hb baseE)
  return false

private meta def v1Bv64 (n : Nat) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit n)

private meta def v1MkBaseOff (baseE : Lean.Expr) (offN : Nat) : Lean.MetaM Lean.Expr :=
  if offN == 0 then pure baseE else Lean.Meta.mkAppM ``HAdd.hAdd #[baseE, v1Bv64 offN]

private meta def v1MkWpOpsG (args : Array Lean.Expr) (restOps env : Lean.Expr) : Lean.Expr :=
  Lean.mkAppN (Lean.mkConst ``VDec.V2.wpOpsG) #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, restOps, env, args[7]!]

private meta def v1WpPrefix (args : Array Lean.Expr) (restOps env : Lean.Expr) : Array (Option Lean.Expr) :=
  #[some args[2]!, some args[3]!, some args[4]!, some restOps, some env, some args[7]!]

private meta def v1UnpackEnvs (g : Lean.MVarId) : Lean.MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
  let tyArgs := ty.getAppArgs
  return (ty, tyArgs[tyArgs.size - 3]!, tyArgs[tyArgs.size - 2]!, tyArgs[tyArgs.size - 1]!)

local elab "v1_step_pair" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let (ty, deltaP, deltaS, q, args, op, restOps, env) ← v1UnpackWpOpsG g "v1_step_pair"
    let (opNm, opParams) := op.getAppFnArgs
    let isLp64 := opNm == ``VDec.IR.Op.loadPair64; let isLpQ := opNm == ``VDec.IR.Op.loadPairQ
    let isSp64 := opNm == ``VDec.IR.Op.storePair64; let isSpQ := opNm == ``VDec.IR.Op.storePairQ
    if !isLp64 && !isLpQ && !isSp64 && !isSpQ then Lean.throwError "v1_step_pair: not pair op"
    let some idx ← Lean.Meta.getNatValue? opParams[0]! | Lean.throwError "v1_step_pair: bad idx"
    let some valE ← v1EnvGet? env idx | Lean.throwError "v1_step_pair: bad env"
    let (_, vArgs) := valE.getAppFnArgs
    if vArgs.size < 1 then Lean.throwError "v1_step_pair: val not i64"
    let addr := vArgs[0]!.consumeMData
    let (baseE, o1Nat) ← v1SplitBaseOff addr
    let dqE := Lean.mkConst ``AtomSep.Dfrac.full
    let pfx := v1WpPrefix args restOps env
    if isLp64 || isLpQ then
      let stride : Nat := if isLp64 then 8 else 16
      let o2Nat := (o1Nat + stride) % (2 ^ 64)
      let bsFn := if isLpQ then ``Arm64.leBytes128 else ``Arm64.leBytes64
      let some (n1, p1, rem1, hpull1) ← v1PullEnv? deltaS (v1MatchPtsTo baseE o1Nat bsFn)
        | Lean.throwError s!"v1_step_pair: no ptsTo at off {o1Nat}"
      let some (n2, p2, rem2, hpull2) ← v1PullEnv? rem1 (v1MatchPtsTo baseE o2Nat bsFn)
        | Lean.throwError s!"v1_step_pair: no ptsTo at off {o2Nat}"
      let a1E := p1.consumeMData.getAppArgs[0]!; let w1 := p1.consumeMData.getAppArgs[2]!.consumeMData.getAppArgs[0]!
      let a2E := p2.consumeMData.getAppArgs[0]!; let w2 := p2.consumeMData.getAppArgs[2]!.consumeMData.getAppArgs[0]!
      let ha1Goal ← v1ProveBvAddrEq addr a1E
      let ha2Goal ← v1ProveBvAddrEq (← Lean.Meta.mkAppM ``HAdd.hAdd #[a1E, v1Bv64 stride]) a2E
      let lemPrf ← Lean.Meta.mkAppOptM (if isLpQ then ``v1_wpOpsG_loadPairQ_raw else ``v1_wpOpsG_loadPair64_raw)
        (pfx ++ #[some opParams[0]!, some dqE, some w1, some w2, some a1E, some a2E, some ha1Goal, some ha2Goal])
      let valTy := Lean.mkConst ``VDec.IR.Val
      let valCtor := if isLpQ then ``VDec.IR.Val.v128 else ``VDec.IR.Val.i64
      let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy (Lean.mkApp (Lean.mkConst valCtor) w2)
        (Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy (Lean.mkApp (Lean.mkConst valCtor) w1) env)
      let newQ := v1MkWpOpsG args restOps newEnv
      let prf ← Lean.Meta.mkAppOptM ``v1_ipm_step_read_pair
        #[some deltaP, some deltaS, some rem1, some rem2, some p1, some p2, some newQ, some q,
          some (Lean.mkStrLit n1), some (Lean.mkStrLit n2), some hpull1, some hpull2, some lemPrf]
      v1AssignGoal g ty (v1MkNode (v1MkNode rem2 (v1MkLeaf n1 p1)) (v1MkLeaf n2 p2)) newQ prf
    else
      let stride : Nat := if isSpQ then 16 else 8
      let need : Nat := if isSpQ then 32 else 16
      let o2Nat := (o1Nat + stride) % (2 ^ 64)
      let some v1Idx ← Lean.Meta.getNatValue? opParams[1]! | Lean.throwError "v1_step_pair: bad v1Idx"
      let some v2Idx ← Lean.Meta.getNatValue? opParams[2]! | Lean.throwError "v1_step_pair: bad v2Idx"
      let some v1E ← v1EnvGet? env v1Idx | Lean.throwError "v1_step_pair: bad v1"
      let some v2E ← v1EnvGet? env v2Idx | Lean.throwError "v1_step_pair: bad v2"
      let w1 := v1E.getAppArgs[0]!; let w2 := v2E.getAppArgs[0]!
      let some (_, p, rem, hpull) ← v1PullEnv? deltaS (v1MatchUninitEq baseE o1Nat need)
        | Lean.throwError s!"v1_step_pair: no ptsToUninit {need} at off {o1Nat}"
      let a1E := p.consumeMData.getAppArgs[0]!; let a2E ← v1MkBaseOff baseE o2Nat
      let ha1Goal ← v1ProveBvAddrEq addr a1E
      let ha2Goal ← v1ProveBvAddrEq (← Lean.Meta.mkAppM ``HAdd.hAdd #[a1E, v1Bv64 stride]) a2E
      let lemPrf ← Lean.Meta.mkAppOptM (if isSpQ then ``v1_wpOpsG_storePairQ_uninit_raw else ``v1_wpOpsG_storePair64_uninit_raw)
        (pfx ++ #[some opParams[0]!, some opParams[1]!, some opParams[2]!, some w1, some w2, some a1E, some a2E,
          some ha1Goal, some ha2Goal, some (← Lean.Meta.mkEqRefl w1), some (← Lean.Meta.mkEqRefl w2)])
      let bsFn := if isSpQ then ``Arm64.leBytes128 else ``Arm64.leBytes64
      let r1 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) a1E dqE (Lean.mkApp (Lean.mkConst bsFn) w1)
      let r2 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) a2E dqE (Lean.mkApp (Lean.mkConst bsFn) w2)
      let newQ := v1MkWpOpsG args restOps env
      let nm1 := s!"v1sp_{o1Nat}"; let nm2 := s!"v1sp_{o2Nat}"
      let prf ← Lean.Meta.mkAppOptM ``v1_ipm_step_uninit_pair
        #[some deltaP, some deltaS, some rem, some p, some r1, some r2, some newQ, some q,
          some (Lean.mkStrLit nm1), some (Lean.mkStrLit nm2), some hpull, some lemPrf]
      v1AssignGoal g ty (v1MkNode (v1MkNode rem (v1MkLeaf nm1 r1)) (v1MkLeaf nm2 r2)) newQ prf

local elab "v1_carve_uninit" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let (ty, deltaP, deltaS, q, _, op, _, env) ← v1UnpackWpOpsG g "v1_carve_uninit"
    let (addrIdxE, needBytes) ← match op.getAppFnArgs with
      | (``VDec.IR.Op.store, #[wE, idxE, _]) =>
        let wNm := (← Lean.Meta.whnf wE).getAppFn.constName!
        pure (idxE, if wNm == ``Arm64.MemWidth.X64 then 8 else if wNm == ``Arm64.MemWidth.W32 then 4 else if wNm == ``Arm64.MemWidth.H16 then 2 else 1)
      | (``VDec.IR.Op.storePair64, #[idxE, _, _]) => pure (idxE, 16)
      | (``VDec.IR.Op.storeQ, #[idxE, _]) => pure (idxE, 16)
      | (``VDec.IR.Op.storePairQ, #[idxE, _, _]) => pure (idxE, 32)
      | _ => Lean.throwError "v1_carve_uninit: not a store"
    let some idx ← Lean.Meta.getNatValue? addrIdxE | Lean.throwError "v1_carve_uninit: bad idx"
    let some valE ← v1EnvGet? env idx | Lean.throwError "v1_carve_uninit: bad env"
    let (baseE, targetOff) ← v1SplitBaseOff valE.getAppArgs[0]!.consumeMData
    let matchCov (_ : String) (p : Lean.Expr) : Lean.MetaM Bool := do
      let (fn, pArgs) := p.consumeMData.getAppFnArgs
      if fn == ``AtomSep.ptsToUninit && pArgs.size >= 2 then
        let (hb, ho) ← v1SplitBaseOff pArgs[0]!
        if let some tot ← v1EvalNat? pArgs[1]! then
          if ho ≤ targetOff && targetOff + needBytes ≤ ho + tot && needBytes < tot then
            return hb == baseE || (← Lean.Meta.isDefEq hb baseE)
      return false
    let some (_, p, rem, hpull) ← v1PullEnv? deltaS matchCov | Lean.throwError "v1_carve_uninit: no covering ptsToUninit"
    let a1E := p.consumeMData.getAppArgs[0]!; let totE := p.consumeMData.getAppArgs[1]!
    let (_, hOff) ← v1SplitBaseOff a1E
    let some tot ← v1EvalNat? totE | Lean.throwError "v1_carve_uninit: bad tot"
    let pre := targetOff - hOff; let post := (hOff + tot) - (targetOff + needBytes)
    let proveAddrAdd (a : Lean.Expr) (offN : Nat) (res : Lean.Expr) :=
      Lean.Meta.mkAppM ``HAdd.hAdd #[a, v1Bv64 offN] >>= (v1ProveBvAddrEq · res)
    let targetAddrNorm ← v1MkBaseOff baseE targetOff
    let ht ← Lean.Meta.mkEqRefl totE
    let p2_64 ← Lean.Meta.mkAppM ``HPow.hPow #[Lean.mkNatLit 2, Lean.mkNatLit 64]
    if pre == 0 || post == 0 then
      let (n1, n2, a2E, o2) ← if pre == 0 then
          pure (needBytes, post, ← v1MkBaseOff baseE (hOff + needBytes), hOff + needBytes)
        else pure (pre, needBytes, targetAddrNorm, targetOff)
      let sumE ← Lean.Meta.mkAppM ``HAdd.hAdd #[Lean.mkNatLit n1, Lean.mkNatLit n2]
      let heq ← Lean.Meta.mkAppOptM ``v1_uninit_carve2_at
        #[some a1E, some a2E, some totE, some (Lean.mkNatLit n1), some (Lean.mkNatLit n2),
          some ht, some (← proveAddrAdd a1E n1 a2E), some (← v1ProveDec (← Lean.Meta.mkAppM ``LT.lt #[sumE, p2_64]))]
      let r1 := Lean.mkApp2 (Lean.mkConst ``AtomSep.ptsToUninit) a1E (Lean.mkNatLit n1)
      let r2 := Lean.mkApp2 (Lean.mkConst ``AtomSep.ptsToUninit) a2E (Lean.mkNatLit n2)
      let nm1 := s!"v1u_{hOff}"; let nm2 := s!"v1u_{o2}"
      let prf ← Lean.Meta.mkAppOptM ``v1_ipm_split2_spatial #[some deltaP, some deltaS, some rem, some p, some r1, some r2, some q,
        some (Lean.mkStrLit nm1), some (Lean.mkStrLit nm2), some hpull, some heq]
      v1AssignGoal g ty (v1MkNode (v1MkNode rem (v1MkLeaf nm1 r1)) (v1MkLeaf nm2 r2)) q prf
    else
      let a3E ← v1MkBaseOff baseE (targetOff + needBytes)
      let sumE ← Lean.Meta.mkAppM ``HAdd.hAdd #[← Lean.Meta.mkAppM ``HAdd.hAdd #[Lean.mkNatLit pre, Lean.mkNatLit needBytes], Lean.mkNatLit post]
      let heq ← Lean.Meta.mkAppOptM ``v1_uninit_carve_mid_at
        #[some a1E, some targetAddrNorm, some a3E, some totE, some (Lean.mkNatLit pre), some (Lean.mkNatLit needBytes),
          some (Lean.mkNatLit post), some ht, some (← proveAddrAdd a1E pre targetAddrNorm),
          some (← proveAddrAdd a1E (pre + needBytes) a3E), some (← v1ProveDec (← Lean.Meta.mkAppM ``LT.lt #[sumE, p2_64]))]
      let r1 := Lean.mkApp2 (Lean.mkConst ``AtomSep.ptsToUninit) a1E (Lean.mkNatLit pre)
      let r2 := Lean.mkApp2 (Lean.mkConst ``AtomSep.ptsToUninit) targetAddrNorm (Lean.mkNatLit needBytes)
      let r3 := Lean.mkApp2 (Lean.mkConst ``AtomSep.ptsToUninit) a3E (Lean.mkNatLit post)
      let nm1 := s!"v1u_{hOff}"; let nm2 := s!"v1u_{targetOff}"; let nm3 := s!"v1u_{targetOff + needBytes}"
      let prf ← Lean.Meta.mkAppOptM ``v1_ipm_split3_spatial #[some deltaP, some deltaS, some rem, some p, some r1, some r2, some r3, some q,
        some (Lean.mkStrLit nm1), some (Lean.mkStrLit nm2), some (Lean.mkStrLit nm3), some hpull, some heq]
      v1AssignGoal g ty (v1MkNode (v1MkNode (v1MkNode rem (v1MkLeaf nm1 r1)) (v1MkLeaf nm2 r2)) (v1MkLeaf nm3 r3)) q prf

local elab "v1_fold_raw " baseStx:term "," rawStx:term "," qNStx:num "," has8Stx:num "," hlenStx:term " as " outIdent:ident : tactic => do
  let qN := qNStx.getNat; let has8 := has8Stx.getNat == 1; let outName := outIdent.getId.toString
  let (baseE, rawE, hlenE) ← Lean.Elab.Tactic.withMainContext do
    pure (← Lean.Elab.Tactic.elabTerm baseStx (some (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64))),
          ← Lean.Elab.Tactic.elabTerm rawStx none, ← Lean.Elab.Tactic.elabTerm hlenStx none)
  let (rootBase, baseOff) ← v1SplitBaseOff baseE
  let proveWordEq (vE targetV : Lean.Expr) (wordFn bsFn lemNm : Lean.Name) : Lean.MetaM Lean.Expr := do
    if vE == targetV then Lean.Meta.mkEqRefl targetV
    else match vE.getAppFnArgs with
      | (fn, #[bsE, _]) =>
        if fn == wordFn then
          match bsE.consumeMData.getAppFnArgs with
          | (bFn, #[wE]) => if bFn == bsFn then pure (Lean.mkApp (Lean.mkConst lemNm) wE) else Lean.Meta.mkEqRefl targetV
          | _ => Lean.Meta.mkEqRefl targetV
        else Lean.Meta.mkEqRefl targetV
      | _ => Lean.Meta.mkEqRefl targetV
  do
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let (ty, deltaP, deltaS, q) ← v1UnpackEnvs g
      let r0 := Lean.mkApp4 (Lean.mkConst ``LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy.ptsToQ) baseE rawE (Lean.mkNatLit 0) (Lean.mkNatLit qN)
      let prf ← Lean.Meta.mkAppOptM ``v1_ipm_intro_ptsToQ_zero
        #[some deltaP, some deltaS, some q, some (Lean.mkStrLit "_v1acc"), some baseE, some rawE, some (Lean.mkNatLit qN)]
      v1AssignGoal g ty (v1MkNode deltaS (v1MkLeaf "_v1acc" r0)) q prf
  for step in [:qN] do
    let i := qN - 1 - step; let off := 16 * i; let tOff := (baseOff + off) % (2 ^ 64)
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let (ty, deltaP, deltaS, q) ← v1UnpackEnvs g
      let some (_, p1, rem1, hp1) ← v1PullEnv? deltaS (v1MatchPtsTo rootBase tOff ``Arm64.leBytes128)
        | Lean.throwError s!"v1_fold_raw: missing 16B chunk {i} at off {tOff}"
      let some (_, p2, rem2, hp2) ← v1PullEnv? rem1 (fun s _ => pure (s == "_v1acc")) | Lean.throwError "v1_fold_raw: missing _v1acc"
      let aE := p1.consumeMData.getAppArgs[0]!; let vE := p1.consumeMData.getAppArgs[2]!.consumeMData.getAppArgs[0]!.consumeMData
      let offE := Lean.mkNatLit off; let iE := Lean.mkNatLit i
      let ha ← v1ProveBvAddrEq aE (← Lean.Meta.mkAppM ``HAdd.hAdd #[baseE, v1Bv64 off])
      let targetV := Lean.mkApp2 (Lean.mkConst ``LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy.qChunk) rawE iE
      let hv ← proveWordEq vE targetV ``Arm64.word128OfBytesLE ``Arm64.leBytes128 ``AtomSep.word128OfBytesLE_leBytes128
      let heq ← Lean.Meta.mkAppOptM ``v1_ptsToQ_step_eq
        #[some baseE, some aE, some rawE, some (Lean.mkNatLit step), some iE, some offE, some vE, some (← Lean.Meta.mkEqRefl offE), some ha, some hv]
      let rNew := Lean.mkApp4 (Lean.mkConst ``LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy.ptsToQ) baseE rawE (Lean.mkNatLit (step + 1)) iE
      let prf ← Lean.Meta.mkAppOptM ``v1_ipm_fold_pair
        #[some deltaP, some deltaS, some rem1, some rem2, some p1, some p2, some rNew, some q,
          some (Lean.mkStrLit "_v1acc"), some hp1, some hp2, some heq]
      v1AssignGoal g ty (v1MkNode rem2 (v1MkLeaf "_v1acc" rNew)) q prf
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let (ty, deltaP, deltaS, q) ← v1UnpackEnvs g
    let qNE := Lean.mkNatLit qN
    let hk ← v1ProveDec (← Lean.Meta.mkAppM ``LT.lt #[qNE, ← Lean.Meta.mkAppM ``HPow.hPow #[Lean.mkNatLit 2, Lean.mkNatLit 59]])
    let rFinal := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) baseE (Lean.mkConst ``AtomSep.Dfrac.full) rawE
    let some (_, p1, rem1, hp1) ← v1PullEnv? deltaS (fun s _ => pure (s == "_v1acc")) | Lean.throwError "v1_fold_raw: missing final _v1acc"
    if !has8 then
      let heq ← Lean.Meta.mkEqSymm (← Lean.Meta.mkAppOptM ``LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy.ptsTo_eq_ptsToQ
        #[some baseE, some rawE, some qNE, some hk, some hlenE])
      let prf ← Lean.Meta.mkAppOptM ``v1_ipm_rewrite_spatial
        #[some deltaP, some deltaS, some rem1, some p1, some rFinal, some q, some (Lean.mkStrLit outName), some hp1, some heq]
      v1AssignGoal g ty (v1MkNode rem1 (v1MkLeaf outName rFinal)) q prf
    else
      let off8 := 16 * qN; let tOff8 := (baseOff + off8) % (2 ^ 64)
      let some (_, p2, rem2, hp2) ← v1PullEnv? rem1 (v1MatchPtsTo rootBase tOff8 ``Arm64.leBytes64)
        | Lean.throwError s!"v1_fold_raw: missing 8B tail at off {tOff8}"
      let a8E := p2.consumeMData.getAppArgs[0]!; let v8E := p2.consumeMData.getAppArgs[2]!.consumeMData.getAppArgs[0]!.consumeMData
      let off8E := Lean.mkNatLit off8
      let ha ← v1ProveBvAddrEq a8E (← Lean.Meta.mkAppM ``HAdd.hAdd #[baseE, v1Bv64 off8])
      let targetV8 := Lean.mkApp2 (Lean.mkConst ``LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy.u64At) rawE off8E
      let hv ← proveWordEq v8E targetV8 ``Arm64.word64OfBytesLE ``Arm64.leBytes64 ``AtomSep.word64OfBytesLE_leBytes64
      let heq ← Lean.Meta.mkAppOptM ``v1_ptsToQ_u64_finish_eq
        #[some baseE, some a8E, some rawE, some qNE, some off8E, some v8E, some (← Lean.Meta.mkEqRefl off8E), some ha, some hv, some hk, some hlenE]
      let prf ← Lean.Meta.mkAppOptM ``v1_ipm_fold_pair
        #[some deltaP, some deltaS, some rem1, some rem2, some p1, some p2, some rFinal, some q,
          some (Lean.mkStrLit outName), some hp1, some hp2, some heq]
      v1AssignGoal g ty (v1MkNode rem2 (v1MkLeaf outName rFinal)) q prf

local elab "v1_step_pure" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let (ty, deltaP, deltaS, q, args, op, restOps, env) ← v1UnpackWpOpsG g "v1_step_pure"
    let (``VDec.IR.Op.pure, #[pOpE, pArgsE]) := op.getAppFnArgs | Lean.throwError "v1_step_pure: not pure"
    let pOp ← Lean.Meta.whnf pOpE
    let mkI64 (n : Nat) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
      let v := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) (v1Bv64 n); pure (v, ← Lean.Meta.mkEqRefl v)
    let getI64Pair? (lE : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr × Option Nat × Option Nat)) := do
      let (``List.cons, #[_, a1, r1]) := (← Lean.Meta.whnf lE).getAppFnArgs | return none
      let (``List.cons, #[_, a2, _]) := (← Lean.Meta.whnf r1).getAppFnArgs | return none
      let (some i1, some i2) := (← Lean.Meta.getNatValue? a1, ← Lean.Meta.getNatValue? a2) | return none
      let (some v1, some v2) := (← v1EnvGet? env i1, ← v1EnvGet? env i2) | return none
      if !v1.isAppOf ``VDec.IR.Val.i64 || !v2.isAppOf ``VDec.IR.Val.i64 then return none
      let e1 := v1.getAppArgs[0]!.consumeMData; let e2 := v2.getAppArgs[0]!.consumeMData
      return some (e1, e2, (← Lean.Meta.getBitVecValue? e1).map (·.2.toNat), (← Lean.Meta.getBitVecValue? e2).map (·.2.toNat))
    let res? : Option (Lean.Expr × Lean.Expr) ← match pOp.getAppFnArgs with
      | (``VDec.IR.PureOp.const64, #[cE]) =>
        let v := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) cE; pure (some (v, ← Lean.Meta.mkEqRefl v))
      | (``VDec.IR.PureOp.allocaAddr, #[slotE, offIntE]) =>
        match (← Lean.Meta.whnf offIntE).getAppFnArgs with
        | (``Int.ofNat, #[nE]) =>
          if let some n ← Lean.Meta.getNatValue? nE then
            let baseE := Lean.mkApp args[4]! slotE
            if n == 0 then
              let h0 ← Lean.Meta.mkAppOptM ``v1_bv_add_z_eq #[some baseE, some (v1Bv64 0), some (← Lean.Meta.mkEqRefl (v1Bv64 0))]
              pure (some (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) baseE, ← Lean.Meta.mkCongrArg (Lean.mkConst ``VDec.IR.Val.i64) h0))
            else
              let v := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) (← v1MkBaseOff baseE n)
              pure (some (v, ← Lean.Meta.mkEqRefl v))
          else pure none
        | _ => pure none
      | (``VDec.IR.PureOp.or64, #[]) => match ← getI64Pair? pArgsE with
        | some (_, _, some b1, some b2) => pure (some (← mkI64 (b1 ||| b2)))
        | some (_, a2, some 0, none) => pure (some (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) a2, Lean.mkApp (Lean.mkConst ``v1_val_i64_or_zero_l) a2))
        | some (a1, _, none, some 0) => pure (some (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) a1, Lean.mkApp (Lean.mkConst ``v1_val_i64_or_zero_r) a1))
        | _ => pure none
      | (``VDec.IR.PureOp.and64, #[]) => match ← getI64Pair? pArgsE with
        | some (_, _, some b1, some b2) => pure (some (← mkI64 (b1 &&& b2))) | _ => pure none
      | (``VDec.IR.PureOp.sub64, #[]) => match ← getI64Pair? pArgsE with
        | some (_, _, some b1, some b2) => pure (some (← mkI64 ((b1 + 2 ^ 64 - b2) % (2 ^ 64)))) | _ => pure none
      | (``VDec.IR.PureOp.add64, #[]) => match ← getI64Pair? pArgsE with
        | some (_, _, some b1, some b2) => pure (some (← mkI64 ((b1 + b2) % (2 ^ 64))))
        | some (a1, a2, none, some b2) =>
          let (base, o1) ← v1SplitBaseOff a1; let resAddr ← v1MkBaseOff base ((o1 + b2) % (2 ^ 64))
          let hadd ← v1ProveBvAddrEq (← Lean.Meta.mkAppM ``HAdd.hAdd #[a1, a2]) resAddr
          pure (some (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) resAddr, ← Lean.Meta.mkCongrArg (Lean.mkConst ``VDec.IR.Val.i64) hadd))
        | some (a1, a2, some b1, none) =>
          let (base, o2) ← v1SplitBaseOff a2; let resAddr ← v1MkBaseOff base ((o2 + b1) % (2 ^ 64))
          let hadd ← v1ProveBvAddrEq (← Lean.Meta.mkAppM ``HAdd.hAdd #[a2, a1]) resAddr
          let hv ← Lean.Meta.mkAppOptM ``v1_val_i64_add_comm_eq #[some a1, some a2, some resAddr, some hadd]
          pure (some (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) resAddr, hv))
        | _ => pure none
      | _ => pure none
    let some (vE, hvE) := res? | Lean.throwError "v1_step_pure: fallback"
    let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) (Lean.mkConst ``VDec.IR.Val) vE env
    let newQ := v1MkWpOpsG args restOps newEnv
    let lemPrf ← Lean.Meta.mkAppOptM ``v1_wpOpsG_pure_eq
      (v1WpPrefix args restOps env ++ #[some pOpE, some pArgsE, some vE, some hvE])
    let prf ← Lean.Meta.mkAppOptM ``v1_conseq_goal #[some deltaP, some deltaS, some q, some newQ, some lemPrf]
    v1AssignGoal g ty deltaS newQ prf

local elab "v1_call_drop3 " hchkStx:term "," hspecStx:term "," hbndStx:term "," hctxId:ident "," hmId:ident "," hhId:ident " => " outId:ident : tactic => do
  let (hchkE, hspecE, hbndE) ← Lean.Elab.Tactic.withMainContext do
    pure (← Lean.Elab.Tactic.elabTerm hchkStx none, ← Lean.Elab.Tactic.elabTerm hspecStx none, ← Lean.Elab.Tactic.elabTerm hbndStx none)
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let (ty, deltaP, deltaS, q, args, op, restOps, env) ← v1UnpackWpOpsG g "v1_call_drop3"
    let (``VDec.IR.Op.call, #[symE, argIdxsE, _, _]) := op.getAppFnArgs | Lean.throwError "v1_call_drop3: not call"
    let (``List.cons, #[_, argIdxE, _]) := (← Lean.Meta.whnf argIdxsE).getAppFnArgs | Lean.throwError "v1_call_drop3: empty args"
    let hctxNm := hctxId.getId.toString; let hmNm := hmId.getId.toString
    let hhNm := hhId.getId.toString; let outNm := outId.getId.toString
    let some (_, pC, remP, hpC) ← v1PullEnv? deltaP (fun s _ => pure (s == hctxNm)) | Lean.throwError s!"v1_call_drop3: missing pers {hctxNm}"
    let some (_, pM, rem1, hs1) ← v1PullEnv? deltaS (fun s _ => pure (s == hmNm)) | Lean.throwError s!"v1_call_drop3: missing spatial {hmNm}"
    let some (_, pH, rem2, hs2) ← v1PullEnv? rem1 (fun s _ => pure (s == hhNm)) | Lean.throwError s!"v1_call_drop3: missing spatial {hhNm}"
    let some argIdx ← Lean.Meta.getNatValue? argIdxE | Lean.throwError "v1_call_drop3: bad argIdx"
    let some argValE ← v1EnvGet? env argIdx | Lean.throwError "v1_call_drop3: bad env"
    let lemPrf ← Lean.Meta.mkAppOptM ``v1_wpOpsG_call_drop3
      (v1WpPrefix args restOps env ++ #[some pC, none, some symE, some argIdxE,
        none, none, none, some pM, none, none, none,
        some hchkE, some hspecE, some (← Lean.Meta.mkEqRefl argValE), some hbndE])
    let wand := (← Lean.instantiateMVars (← Lean.Meta.whnf (← Lean.Meta.inferType lemPrf))).getAppArgs[0]!.consumeMData.getAppArgs[1]!.consumeMData
    let postE := wand.getAppArgs[0]!; let newQ := wand.getAppArgs[1]!
    let prf ← Lean.Meta.mkAppOptM ``v1_ipm_call_drop3
      #[some deltaP, some remP, some deltaS, some rem1, some rem2, some pC, some pM, some pH,
        some postE, some newQ, some q, some (Lean.mkStrLit outNm), some hpC, some hs1, some hs2, some lemPrf]
    v1AssignGoal g ty (v1MkNode rem2 (v1MkLeaf outNm postE)) newQ prf

local elab "v1_step_single" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let (ty, deltaP, deltaS, q, args, op, restOps, env) ← v1UnpackWpOpsG g "v1_step_single"
    let pfx := v1WpPrefix args restOps env
    let stepLoad (isQ : Bool) (idxE : Lean.Expr) : Lean.Elab.Tactic.TacticM Unit := do
      let some idx ← Lean.Meta.getNatValue? idxE | Lean.throwError "v1_step_single: bad idx"
      let some valE ← v1EnvGet? env idx | Lean.throwError "v1_step_single: bad env"
      let addr := valE.getAppArgs[0]!.consumeMData
      let (baseE, o1Nat) ← v1SplitBaseOff addr
      let some (n1, p1, rem1, hpull1) ← v1PullEnv? deltaS (v1MatchPtsTo baseE o1Nat (if isQ then ``Arm64.leBytes128 else ``Arm64.leBytes64))
        | Lean.throwError s!"v1_step_single: no load ptsTo at off {o1Nat}"
      let p1A := p1.consumeMData.getAppArgs
      let a1E := p1A[0]!; let dqE := p1A[1]!; let w1 := p1A[2]!.consumeMData.getAppArgs[0]!
      let lemPrf ← Lean.Meta.mkAppOptM (if isQ then ``v1_wpOpsG_loadQ_raw else ``v1_wpOpsG_load64_raw)
        (pfx ++ #[some idxE, some dqE, some w1, some a1E, some (← v1ProveBvAddrEq addr a1E)])
      let valCtor := if isQ then ``VDec.IR.Val.v128 else ``VDec.IR.Val.i64
      let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) (Lean.mkConst ``VDec.IR.Val) (Lean.mkApp (Lean.mkConst valCtor) w1) env
      let newQ := v1MkWpOpsG args restOps newEnv
      let prf ← Lean.Meta.mkAppOptM ``v1_ipm_step_uninit1
        #[some deltaP, some deltaS, some rem1, some p1, some p1, some newQ, some q, some (Lean.mkStrLit n1), some hpull1, some lemPrf]
      v1AssignGoal g ty (v1MkNode rem1 (v1MkLeaf n1 p1)) newQ prf
    let stepStore (isQ : Bool) (idxE valIdxE : Lean.Expr) : Lean.Elab.Tactic.TacticM Unit := do
      let some idx ← Lean.Meta.getNatValue? idxE | Lean.throwError "v1_step_single: bad idx"
      let some vIdx ← Lean.Meta.getNatValue? valIdxE | Lean.throwError "v1_step_single: bad valIdx"
      let some addrValE ← v1EnvGet? env idx | Lean.throwError "v1_step_single: bad env"
      let some vE ← v1EnvGet? env vIdx | Lean.throwError "v1_step_single: bad val"
      let addr := addrValE.getAppArgs[0]!.consumeMData; let w1 := vE.getAppArgs[0]!
      let (baseE, o1Nat) ← v1SplitBaseOff addr
      let need := if isQ then 16 else 8
      let some (n1, p, rem, hpull) ← v1PullEnv? deltaS (v1MatchUninitEq baseE o1Nat need)
        | Lean.throwError s!"v1_step_single: no ptsToUninit {need} at off {o1Nat}"
      let a1E := p.consumeMData.getAppArgs[0]!
      let hv1Goal ← Lean.Meta.mkEqRefl (if isQ then w1 else Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) w1)
      let lemPrf ← Lean.Meta.mkAppOptM (if isQ then ``v1_wpOpsG_storeQ_uninit_raw else ``v1_wpOpsG_store64_uninit_raw)
        (pfx ++ #[some idxE, some valIdxE, some w1, some a1E, some (← v1ProveBvAddrEq addr a1E), some hv1Goal])
      let r1 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) a1E (Lean.mkConst ``AtomSep.Dfrac.full)
        (Lean.mkApp (Lean.mkConst (if isQ then ``Arm64.leBytes128 else ``Arm64.leBytes64)) w1)
      let newQ := v1MkWpOpsG args restOps env
      let prf ← Lean.Meta.mkAppOptM ``v1_ipm_step_uninit1
        #[some deltaP, some deltaS, some rem, some p, some r1, some newQ, some q, some (Lean.mkStrLit n1), some hpull, some lemPrf]
      v1AssignGoal g ty (v1MkNode rem (v1MkLeaf n1 r1)) newQ prf
    match op.getAppFnArgs with
    | (``VDec.IR.Op.loadQ, #[idxE]) => stepLoad true idxE
    | (``VDec.IR.Op.load, #[wE, sE, o64E, idxE]) =>
      if (← Lean.Meta.whnf wE).getAppFn.constName! != ``Arm64.MemWidth.X64 ||
         (← Lean.Meta.whnf sE).getAppFn.constName! != ``Bool.false ||
         (← Lean.Meta.whnf o64E).getAppFn.constName! != ``Bool.true then
        Lean.throwError "v1_step_single: unsupported load"
      stepLoad false idxE
    | (``VDec.IR.Op.storeQ, #[idxE, valIdxE]) => stepStore true idxE valIdxE
    | (``VDec.IR.Op.store, #[wE, idxE, valIdxE]) =>
      if (← Lean.Meta.whnf wE).getAppFn.constName! != ``Arm64.MemWidth.X64 then
        Lean.throwError "v1_step_single: unsupported store"
      stepStore false idxE valIdxE
    | _ => Lean.throwError "v1_step_single: not single op"

local elab "v1_wp_steps" : tactic => do
  for _ in [:200] do
    let g ← Lean.Elab.Tactic.getMainGoal
    let nextKind : Nat ← g.withContext do
      let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
      let tyArgs := ty.getAppArgs
      if tyArgs.size < 4 then return 0
      let q ← Lean.Meta.whnfR tyArgs[tyArgs.size - 1]!.consumeMData
      if q.isAppOf ``VDec.V2.wpBlockG then return 1
      let (qNm, args) := q.getAppFnArgs
      if qNm != ``VDec.V2.wpOpsG || args.size < 8 then return 0
      let ops ← Lean.Meta.whnf args[5]!
      let (listNm, opArgs) := ops.getAppFnArgs
      if listNm == ``List.nil then return 2
      if opArgs.size < 2 then return 0
      let op ← Lean.Meta.whnf opArgs[1]!
      let (opNm, _) := op.getAppFnArgs
      if opNm == ``VDec.IR.Op.pure then return 3
      if opNm == ``VDec.IR.Op.undef64 then return 6
      if opNm == ``VDec.IR.Op.call || opNm == ``VDec.IR.Op.callIndirect then return 0
      if opNm == ``VDec.IR.Op.loadPair64 || opNm == ``VDec.IR.Op.loadPairQ ||
         opNm == ``VDec.IR.Op.storePair64 || opNm == ``VDec.IR.Op.storePairQ then return 4
      if opNm == ``VDec.IR.Op.loadQ || opNm == ``VDec.IR.Op.storeQ ||
         opNm == ``VDec.IR.Op.load || opNm == ``VDec.IR.Op.store then return 7
      return 5
    match nextKind with
    | 0 => break
    | 1 => Lean.Elab.Tactic.evalTactic (← `(tactic| wp_block))
    | 2 => Lean.Elab.Tactic.evalTactic (← `(tactic| wp_step)); break
    | 3 => Lean.Elab.Tactic.evalTactic (← `(tactic| first | v1_step_pure | wp_pure))
    | 6 => Lean.Elab.Tactic.evalTactic (← `(tactic| wp_undef))
    | 4 =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        first
          | v1_step_pair
          | (v1_carve_uninit; v1_step_pair)
          | wp_step))
    | 7 =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        first
          | v1_step_single
          | (v1_carve_uninit; v1_step_single)
          | wp_step
          | (v1_carve_uninit; wp_step)))
    | _ =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        first
          | wp_step
          | (v1_carve_uninit; wp_step)))

/-- Unpack a right-nested `∗`-chain of `n` chunks + trailing `emp` into individual IPM hypotheses. -/
local elab "v1_unpack_chain " h:ident n:num : tactic => do
  let count := n.getNat
  let mut cur := h
  for i in [:count] do
    let hi := Lean.mkIdent (Lean.Name.mkSimple s!"v1c_{h.getId.eraseMacroScopes}_{i}")
    let hnext := Lean.mkIdent (Lean.Name.mkSimple s!"v1r_{h.getId.eraseMacroScopes}_{i}")
    Lean.Elab.Tactic.evalTactic (← `(tactic| iDestruct $cur:ident as [$hi:ident $hnext:ident]))
    cur := hnext
  Lean.Elab.Tactic.evalTactic (← `(tactic| iClear $cur:ident))

private theorem v1_cut_wand (P Q : SepProp) : (P ∗ (P -∗ Q)) ⊢ Q := by
  rw [AtomSep.sepConj_comm]
  exact AtomSep.sepImp_elim (Entails.refl (P -∗ Q))

private theorem v1_cut_wand_eq {P P' Q : SepProp} (h : P = P') : (P' ∗ (P -∗ Q)) ⊢ Q := by
  rw [← h]; exact v1_cut_wand P Q

local macro "iAssert" "(" p:term ")" "with" "[" hs:ident* "]" "as" h:ipat : tactic =>
  `(tactic| (iApply (v1_cut_wand $p _); iSplitL [$hs*]; rotate_left; iIntros $h:ipat; rotate_right))

private theorem v1_word0_add2_eq_iff {cur : Option V1State.InnerState} {w0 : BitVec 64}
    (hspec : V1Word0Spec cur w0) :
    (w0 + 2#64 == 0#64) = true ↔ cur = none := by
  cases cur with
  | none =>
    dsimp only [V1Word0Spec] at hspec; subst hspec; simp [nicheMinus2Word]
  | some st =>
    dsimp only [V1Word0Spec] at hspec
    cases st <;> dsimp only [ProtoMergeV1Vec.v1TagWord] at hspec
    all_goals first
      | (subst hspec; simp only [beq_iff_eq]; exact ⟨fun h => absurd h (by decide), fun h => nomatch h⟩)
      | (simp only [beq_iff_eq]; exact ⟨fun h => absurd h hspec.1, fun h => nomatch h⟩)

private theorem v1_word0_eq_tag_isSome {cur : Option V1State.InnerState} {w0 tagW : BitVec 64}
    (hspec : V1Word0Spec cur w0) (hcs_sle : tagW.sle 0x800000000000000a#64 = true)
    (heq : w0 = tagW) : ∃ st, cur = some st ∧ ProtoMergeV1Vec.v1TagWord st = some tagW := by
  subst heq
  cases cur with
  | none =>
    dsimp only [V1Word0Spec] at hspec; subst hspec; exact absurd hcs_sle (by decide)
  | some st =>
    dsimp only [V1Word0Spec] at hspec
    rcases htw : ProtoMergeV1Vec.v1TagWord st with _ | tw
    · rw [htw] at hspec; exact absurd hcs_sle (by rw [hspec.2]; decide)
    · rw [htw] at hspec; subst hspec; exact ⟨st, rfl, htw⟩

private theorem v1_word0_cs_sle_iff {cur : Option V1State.InnerState} {w0 : BitVec 64}
    (hspec : V1Word0Spec cur w0) (hne_none : cur ≠ none) :
    w0.sle 0x800000000000000a#64 = false ↔ ∃ v, cur = some (.ct1Sampled v) := by
  cases cur with
  | none => exact absurd rfl hne_none
  | some st =>
    dsimp only [V1Word0Spec] at hspec
    cases st <;> dsimp only [ProtoMergeV1Vec.v1TagWord] at hspec
    all_goals first
      | (subst hspec; constructor <;> intro h <;> first | exact absurd h (by decide) | (rcases h with ⟨_, h⟩; cases h))
      | (exact ⟨fun _ => ⟨_, rfl⟩, fun _ => hspec.2⟩)

private theorem v1_tag_ge60_not_range {keyVal : BitVec 64}
    (hhi : keyVal >>> 32 = 0#64) (hge : 96#64 ≤ keyVal) :
    (((keyVal.truncate 32) >>> 3 ≥ 1#32) && ((keyVal.truncate 32) >>> 3 ≤ 11#32)) = false := by
  have h12 : ¬ ((keyVal.truncate 32) >>> 3 ≤ 11#32) := by bv_omega
  simp [h12]

private theorem v1_tag_cases_lt60 {keyVal : BitVec 64}
    (hhi : keyVal >>> 32 = 0#64) (hne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32)
    (hlt : ¬ (96#64 ≤ keyVal)) :
    let t := (keyVal.truncate 32) >>> 3
    t = 1#32 ∨ t = 2#32 ∨ t = 3#32 ∨ t = 4#32 ∨ t = 5#32 ∨ t = 6#32 ∨
      t = 7#32 ∨ t = 8#32 ∨ t = 9#32 ∨ t = 10#32 ∨ t = 11#32 := by
  dsimp only
  have hbounds : 1 ≤ ((keyVal.truncate 32) >>> 3).toNat ∧ ((keyVal.truncate 32) >>> 3).toNat ≤ 11 := by bv_omega
  have hdisj : ((keyVal.truncate 32) >>> 3).toNat = 1 ∨ ((keyVal.truncate 32) >>> 3).toNat = 2 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 3 ∨ ((keyVal.truncate 32) >>> 3).toNat = 4 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 5 ∨ ((keyVal.truncate 32) >>> 3).toNat = 6 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 7 ∨ ((keyVal.truncate 32) >>> 3).toNat = 8 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 9 ∨ ((keyVal.truncate 32) >>> 3).toNat = 10 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 11 := by omega
  rcases hdisj with h | h | h | h | h | h | h | h | h | h | h <;>
    repeat (first | (left; exact BitVec.eq_of_toNat_eq (by simpa using h)) | (exact BitVec.eq_of_toNat_eq (by simpa using h)) | right)

private theorem cap_add1_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by bv_omega

private theorem cap_add2_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 2#64 ≠ 0#64 := by bv_omega

private theorem cap_add2_not_lt2 {cap : Nat} (hcap : cap < 2 ^ 63) :
    ¬ (BitVec.ofNat 64 cap + 2#64 < 2#64) := by bv_omega

private theorem ofNat_eq_zero_of_lt64 {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have h1 := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h1; exact h1

local macro "v1_emit_b5_err" kind:num curBs:term "," errCode:num "," tailBs:term ","
    mErr:term "," pa:term "," sa:term "," hmm:ident "," hp:term "," hs:term "," hpa:term "," hsa:term : tactic => do
  let mkI := Lean.mkIdent
  let v_deps := mkI `deps; let v_ab := mkI `ab; let v_hab0 := mkI `hab0; let v_e := mkI `e
  let v_bp := mkI `bufPtrPtr; let v_sp := mkI `slicePtr; let v_dp := mkI `dataPtr; let v_bs := mkI `bs
  let v_b5 := mkI `v1_b5_err
  let hcurW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $(mkI `hcur):ident)
  let ha704W : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $(mkI `ha704):ident)
  let split48 ← if kind.getNat == 0 then
      `(tactic| (iDestruct (Entails.of_eq (uninit_48_for_err8 ($v_ab 0 + 224#64))) with [ha48] as [ha8 ha40]))
    else `(tactic| (iDestruct (Entails.of_eq (uninit_48_for_err16 ($v_ab 0 + 224#64))) with [ha48] as [ha8 [ha8b ha32]]))
  let finish ← if kind.getNat == 0 then
      `(tactic| (dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]; iFrame; iApply (ptsTo_nil_intro _); try iPureIntro))
    else `(tactic| (rw [length_leBytes64]; iFrame))
  `(tactic| (
    iMod (forget_subCursor_v2 $v_bp $v_sp $v_dp $v_bs $curBs) with [$hcurW] as [hbp' hsp']
    iDestruct (Entails.of_eq (uninit_704_for_err ($v_ab 0))) with [$ha704W] as [ha0 [ha48 ha272]]
    $split48:tactic
    pm_norm_err_addrs; wp_steps; wp_jump
    iApply ($v_b5 $v_deps rfl .lengthDelimited $mErr $errCode (by decide) $tailBs (by simp) $pa $sa $v_e $v_hab0 $hmm $hp $hs $hpa $hsa)
    $finish:tactic))

/-! ### Shared Exit Blocks (`B6`, `B5`, `B131`, `B114`, `B113`, `B112`) -/

section V1StateCore

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
  {msg : V1State} {bs : List (BitVec 8)}
  {physAvail slotsAvail : Nat} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}

private theorem v1_b6_ok (msg' : V1State) (cur : List (BitVec 8)) (curPhys curSlots : Nat)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .ok (msg', cur))
    (hpa' : physAvail - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited () msg bs 100 ≤ curPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited () msg bs 100 ≤ curSlots) :
    (ctx ∗ ptsToUninit (ab 0) 704 ∗ V1StatePBOwn block msgPtr .full msg' ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
      ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 6 [.i64 0#64] := by
  iStart as [#hctx ha hm hbuf hd hh]
  wp_steps; wp_ret; iApply (pm_ret_ok (pa := curPhys) (sa := curSlots) hmm hpa' hsa'); iFrame

private theorem v1_b6_err (hlin : mode = .linear) (wt : WireType) (mErr : V1State)
    (boxPtr : BitVec 64) (k : Nat) (hk : k ≤ 4) (pa' sa' : Nat) (e : DecodeErr)
    (hmm : mergeMessage V1State.mergeField wt msg bs 100 = .error e)
    (hpa' : physAvail - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () msg bs 100 ≤ pa')
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () msg bs 100 ≤ sa') :
    (ctx ∗ ptsToUninit (ab 0) 704 ∗ V1StatePBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr k ∗ heap pa' sa') ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      wt 6 [.i64 boxPtr] := by
  subst hlin; iStart as [#hctx ha hm hb hs hd herr hh]
  iDestruct (prostDecodeErrOwn_mono block boxPtr hk) with [herr] as herr4
  wp_steps; wp_ret; iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm hpa' hsa'); iFrame

private theorem v1_b5_err (hlin : mode = .linear) (wt : WireType) (mErr : V1State)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 704 ≤ 2 ^ 64)
    (hmm : mergeMessage V1State.mergeField wt msg bs 100 = .error e)
    (hp_e : deps.codec.errPhys ≤ pa) (hs_e : deps.codec.errSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () msg bs 100 ≤ pa - deps.codec.errPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () msg bs 100 ≤ sa - deps.codec.errSlots) :
    (ctx ∗ ptsToUninit (ab 0) 224 ∗ ptsToUninit (ab 0 + 224#64) 8 ∗
      ptsTo (ab 0 + 232#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (224 + (8 + tailBs.length))) (40 - tailBs.length) ∗
      ptsToUninit (ab 0 + 272#64) 432 ∗ V1StatePBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      wt 5 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  subst hlin
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hstk := deps.codec.baseCalleeStack_bounds; have hcb := deps.calleeStackU_bounds
  have hab224 : (ab 0 + 224#64).toNat + 48 ≤ 2 ^ 64 := add_bnd_v2 (off := 224) (sz := 48) (by omega)
  have hchk : (v1Cfg pl (v1Mcs deps)).checkCall (some 2) 1 1 (CallSig.c 1 1 (32 + deps.codec.allocStack) .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 2 1 1 (32 + deps.codec.allocStack)
      (hstk := by dsimp only [v1Mcs]; have := hcb.2.2.2.1 rfl; omega)
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
  have hkt := pm_errKind_tail_ok k hk tailBs ht
  have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps.codec rfl (ab 0 + 224#64) init 0 pa sa)
  rw [show pl.symAddr Defs.extProstDecodeErrorFromSym = (v1Cfg pl (v1Mcs deps)).symAddr 2 from rfl] at hspec
  iStart as [#hctx ha0 h8 htail hrem ha272 hm hb hs hd hh]
  wp_steps
  pm_do_errFrom hctx, hspec, (prostErrFromUninitV2Spec heap block (ab 0 + 224#64) init 0 pa sa deps.codec.allocStack),
    (ab 0 + 224#64), (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
    [h8 htail hrem hh], ⟨rfl, hab224, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
  wp_steps; wp_jump
  iDestruct (uninit_704_rejoin_err (ab 0)) with [ha0 ha48' ha272] as ha704
  iApply (v1_b6_err deps rfl wt mErr retF 0 (by decide) (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm (by omega) (by omega))
  iFrame

private theorem v1_b131_err (mErr : V1State) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 704 ∗ heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 131 [.i64 boxPtr] := by
  rcases herr with ⟨rfl, hmm, hp_s, hs_s, hpa', hsa'⟩
  have hstk := deps.codec.baseCalleeStack_bounds; have hcb := deps.calleeStackU_bounds
  have hchk : (v1Cfg pl (v1Mcs deps)).checkCall (some 1) 5 0 (CallSig.c 5 0 (176 + Nat.max deps.codec.allocStack deps.codec.reallocStack) .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 1 5 0
      (176 + Nat.max deps.codec.allocStack deps.codec.reallocStack) (hstk := by dsimp only [v1Mcs]; have := hcb.2.2.2.1 rfl; omega)
  let entry : ProstStackEntry := ⟨(v1Cfg pl (v1Mcs deps)).symAddr 25, 7#64, (v1Cfg pl (v1Mcs deps)).symAddr 26, 11#64⟩
  have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps.codec rfl (ab 0 + 224#64) boxPtr entry 3 pa sa)
  rw [show pl.symAddr Defs.extProstDecodeErrorPushSym = (v1Cfg pl (v1Mcs deps)).symAddr 1 from rfl] at hspec
  dsimp only [V1ErrRes]
  iStart as [#hctx ha704 hh hm hb hs hd herrP]
  iDestruct (Entails.of_eq (uninit_704_for_err (ab 0))) with [ha704] as [ha0 [ha48 ha272]]
  iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 224#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
  pm_norm_err_addrs; wp_steps
  pm_do_errPush hctx, hspec,
    (prostErrPushWrapV2Spec heap block (ab 0 + 224#64) boxPtr entry 3 pa sa deps.codec.allocStack deps.codec.reallocStack),
    (ab 0 + 224#64), boxPtr, [ha8 ha40 herrP hh], ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_s, hs_s⟩ => pa' sa' hpe ha48' herr' hh'
  wp_jump
  iDestruct (uninit_704_rejoin_err (ab 0)) with [ha0 ha48' ha272] as ha704'
  iApply (v1_b6_err deps rfl .lengthDelimited mErr boxPtr 4 (by decide) pa' sa' e hmm (by omega) (by omega)); iFrame

section V1LoopScope
variable (rest0 : List (BitVec 8)) (len : BitVec 64)

private theorem v1_b114_ok (cur nextCur : List (BitVec 8)) (nextM : V1State) (nextP nextS : Nat)
    (hok : V1OkStep deps msg bs rest0 len physAvail slotsAvail cur nextM nextCur nextP nextS)
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur) :
    (ctx ∗ ptsToUninit (ab 0) 704 ∗ V1StatePBOwn block msgPtr .full nextM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗ heap nextP nextS) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 114 (v1B114Args pl msgPtr bufPtrPtr slicePtr 0#64 rest0 len) := by
  iStart as [#hctx ha hm hcur hd hh]
  wp_steps; wp_branch hnz
  · exfalso; simp at hnz
  · wp_steps; wp_jump; iApply (hih nextM nextCur nextP nextS hok); iFrame

private theorem v1_b114_err (mErr : V1State) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 704 ∗ heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 114 (v1B114Args pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  dsimp only [V1ErrRes]
  iStart as [#hctx ha hh hm hb hs hd herrP]
  iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := boxPtr) (k := 3)) with [herrP] as [%hne0 herrP]
  wp_steps; wp_branch hnz
  · iApply (v1_b131_err deps mErr boxPtr herr); dsimp only [V1ErrRes]; iFrame
  · exfalso; exact hne0 (by simpa using hnz)

private theorem v1_b113_err (mErr : V1State) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 704 ∗ heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 113
      [.i64 boxPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr,
       .i64 msgPtr, .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 nicheMinus2Word] := by
  iStart as [#hctx ha hh hres]
  wp_steps; wp_jump; iApply (v1_b114_err deps rest0 len mErr boxPtr herr); iFrame

private theorem v1_b112_err (mErr : V1State) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 704 ∗ heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 112
      [.i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 boxPtr, .i64 slicePtr,
       .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr] := by
  iStart as [#hctx ha hh hres]
  wp_steps; wp_jump; iApply (v1_b113_err deps rest0 len mErr boxPtr herr); iFrame

/-! ## 3. Error-Drop Helpers (`ESCR`, `HS`, `KS`/`CR`, `NHR`, `HR`, `ERCS`, `KU`, `C2S`, `CA`, `CS`) -/

private theorem v1_drop_one_byteVec (p : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜cap < 2 ^ 63 ∧ bs.length ≤ cap ∧
          (cap ≠ 0 → bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64)⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) := by
  dsimp only [SpqrByteVecOwn, ↓reduceIte]
  iStart as ⟨%cap, %bufPtr, %hp, hcap, hptr, hlen, hrest⟩
  iExists cap; iExists bufPtr; iSplit; { exact ⟨hp.2.2.1, hp.2.1, fun _ => ⟨hp.2.2.2.1, hp.2.2.2.2⟩⟩ }; iFrame

private theorem v1_byteVec_hdr24_to_uninit_at (base : BitVec 64) (off : Nat) (c ptr l : BitVec 64) :
    (ptsToU64 (base + BitVec.ofNat 64 off) .full c ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 8)) .full ptr ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full l) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 24 := by
  have h8 : base + BitVec.ofNat 64 (off + 8) = (base + BitVec.ofNat 64 off) + 8#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h16 : base + BitVec.ofNat 64 (off + 16) = (base + BitVec.ofNat 64 off) + 16#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h8, h16]; iStart as [hc hp hl]
  iMod (ptsToU64_to_uninit_v2 (base + BitVec.ofNat 64 off) c) with [hc] as u0
  iMod (ptsToU64_to_uninit_v2 ((base + BitVec.ofNat 64 off) + 8#64) ptr) with [hp] as u1
  iMod (ptsToU64_to_uninit_v2 ((base + BitVec.ofNat 64 off) + 16#64) l) with [hl] as u2
  iDestruct (uninit_rejoin_at (base + BitVec.ofNat 64 off) 8 8 (by decide)) with [u0 u1] as u01
  iDestruct (uninit_rejoin_at (base + BitVec.ofNat 64 off) 16 8 (by decide)) with [u01 u2] as u24; iFrame

private theorem v1_byteVec_buf_to_uninit (bufPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit bufPtr cap := by
  iStart as [hb hu]
  iMod (ptsTo_raw_to_uninit bufPtr bs rfl) with [hb] as hu0
  have hm := ptsToUninit_merge_step (base := bufPtr) (m := bs.length) (n := cap - bs.length) (by omega)
  rw [show bs.length + (cap - bs.length) = cap by omega] at hm
  iDestruct (Entails.of_eq hm) with [hu0 hu] as hall; iFrame

private theorem v1_niche_none_to_uninit_at (base : BitVec 64) (off : Nat) (w : BitVec 64)
    (tail : List (BitVec 8)) (sz : Nat) (htail : tail.length = sz - 8) (h8 : 8 ≤ sz) (hsz : sz ≤ 2 ^ 64) :
    (ptsToU64 (base + BitVec.ofNat 64 off) .full w ∗ ptsTo (base + BitVec.ofNat 64 (off + 8)) .full tail) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) sz := by
  rw [show base + BitVec.ofNat 64 (off + 8) = (base + BitVec.ofNat 64 off) + 8#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  iStart as [hw ht]
  iMod (ptsToU64_to_uninit_v2 (base + BitVec.ofNat 64 off) w) with [hw] as u0
  iMod (ptsTo_raw_to_uninit ((base + BitVec.ofNat 64 off) + 8#64) tail htail) with [ht] as u1
  have hm := ptsToUninit_merge_step (base := base + BitVec.ofNat 64 off) (m := 8) (n := sz - 8) (by omega)
  rw [show 8 + (sz - 8) = sz by omega] at hm
  iDestruct (Entails.of_eq hm) with [u0 u1] as hall; iFrame

private theorem uninit_rejoin_off (base : BitVec 64) (off a b : Nat) (hab : a + b ≤ 2 ^ 64) :
    (ptsToUninit (base + BitVec.ofNat 64 off) a ∗ ptsToUninit (base + BitVec.ofNat 64 (off + a)) b) ⊢
      ptsToUninit (base + BitVec.ofNat 64 off) (a + b) := by
  rw [show base + BitVec.ofNat 64 (off + a) = (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 a by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact uninit_rejoin_at (base + BitVec.ofNat 64 off) a b hab

private theorem v1_polyenc_peek_word0 (p : BitVec 64) (enc : PolynomialEncoder) :
    PolynomialEncoderPBOwn block p .full enc ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        (ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) -∗ PolynomialEncoderPBOwn block p .full enc) := by
  dsimp only [PolynomialEncoderPBOwn, Defs.ProtoPolyEncoderOwn, SpqrNestedByteVecOwn]
  iStart as ⟨%pad, %hbp, ⟨%cap, %bptr, %hcp, hcap, hptr, hlen, hrest⟩, hpolys, hidx, hpad⟩
  iExists cap; iSplit; { exact (by omega : cap < 2 ^ 63) }
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap] as hcap_r
  iSplitL [hcap_r]; { iExact hcap_r }
  iIntros hcap_r; iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hcap_r] as hcap
  iExists pad; iSplit; { exact hbp }
  iSplitL [hcap hptr hlen hrest]; · iExists cap; iExists bptr; iSplit; { exact hcp }; iFrame
  · iFrame

private theorem v1_uc_cser_peek_word0 (p : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) :
    UnchunkedCt1SentEkReceivedPBOwn block p .full u ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        (ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) -∗ UnchunkedCt1SentEkReceivedPBOwn block p .full u) := by
  dsimp only [UnchunkedCt1SentEkReceivedPBOwn, SpqrByteVecOwn]
  iStart as ⟨%hbu, ⟨%cap, %bptr, %hcp, hcap, hptr, hlen, hrest⟩, hek, hct1, hauth, hep⟩
  iExists cap; iSplit; { exact hcp.2.2.1 }
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap] as hcap_r
  iSplitL [hcap_r]; { iExact hcap_r }
  iIntros hcap_r; iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hcap_r] as hcap
  iSplit; { exact hbu }
  iSplitL [hcap hptr hlen hrest]; · iExists cap; iExists bptr; iSplit; { exact hcp }; iFrame
  · iFrame

private theorem v1_polydec_tail_to_uninit_at (base : BitVec 64) (off : Nat) (a b : BitVec 32)
    (c : BitVec 8) (pad : List (BitVec 8)) (hpad : pad.length = 7) :
    (AtomSep.ptsToU32 (base + BitVec.ofNat 64 (off + 24)) .full a ∗
      AtomSep.ptsToU32 (base + BitVec.ofNat 64 (off + 28)) .full b ∗
      AtomSep.ptsToU8 (base + BitVec.ofNat 64 (off + 32)) .full c ∗
      ptsTo (base + BitVec.ofNat 64 (off + 33)) .full pad) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 (off + 24)) 16 := by
  let p := base + BitVec.ofNat 64 off
  have h24 : base + BitVec.ofNat 64 (off + 24) = p + 24#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h28 : base + BitVec.ofNat 64 (off + 28) = p + 28#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h32 : base + BitVec.ofNat 64 (off + 32) = p + 32#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h33 : base + BitVec.ofNat 64 (off + 33) = p + 33#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h24, h28, h32, h33]; iStart as [ha hb hc hp]; unfold AtomSep.ptsToU32 AtomSep.ptsToU8
  iMod (ptsTo_raw_to_uninit (p + 24#64) (Arm64.leBytes32 a) (AtomSep.length_leBytes32 a)) with [ha] as ua
  iMod (ptsTo_raw_to_uninit (p + 28#64) (Arm64.leBytes32 b) (AtomSep.length_leBytes32 b)) with [hb] as ub
  iMod (ptsTo_raw_to_uninit (p + 32#64) [c] rfl) with [hc] as uc
  iMod (ptsTo_raw_to_uninit (p + 33#64) pad hpad) with [hp] as up
  iDestruct (uninit_rejoin_off p 24 4 4 (by decide)) with [ua ub] as uab
  iDestruct (uninit_rejoin_off p 32 1 7 (by decide)) with [uc up] as ucp
  iDestruct (uninit_rejoin_off p 24 8 8 (by decide)) with [uab ucp] as u16; iFrame

local macro "v1_free_bv" capVar:ident ptrVar:ident bsTerm:term "," hcpTerm:term "," hrHyp:ident ","
    paTerm:term "," saTerm:term "," hhHyp:ident "," contTac:tactic : tactic => do
  let v_deps := Lean.mkIdent `deps; let v_pl := Lean.mkIdent `pl
  let v_heap := Lean.mkIdent `heap; let v_block := Lean.mkIdent `block
  let v_hctx := Lean.mkIdent `hctx
  let hhP : Lean.TSyntax `ipat ← `(ipat| $hhHyp:ident)
  `(tactic| (
    wp_branch hzr_bv
    · have hc0 : $capVar = 0 := ofNat_eq_zero_of_lt64 (by omega) (by simpa using hzr_bv)
      simp only [hc0, ↓reduceIte]
      $contTac:tactic
    · have hc_ne : $capVar ≠ 0 := fun h => by subst h; simp at hzr_bv
      simp only [hc_ne, ↓reduceIte]
      iDestruct $hrHyp:ident as [hb_bv [hu_bv hblk_bv]]
      have hspec_bv := fnSpecAt_freeBlockNoRefund (($v_deps).codec.dealloc_ok rfl $ptrVar $capVar $paTerm $saTerm)
      rw [show ($v_pl).symAddr Defs.extRustDeallocSym = (v1Cfg $v_pl (v1Mcs $v_deps)).symAddr 0 from rfl] at hspec_bv
      iMod (v1_byteVec_buf_to_uninit $ptrVar $bsTerm $capVar ($hcpTerm).2.1 ($hcpTerm).1) with [hb_bv hu_bv] as hu_bv_all
      pm_call_free $v_hctx, hspec_bv,
        (freeBlockNoRefundV2Spec $v_heap $v_block $ptrVar $capVar $paTerm $saTerm ($v_deps).codec.freeStack),
        [hu_bv_all hblk_bv $hhHyp], ⟨rfl, (($hcpTerm).2.2 hc_ne).1⟩ => $hhP
      wp_jump
      $contTac:tactic))

local macro "v1_drop_opt_niche" kind:num off:num offBV:term:max optTerm:term "," paVar:ident "," saVar:ident ","
    habSub:ident "," hsub:ident "," hctx:ident "," hh:ident "=>" huOut:ident paOut:ident hpaOut:ident ";" contTac:tactic : tactic => do
  let hsubW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $hsub:ident)
  let huOutP : Lean.TSyntax `ipat ← `(ipat| $huOut:ident)
  let paP : Lean.TSyntax `ipat ← `(ipat| %$paOut:ident)
  let hpaP : Lean.TSyntax `ipat ← `(ipat| %$hpaOut:ident)
  let hhP : Lean.TSyntax `ipat ← `(ipat| $hh:ident)
  let v_ab := Lean.mkIdent `ab; let v_deps := Lean.mkIdent `deps
  let v_pl := Lean.mkIdent `pl; let v_heap := Lean.mkIdent `heap; let v_block := Lean.mkIdent `block
  let k := kind.getNat
  let szLit := Lean.Syntax.mkNumLit (if k == 0 then "56" else "128")
  let symLit := Lean.Syntax.mkNumLit (if k == 0 then "4" else "10")
  let optOwn ← match k with
    | 0 => `(ident| OptPolyEncoderPBOwn)
    | 1 => `(ident| OptUnchunkedCt1SentEkReceivedPBOwn)
    | _ => `(ident| OptUnchunkedCt1SentPBOwn)
  let peekLem ← if k == 0 then `(ident| v1_polyenc_peek_word0) else `(ident| v1_uc_cser_peek_word0)
  let dropFld ← if k == 0 then `(ident| drop_poly_enc_ok) else `(ident| drop_unchunked_cser_ok)
  let dropAtom ← if k == 0 then `(ident| dropPolyEncoderPbAtom) else `(ident| dropUnchunkedCt1SentEkReceivedPbAtom)
  let fullOwn ← if k == 0 then `(ident| PolynomialEncoderPBOwn) else `(ident| UnchunkedCt1SentEkReceivedPBOwn)
  let stkFld ← if k == 0 then `(ident| dropPolyEncStack) else `(ident| dropChunkedStack)
  let somePrep ← match k with
    | 2 => `(tactic| (rw [unchunkedCt1Sent_eq_ct1SentEkReceived] at *
                      let v' : V1State.Unchunked.Ct1SentEkReceived := { es := v.hdr, ek := v.es, ct1 := v.ct1, auth := v.auth, epoch := v.epoch }))
    | _ => `(tactic| (let v' := v))
  `(tactic| (
    rcases hopt_c : $optTerm with _ | v
    · dsimp only [$optOwn:ident]; iDestruct $hsub:ident as ⟨%t, %ht, hw, htl⟩
      iDestruct (ptsToU64_to_raw ($v_ab 0 + $offBV) vecNoneNicheWord) with [hw] as hw_r
      wp_steps; wp_branch heq
      · iDestruct (raw_to_ptsToU64 ($v_ab 0 + $offBV) vecNoneNicheWord) with [hw_r] as hw
        iMod (v1_niche_none_to_uninit_at ($v_ab 0) $off vecNoneNicheWord t $szLit ht.2 (by decide) (by decide)) with [hw htl] as $huOutP
        let $paOut := $paVar; have $hpaOut : $paVar ≤ $paOut := Nat.le_refl _
        $contTac:tactic
      · exfalso; simp [vecNoneNicheWord] at heq
    · dsimp only [$optOwn:ident]; $somePrep:tactic
      iDestruct ($peekLem ($v_ab 0 + $offBV) v') with [$hsubW] as ⟨%cap, %hcap, hcap_r, hsub_re⟩
      wp_steps; wp_branch heq
      · exfalso; exact cap_add1_ne_zero hcap (by simpa using heq)
      · iApplyWand hsub_re hcap_r as hsub_full
        have hspec_d := fnSpecAt_atom_add_zero (fnSpecAt_dropGlue (($v_deps).$dropFld rfl ($v_ab 0 + $offBV) v' $paVar $saVar))
        rw [show ($v_pl).atomAddr ($dropAtom).id + 0#64 = (v1Cfg $v_pl (v1Mcs $v_deps)).symAddr $symLit from rfl] at hspec_d
        pm_call_drop $hctx, hspec_d,
          (dropGlueV2Spec $v_heap ($v_ab 0 + $offBV) $szLit ($fullOwn $v_block ($v_ab 0 + $offBV) .full v') $paVar $saVar ($v_deps).$stkFld),
          [hsub_full $hh], ⟨rfl, $habSub⟩ => hpost_d
        iDestruct hpost_d as ⟨$paP, $hpaP, $huOutP, $hhP⟩
        wp_jump; $contTac:tactic))

local macro "v1_drop_opt_pd" off:num offBV:term:max off8:num off24:num off40:num remSz:num dropPdThm:ident
    optTerm:term "," hpaLe:term "," haPre:ident "," hpd:ident "," haPost:ident : tactic => do
  let haPreW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $haPre:ident)
  let haPostW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $haPost:ident)
  let v_ab := Lean.mkIdent `ab; let v_deps := Lean.mkIdent `deps
  let v_rest0 := Lean.mkIdent `rest0; let v_len := Lean.mkIdent `len
  let v_hab0 := Lean.mkIdent `hab0; let v_curM := Lean.mkIdent `curM
  let v_boxPtr := Lean.mkIdent `boxPtr; let v_herr := Lean.mkIdent `herr
  `(tactic| (
    rcases hpd_c : $optTerm with _ | dec
    · dsimp only [OptPolyDecoderPBOwn]; iDestruct $hpd:ident as ⟨%t, %ht, hw, htl⟩
      iDestruct (ptsToU64_to_raw ($v_ab 0 + $offBV) vecNoneNicheWord) with [hw] as hw_r
      wp_steps; wp_branch heq
      · iDestruct (raw_to_ptsToU64 ($v_ab 0 + $offBV) vecNoneNicheWord) with [hw_r] as hw
        iMod (v1_niche_none_to_uninit_at ($v_ab 0) $off vecNoneNicheWord t 40 ht.2 (by decide) (by decide)) with [hw htl] as hu40
        iDestruct (uninit_rejoin_at ($v_ab 0) $off 40 (by decide)) with [$haPreW hu40] as ha_l
        iDestruct (uninit_rejoin_at ($v_ab 0) $off40 $remSz (by decide)) with [ha_l $haPostW] as ha704
        iApply (v1_b113_err $v_deps $v_rest0 $v_len $v_curM $v_boxPtr (($v_herr).mono_phys $hpaLe)); iFrame
      · exfalso; simp [vecNoneNicheWord] at heq
    · dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
      iDestruct $hpd:ident as ⟨%pad, %hbpd, ⟨%ocap, %obuf, %hocp, hcap, hptr, hlen, hrest⟩, ht1, ht2, ht3, ht4⟩
      iDestruct (ptsToU64_to_raw ($v_ab 0 + $offBV) (BitVec.ofNat 64 ocap)) with [hcap] as hcap_r
      wp_steps; wp_branch heq
      · exfalso; exact cap_add1_ne_zero (by omega : ocap < 2 ^ 63) (by simpa using heq)
      · iMod (ptsTo_u64_to_uninit ($v_ab 0 + $offBV) (BitVec.ofNat 64 ocap)) with [hcap_r] as hu8
        iDestruct (v1_uninit_rejoin_eq ($v_ab 0) $off 8 $off8 (by decide) (by decide)) with [$haPreW hu8] as ha_p8
        iMod (v1_polydec_tail_to_uninit_at ($v_ab 0) $off _ _ _ pad hbpd.2) with [ht1 ht2 ht3 ht4] as hu16
        iDestruct (uninit_rejoin_off ($v_ab 0) $off24 16 $remSz (by decide)) with [hu16 $haPostW] as ha_tail
        iApply ($dropPdThm $v_deps $v_rest0 $v_len $v_hab0 $v_curM dec $v_boxPtr ocap obuf
          hocp.2.2.1 hocp.2.1 (fun _ => hocp.2.2.2.1) (fun _ => hocp.2.2.2.2.2) (($v_herr).mono_phys $hpaLe)); v1_norm_addrs; iFrame))

set_option linter.unusedVariables false in
local macro "def_v1_drop_direct" thmName:ident bid:num dropSym:num dropField:ident
    sz:num subTy:term:max subOwn:ident isIcf:num : command => do
  let d := Lean.mkIdent `deps
  let ownPrep ← if isIcf.getNat == 1 then
      `(tactic| (rw [chunkedKeysSampled_eq_ct1Received] at *; iStart as [#hctx ha0 hsub ha_rem ha464 hh hres]))
    else `(tactic| (iStart as [#hctx ha0 hsub ha_rem ha464 hh hres]))
  let dropArg ← if isIcf.getNat == 1 then
      `(term| { uc := mSub.uc.map (fun u => { dk := u.ek, ct1 := u.dk, auth := u.auth, epoch := u.epoch }), sendingEk := mSub.sendingHdr })
    else `(term| mSub)
  let dropOwn ← if isIcf.getNat == 1 then `(ident| ChunkedCt1ReceivedPBOwn) else pure subOwn
  `(
    private theorem $thmName (hab0 : (ab 0).toNat + 704 ≤ 2 ^ 64)
        (curM : V1State) (mSub : $subTy) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
        (herr : V1ErrRem $d msg bs physAvail slotsAvail pa sa e) :
        (ctx ∗ ptsToUninit (ab 0) 224 ∗ $subOwn block (ab 0 + 224#64) .full mSub ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (224 + $sz)) (240 - $sz) ∗ ptsToUninit (ab 0 + 464#64) 240 ∗
          heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
        V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bid (v1B114Args pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
      have hlin := herr.hlin; subst hlin
      have hcb := ($d).calleeStackU_bounds
      have hchk : (v1Cfg pl (v1Mcs $d)).checkCall (some $dropSym) 1 0 (CallSig.c 1 0 ($d).dropChunkedStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs $d) $dropSym 1 0 ($d).dropChunkedStack (hstk := hcb.2.2.2.2.2 rfl)
      have hab_sub : (ab 0 + 224#64).toNat + $sz ≤ 2 ^ 64 := add_bnd_v2 (off := 224) (sz := $sz) (by omega)
      have hspec := fnSpecAt_atom_add_zero (fnSpecAt_dropGlue (($d).$dropField rfl (ab 0 + 224#64) $dropArg pa sa))
      change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit ((v1Cfg pl (v1Mcs $d)).symAddr $dropSym) _ at hspec
      $ownPrep:tactic
      pm_call_drop hctx, hspec,
        (dropGlueV2Spec heap (ab 0 + 224#64) $sz ($dropOwn block (ab 0 + 224#64) .full $dropArg) pa sa ($d).dropChunkedStack),
        [hsub hh], ⟨rfl, hab_sub⟩ => hpostD
      iDestruct hpostD as ⟨%pa', %hpa_ge, hu_sub, hh'⟩; wp_jump
      have hre := ptsToUninit_merge_step (base := ab 0 + 224#64) (m := $sz) (n := 240 - $sz) (by decide)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hre
      iDestruct (Entails.of_eq hre) with [hu_sub ha_rem] as ha240
      iDestruct (uninit_704_rejoin_slow (ab 0)) with [ha0 ha240 ha464] as ha704
      iApply (v1_b114_err $d rest0 len curM boxPtr (herr.mono_phys hpa_ge)); iFrame
  )

def_v1_drop_direct v1_drop_escr 50 9 drop_chunked_escr_ok 144 V1State.Chunked.EkSentCt1Received ChunkedEkSentCt1ReceivedPBOwn 0
def_v1_drop_direct v1_drop_hs   61 5 drop_chunked_hs_ok   176 V1State.Chunked.HeaderSent        ChunkedHeaderSentPBOwn        0
def_v1_drop_direct v1_drop_cr   82 6 drop_chunked_cr_ok   160 V1State.Chunked.Ct1Received       ChunkedCt1ReceivedPBOwn       0
def_v1_drop_direct v1_drop_ks   82 6 drop_chunked_cr_ok   160 V1State.Chunked.KeysSampled       ChunkedKeysSampledPBOwn       1
def_v1_drop_direct v1_drop_nhr  84 8 drop_chunked_nhr_ok   96 V1State.Chunked.NoHeaderReceived  ChunkedNoHeaderReceivedPBOwn  0
def_v1_drop_direct v1_drop_hr   86 7 drop_chunked_hr_ok   120 V1State.Chunked.HeaderReceived    ChunkedHeaderReceivedPBOwn    0

private theorem v1_drop_ercs (hab0 : (ab 0).toNat + 704 ≤ 2 ^ 64)
    (curM : V1State) (mSub : V1State.Chunked.EkReceivedCt1Sampled) (boxPtr : BitVec 64)
    {pa sa : Nat} {e : DecodeErr} (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 224 ∗ ChunkedEkReceivedCt1SampledPBOwn block (ab 0 + 224#64) .full mSub ∗
      ptsToUninit (ab 0 + 408#64) 56 ∗ ptsToUninit (ab 0 + 464#64) 240 ∗
      heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 97 (v1B114Args pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  have hlin := herr.hlin; subst hlin; have hcb := deps.calleeStackU_bounds
  have hchk10 : (v1Cfg pl (v1Mcs deps)).checkCall (some 10) 1 0 (CallSig.c 1 0 deps.dropChunkedStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 10 1 0 deps.dropChunkedStack (hstk := hcb.2.2.2.2.2 rfl)
  have hchk4 : (v1Cfg pl (v1Mcs deps)).checkCall (some 4) 1 0 (CallSig.c 1 0 deps.dropPolyEncStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 4 1 0 deps.dropPolyEncStack (hstk := hcb.2.2.2.2.1 rfl)
  have hab224 : (ab 0 + 224#64).toNat + 128 ≤ 2 ^ 64 := add_bnd_v2 (off := 224) (sz := 128) (by omega)
  have hab352 : (ab 0 + 352#64).toNat + 56 ≤ 2 ^ 64 := add_bnd_v2 (off := 352) (sz := 56) (by omega)
  have hb99 : ∀ (pa1 : Nat), pa ≤ pa1 →
      (ctx ∗ ptsToUninit (ab 0) 224 ∗ ptsToUninit (ab 0 + 224#64) 128 ∗
        OptPolyEncoderPBOwn block (ab 0 + 352#64) .full mSub.sendingCt1 ∗
        ptsToUninit (ab 0 + 408#64) 56 ∗ ptsToUninit (ab 0 + 464#64) 240 ∗
        heap pa1 sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
        .lengthDelimited 99 (v1B114Args pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
    intro pa1 hpa1; iStart as [#hctx ha0 hu128 hpe ha408 ha464 hh hres]
    v1_drop_opt_niche 0 352 352#64 mSub.sendingCt1, pa1, sa, hab352, hpe, hctx, hh => hu56 pa2 hpa2; (
      iDestruct (uninit_rejoin_off (ab 0) 224 128 56 (by decide)) with [hu128 hu56] as hu184
      iDestruct (uninit_rejoin_off (ab 0) 224 184 56 (by decide)) with [hu184 ha408] as ha240
      iDestruct (uninit_704_rejoin_slow (ab 0)) with [ha0 ha240 ha464] as ha704
      iApply (v1_b114_err deps rest0 len curM boxPtr (herr.mono_phys (by omega : pa ≤ pa2))); iFrame)
  iStart as [#hctx ha0 hsub ha408 ha464 hh hres]
  dsimp only [ChunkedEkReceivedCt1SampledPBOwn]; iDestruct hsub as ⟨%hbm, huc, hpe⟩
  rw [show (ab 0 + 224#64) + 0x80#64 = ab 0 + 352#64 by rw [BitVec.add_assoc]; rfl] at *
  v1_drop_opt_niche 1 224 224#64 mSub.uc, pa, sa, hab224, huc, hctx, hh => hu128 pa1 hpa1; (
    iApply (hb99 pa1 hpa1); iFrame)

private theorem v1_drop_outer_101 (curM : V1State) (boxPtr : BitVec 64)
    (outerCap : Nat) (outerBufPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (hcap_lt : outerCap * 24 < 2 ^ 63) (hbuf_ne : outerCap ≠ 0 → outerBufPtr ≠ 0#64)
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 704 ∗
      (if outerCap = 0 then emp else ptsToUninit outerBufPtr (outerCap * 24) ∗ block outerBufPtr (outerCap * 24)) ∗
      heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 101
      [.i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 (BitVec.ofNat 64 outerCap), .i64 outerBufPtr,
       .i64 boxPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr] := by
  have hlin := herr.hlin; subst hlin
  have hcb := deps.calleeStackU_bounds; have hstk := deps.codec.baseCalleeStack_bounds
  have hchk0 : (v1Cfg pl (v1Mcs deps)).checkCall (some 0) 3 0 (CallSig.c 3 0 deps.codec.freeStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 0 3 0 deps.codec.freeStack
      (hstk := by dsimp only [v1Mcs]; have := hcb.2.2.2.1 rfl; omega)
  iStart as [#hctx ha704 hout hh hres]
  wp_steps; wp_branch hzr
  · have h0 : outerCap = 0 := ofNat_eq_zero_of_lt64 (by omega) (by simpa using hzr)
    subst h0; simp only [↓reduceIte]; iApply (v1_b113_err deps rest0 len curM boxPtr herr); iFrame
  · have hne : outerCap ≠ 0 := fun h => by subst h; simp at hzr
    simp only [hne, ↓reduceIte]; iDestruct hout as [hou hblk]
    have hspec0 := fnSpecAt_freeBlockNoRefund (deps.codec.dealloc_ok rfl outerBufPtr (outerCap * 24) pa sa)
    rw [show pl.symAddr Defs.extRustDeallocSym = (v1Cfg pl (v1Mcs deps)).symAddr 0 from rfl] at hspec0
    pm_call_free hctx, hspec0,
      (freeBlockNoRefundV2Spec heap block outerBufPtr (outerCap * 24) pa sa deps.codec.freeStack),
      [hou hblk hh], ⟨rfl, hbuf_ne hne⟩ => hh'
    wp_jump; iApply (v1_b113_err deps rest0 len curM boxPtr herr); iFrame

set_option linter.unusedVariables false in
local macro "def_v1_polydec_drop" thmName:ident pdOff:num b55:num b56:num b57:num b58:num b59:num : command => do
  let d := Lean.mkIdent `deps
  let hctxP : Lean.TSyntax `ipat ← `(ipat| #$(Lean.mkIdent `hctx))
  let off8 := Lean.Syntax.mkNumLit (toString (pdOff.getNat + 8))
  let off16 := Lean.Syntax.mkNumLit (toString (pdOff.getNat + 16))
  let off24 := Lean.Syntax.mkNumLit (toString (pdOff.getNat + 24))
  let remSz := Lean.Syntax.mkNumLit (toString (704 - (pdOff.getNat + 24)))
  `(
  private theorem $thmName (hab0 : (ab 0).toNat + 704 ≤ 2 ^ 64)
      (curM : V1State) (dec : PolynomialDecoder) (boxPtr : BitVec 64)
      (outerCap : Nat) (outerBufPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
      (hcap_lt : outerCap * 24 < 2 ^ 63) (hlen_le : dec.pts.length ≤ outerCap)
      (hbuf_ne : outerCap ≠ 0 → outerBufPtr ≠ 0#64)
      (hbuf_bnd : outerCap ≠ 0 → outerBufPtr.toNat + outerCap * 24 ≤ 2 ^ 64)
      (herr : V1ErrRem $d msg bs physAvail slotsAvail pa sa e) :
      (ctx ∗ ptsToUninit (ab 0) $off8 ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 $off8) .full outerBufPtr ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 $off16) .full (BitVec.ofNat 64 dec.pts.length) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 $off24) $remSz ∗
        (if outerCap = 0 then emp
         else SpqrByteVecSliceOwn block outerBufPtr .full dec.pts ∗
           ptsToUninit (outerBufPtr + BitVec.ofNat 64 (dec.pts.length * 24)) ((outerCap - dec.pts.length) * 24) ∗
           block outerBufPtr (outerCap * 24)) ∗
        heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
        .lengthDelimited $b55
        [.i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 (BitVec.ofNat 64 outerCap), .i64 boxPtr,
         .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr] := by
    have hlin := herr.hlin; subst hlin
    have hcb := ($d).calleeStackU_bounds; have hstk := ($d).codec.baseCalleeStack_bounds
    have hchk0 : (v1Cfg pl (v1Mcs $d)).checkCall (some 0) 3 0 (CallSig.c 3 0 ($d).codec.freeStack .sysv) false 0 0 = true :=
      checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs $d) 0 3 0 ($d).codec.freeStack
        (hstk := by dsimp only [v1Mcs]; have := hcb.2.2.2.1 rfl; omega)
    iStart as [#hctx haL hptr hlen haR hout hh hres]
    iDestruct (ptsToU64_to_raw (ab 0 + BitVec.ofNat 64 $off8) outerBufPtr) with [hptr] as hptr_r
    iDestruct (ptsToU64_to_raw (ab 0 + BitVec.ofNat 64 $off16) (BitVec.ofNat 64 dec.pts.length)) with [hlen] as hlen_r
    v1_wp_steps
    iMod (ptsTo_u64_to_uninit (ab 0 + BitVec.ofNat 64 $off8) outerBufPtr) with [hptr_r] as hu_p
    iMod (ptsTo_u64_to_uninit (ab 0 + BitVec.ofNat 64 $off16) (BitVec.ofNat 64 dec.pts.length)) with [hlen_r] as hu_l
    iDestruct (v1_uninit_rejoin_eq (ab 0) $off8 8 $off16 (by decide) (by decide)) with [haL hu_p] as haL1
    iDestruct (v1_uninit_rejoin_eq (ab 0) $off16 8 $off24 (by decide) (by decide)) with [haL1 hu_l] as haL2
    iDestruct (v1_uninit_rejoin_eq (ab 0) $off24 $remSz 704 (by decide) (by decide)) with [haL2 haR] as ha704
    wp_branch hzr_len
    · have hl0 : dec.pts.length = 0 := ofNat_eq_zero_of_lt64 (by omega) (by simpa using hzr_len)
      have hnil : dec.pts = [] := List.eq_nil_of_length_eq_zero hl0
      iDestruct (Entails.of_eq (by
        rw [hnil]; simp only [List.length_nil, SpqrByteVecSliceOwn, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero, AtomSep.emp_sepConj] :
        (if outerCap = 0 then emp else SpqrByteVecSliceOwn block outerBufPtr .full dec.pts ∗
           ptsToUninit (outerBufPtr + BitVec.ofNat 64 (dec.pts.length * 24)) ((outerCap - dec.pts.length) * 24) ∗
           block outerBufPtr (outerCap * 24)) =
        (if outerCap = 0 then emp else ptsToUninit outerBufPtr (outerCap * 24) ∗ block outerBufPtr (outerCap * 24)))) with [hout] as hout'
      iApply (v1_drop_outer_101 $d rest0 len curM boxPtr outerCap outerBufPtr hcap_lt hbuf_ne herr); iFrame
    · have hl_pos : 0 < dec.pts.length := Nat.pos_of_ne_zero (fun h => by rw [h] at hzr_len; simp at hzr_len)
      have hcap_ne : outerCap ≠ 0 := by omega
      simp only [hcap_ne, ↓reduceIte]; iDestruct hout as [hslice [htail_u hblk]]
      wp_steps; wp_jump
      have hloop : ∀ (rem : List (List (BitVec 8))) (idx : Nat), 0 < rem.length → idx + rem.length = dec.pts.length →
          (ctx ∗ ptsToUninit (ab 0) 704 ∗ ptsToUninit outerBufPtr (idx * 24) ∗
            SpqrByteVecSliceOwn block (outerBufPtr + BitVec.ofNat 64 (idx * 24)) .full rem ∗
            ptsToUninit (outerBufPtr + BitVec.ofNat 64 (dec.pts.length * 24)) ((outerCap - dec.pts.length) * 24) ∗
            block outerBufPtr (outerCap * 24) ∗ heap pa sa ∗
            V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
          V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited $b58
            [.i64 (outerBufPtr + BitVec.ofNat 64 (idx * 24 + 8)), .i64 (BitVec.ofNat 64 rem.length),
             .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 (BitVec.ofNat 64 outerCap), .i64 outerBufPtr,
             .i64 boxPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr] := by
        intro rem; induction rem with
        | nil => intro _ hpos; simp at hpos
        | cons v vs ih =>
          intro idx _ hsum; simp only [List.length_cons] at hsum
          have hsub8_nat : outerBufPtr + BitVec.ofNat 64 ((idx * 24 + 8) + 0xfffffffffffffff8) =
              outerBufPtr + BitVec.ofNat 64 (idx * 24) := by
            rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact bv64_ofNat_add8_sub8 outerBufPtr (idx * 24)
          have hadd24 : idx * 24 + 8 + 24 = (idx + 1) * 24 + 8 := by omega
          have hstep_addr : (outerBufPtr + BitVec.ofNat 64 (idx * 24)) + 24#64 = outerBufPtr + BitVec.ofNat 64 ((idx + 1) * 24) := by
            rw [BitVec.add_assoc]; refine congrArg (outerBufPtr + ·) (BitVec.eq_of_toNat_eq ?_)
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hsub1 : BitVec.ofNat 64 (vs.length + 1) - 1#64 = BitVec.ofNat 64 vs.length := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          have hb57 :
              (ctx ∗ ptsToUninit (ab 0) 704 ∗ ptsToUninit outerBufPtr ((idx + 1) * 24) ∗
                SpqrByteVecSliceOwn block (outerBufPtr + BitVec.ofNat 64 ((idx + 1) * 24)) .full vs ∗
                ptsToUninit (outerBufPtr + BitVec.ofNat 64 (dec.pts.length * 24)) ((outerCap - dec.pts.length) * 24) ∗
                block outerBufPtr (outerCap * 24) ∗ heap pa sa ∗
                V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
              V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
                .lengthDelimited $b57
                [.i64 (BitVec.ofNat 64 (vs.length + 1)), .i64 (outerBufPtr + BitVec.ofNat 64 (idx * 24 + 8)),
                 .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 (BitVec.ofNat 64 outerCap), .i64 outerBufPtr,
                 .i64 boxPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr] := by
            iStart as [#hctx ha704 hpre hvs htail_u hblk hh hres]
            wp_steps; wp_branch hdone
            · have hvs0 : vs.length = 0 := by
                have h2 := congrArg BitVec.toNat (show BitVec.ofNat 64 (vs.length + 1) = 1#64 by simpa using hdone)
                simp only [BitVec.toNat_ofNat] at h2; omega
              have hnil : vs = [] := List.eq_nil_of_length_eq_zero hvs0
              subst hnil; dsimp only [SpqrByteVecSliceOwn]
              have hidx_eq : idx + 1 = dec.pts.length := by simp at hsum; omega
              rw [hidx_eq]
              have hm := ptsToUninit_merge_step (base := outerBufPtr) (m := dec.pts.length * 24)
                (n := (outerCap - dec.pts.length) * 24) (by rw [← Nat.add_mul, Nat.add_sub_of_le hlen_le]; omega)
              rw [← Nat.add_mul, Nat.add_sub_of_le hlen_le] at hm
              iDestruct (Entails.of_eq hm) with [hpre htail_u] as hou_all
              iApply (v1_drop_outer_101 $d rest0 len curM boxPtr outerCap outerBufPtr hcap_lt hbuf_ne herr)
              simp only [hcap_ne, ↓reduceIte]; iFrame
            · have hvs_pos : 0 < vs.length := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hdone; simp at hdone
              rw [hsub1, hadd24]; iApply (ih (idx + 1) hvs_pos (by omega)); iFrame
          iStart as [$hctxP ha704 hpre hslice htail_u hblk hh hres]
          dsimp only [SpqrByteVecSliceOwn]; iDestruct hslice as [hv hvs]; rw [hstep_addr] at *
          iDestruct (v1_drop_one_byteVec (outerBufPtr + BitVec.ofNat 64 (idx * 24)) v) with [hv] as
            ⟨%ecap, %eptr, %hecp, hecap, heptr, helen, herest⟩
          iDestruct (ptsToU64_to_raw (outerBufPtr + BitVec.ofNat 64 (idx * 24)) (BitVec.ofNat 64 ecap)) with [hecap] as hecap_r
          iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 ecap))) hsub8_nat.symm)) with [hecap_r] as hecap_r
          wp_steps
          iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 ecap))) hsub8_nat)) with [hecap_r] as hecap_r
          iDestruct (raw_to_ptsToU64 (outerBufPtr + BitVec.ofNat 64 (idx * 24)) (BitVec.ofNat 64 ecap)) with [hecap_r] as hecap
          iDestruct (ptsToU64_to_raw (outerBufPtr + BitVec.ofNat 64 (idx * 24 + 8)) eptr) with [heptr] as heptr_r
          v1_free_bv ecap eptr v, hecp, herest, pa, sa, hh, (
            iDestruct (raw_to_ptsToU64 (outerBufPtr + BitVec.ofNat 64 (idx * 24 + 8)) eptr) with [heptr_r] as heptr
            iMod (v1_byteVec_hdr24_to_uninit_at outerBufPtr (idx * 24) _ eptr (BitVec.ofNat 64 v.length)) with [hecap heptr helen] as hu24
            have hm := ptsToUninit_merge_step (base := outerBufPtr) (m := idx * 24) (n := 24) (by omega)
            rw [show idx * 24 + 24 = (idx + 1) * 24 by omega] at hm
            iDestruct (Entails.of_eq hm) with [hpre hu24] as hpre'
            iApply (hb57); iFrame)
      have h0 : outerBufPtr + BitVec.ofNat 64 (0 * 24) = outerBufPtr := by simp
      have h8 : outerBufPtr + BitVec.ofNat 64 (0 * 24 + 8) = outerBufPtr + 8#64 := by simp
      have hloop0 := hloop dec.pts 0 hl_pos (by omega)
      rw [h0, h8, Nat.zero_mul, AtomSep.ptsToUninit_zero] at hloop0; iApply (hloop0); iFrame
  )

def_v1_polydec_drop v1_drop_polydec_ca 352 55 56 57 58 59
def_v1_polydec_drop v1_drop_polydec_cs 408 70 71 72 73 74

private theorem v1_drop_ca (hab0 : (ab 0).toNat + 704 ≤ 2 ^ 64)
    (curM : V1State) (mSub : V1State.Chunked.Ct1Acknowledged) (boxPtr : BitVec 64)
    {pa sa : Nat} {e : DecodeErr} (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 224 ∗ ChunkedCt1AcknowledgedPBOwn block (ab 0 + 224#64) .full mSub ∗
      ptsToUninit (ab 0 + 392#64) 72 ∗ ptsToUninit (ab 0 + 464#64) 240 ∗
      heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 52 (v1DropArgs7 pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  have hlin := herr.hlin; subst hlin; have hcb := deps.calleeStackU_bounds
  have hchk10 : (v1Cfg pl (v1Mcs deps)).checkCall (some 10) 1 0 (CallSig.c 1 0 deps.dropChunkedStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 10 1 0 deps.dropChunkedStack (hstk := hcb.2.2.2.2.2 rfl)
  have hab224 : (ab 0 + 224#64).toNat + 128 ≤ 2 ^ 64 := add_bnd_v2 (off := 224) (sz := 128) (by omega)
  have hb54 : ∀ (pa1 : Nat), pa ≤ pa1 →
      (ctx ∗ ptsToUninit (ab 0) 352 ∗ OptPolyDecoderPBOwn block (ab 0 + 352#64) .full mSub.receivingEk ∗
        ptsToUninit (ab 0 + 392#64) 312 ∗ heap pa1 sa ∗
        V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
        .lengthDelimited 54 (v1DropArgs7 pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
    intro pa1 hpa1; iStart as [#hctx ha352 hpd ha392 hh hres]
    v1_drop_opt_pd 352 352#64 360 376 392 312 v1_drop_polydec_ca mSub.receivingEk, hpa1, ha352, hpd, ha392
  iStart as [#hctx ha0 hsub ha392 ha464 hh hres]
  iDestruct (uninit_rejoin_off (ab 0) 392 72 240 (by decide)) with [ha392 ha464] as ha392_all
  dsimp only [ChunkedCt1AcknowledgedPBOwn]; iDestruct hsub as ⟨%hbm, huc, hpd⟩
  rw [show (ab 0 + 224#64) + 0x80#64 = ab 0 + 352#64 by rw [BitVec.add_assoc]; rfl] at *
  v1_drop_opt_niche 2 224 224#64 mSub.uc, pa, sa, hab224, huc, hctx, hh => hu128 pa1 hpa1; (
    iDestruct (uninit_rejoin_at (ab 0) 224 128 (by decide)) with [ha0 hu128] as ha352
    iApply (hb54 pa1 hpa1); iFrame)

private theorem v1_drop_cs (hab0 : (ab 0).toNat + 704 ≤ 2 ^ 64)
    (curM : V1State) (mSub : V1State.Chunked.Ct1Sampled) (boxPtr : BitVec 64)
    {pa sa : Nat} {e : DecodeErr} (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 224 ∗ ChunkedCt1SampledPBOwn block (ab 0 + 224#64) .full mSub ∗
      ptsToUninit (ab 0 + 448#64) 256 ∗ heap pa sa ∗
      V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 65 (v1DropArgs7 pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  have hlin := herr.hlin; subst hlin; have hcb := deps.calleeStackU_bounds
  have hchk10 : (v1Cfg pl (v1Mcs deps)).checkCall (some 10) 1 0 (CallSig.c 1 0 deps.dropChunkedStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 10 1 0 deps.dropChunkedStack (hstk := hcb.2.2.2.2.2 rfl)
  have hchk4 : (v1Cfg pl (v1Mcs deps)).checkCall (some 4) 1 0 (CallSig.c 1 0 deps.dropPolyEncStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 4 1 0 deps.dropPolyEncStack (hstk := hcb.2.2.2.2.1 rfl)
  have hab224 : (ab 0 + 224#64).toNat + 128 ≤ 2 ^ 64 := add_bnd_v2 (off := 224) (sz := 128) (by omega)
  have hab352 : (ab 0 + 352#64).toNat + 56 ≤ 2 ^ 64 := add_bnd_v2 (off := 352) (sz := 56) (by omega)
  have hb69 : ∀ (pa2 : Nat), pa ≤ pa2 →
      (ctx ∗ ptsToUninit (ab 0) 408 ∗ OptPolyDecoderPBOwn block (ab 0 + 408#64) .full mSub.receivingEk ∗
        ptsToUninit (ab 0 + 448#64) 256 ∗ heap pa2 sa ∗
        V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
        .lengthDelimited 69 (v1DropArgs7 pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
    intro pa2 hpa2; iStart as [#hctx ha408 hpd ha448 hh hres]
    v1_drop_opt_pd 408 408#64 416 432 448 256 v1_drop_polydec_cs mSub.receivingEk, hpa2, ha408, hpd, ha448
  have hb67 : ∀ (pa1 : Nat), pa ≤ pa1 →
      (ctx ∗ ptsToUninit (ab 0) 352 ∗ OptPolyEncoderPBOwn block (ab 0 + 352#64) .full mSub.sendingCt1 ∗
        OptPolyDecoderPBOwn block (ab 0 + 408#64) .full mSub.receivingEk ∗ ptsToUninit (ab 0 + 448#64) 256 ∗
        heap pa1 sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
        .lengthDelimited 67 (v1DropArgs7 pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
    intro pa1 hpa1; iStart as [#hctx ha352 hpe hpd ha448 hh hres]
    v1_drop_opt_niche 0 352 352#64 mSub.sendingCt1, pa1, sa, hab352, hpe, hctx, hh => hu56 pa2 hpa2; (
      iDestruct (uninit_rejoin_at (ab 0) 352 56 (by decide)) with [ha352 hu56] as ha408
      iApply (hb69 pa2 (by omega)); iFrame)
  iStart as [#hctx ha0 hsub ha448 hh hres]
  dsimp only [ChunkedCt1SampledPBOwn]; iDestruct hsub as ⟨%hbm, huc, hpe, hpd⟩
  rw [show (ab 0 + 224#64) + 0x80#64 = ab 0 + 352#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 224#64) + 0xb8#64 = ab 0 + 408#64 by rw [BitVec.add_assoc]; rfl] at *
  v1_drop_opt_niche 2 224 224#64 mSub.uc, pa, sa, hab224, huc, hctx, hh => hu128 pa1 hpa1; (
    iDestruct (uninit_rejoin_at (ab 0) 224 128 (by decide)) with [ha0 hu128] as ha352
    iApply (hb67 pa1 hpa1); iFrame)

private theorem v1_drop_c2s (hab0 : (ab 0).toNat + 704 ≤ 2 ^ 64)
    (curM : V1State) (mSub : V1State.Chunked.Ct2Sampled) (boxPtr : BitVec 64)
    {pa sa : Nat} {e : DecodeErr} (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 224 ∗ ChunkedCt2SampledPBOwn block (ab 0 + 224#64) .full mSub ∗
      ptsToUninit (ab 0 + 336#64) 128 ∗ ptsToUninit (ab 0 + 464#64) 240 ∗
      heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 88 (v1B114Args pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  have hlin := herr.hlin; subst hlin
  have hcb := deps.calleeStackU_bounds; have hstk := deps.codec.baseCalleeStack_bounds
  have hchk0 : (v1Cfg pl (v1Mcs deps)).checkCall (some 0) 3 0 (CallSig.c 3 0 deps.codec.freeStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 0 3 0 deps.codec.freeStack
      (hstk := by dsimp only [v1Mcs]; have := hcb.2.2.2.1 rfl; omega)
  have hchk4 : (v1Cfg pl (v1Mcs deps)).checkCall (some 4) 1 0 (CallSig.c 1 0 deps.dropPolyEncStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 4 1 0 deps.dropPolyEncStack (hstk := hcb.2.2.2.2.1 rfl)
  have hab224 : (ab 0 + 224#64).toNat + 56 ≤ 2 ^ 64 := add_bnd_v2 (off := 224) (sz := 56) (by omega)
  have hb94 :
      (ctx ∗ ptsToUninit (ab 0) 224 ∗ OptPolyEncoderPBOwn block (ab 0 + 224#64) .full mSub.sendingCt2 ∗
        ptsToUninit (ab 0 + 280#64) 424 ∗ heap pa sa ∗
        V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
        .lengthDelimited 94 (v1B114Args pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
    iStart as [#hctx ha0 hpe ha280 hh hres]
    v1_drop_opt_niche 0 224 224#64 mSub.sendingCt2, pa, sa, hab224, hpe, hctx, hh => hu56 pa1 hpa1; (
      iDestruct (uninit_rejoin_at (ab 0) 224 56 (by decide)) with [ha0 hu56] as ha280_l
      iDestruct (uninit_rejoin_at (ab 0) 280 424 (by decide)) with [ha280_l ha280] as ha704
      iApply (v1_b114_err deps rest0 len curM boxPtr (herr.mono_phys hpa1)); iFrame)
  iStart as [#hctx ha0 hsub ha336 ha464 hh hres]
  iDestruct (uninit_rejoin_off (ab 0) 336 128 240 (by decide)) with [ha336 ha464] as ha336_all
  dsimp only [ChunkedCt2SampledPBOwn]; iDestruct hsub as ⟨%hbm, hpe, huc⟩
  rw [show (ab 0 + 224#64) + 0x38#64 = ab 0 + 280#64 by rw [BitVec.add_assoc]; rfl] at *
  rcases huc_c : mSub.uc with _ | u
  · dsimp only [OptUnchunkedCt2SentPBOwn]; iDestruct huc as ⟨%t, %ht, hw, htl⟩
    iDestruct (ptsToU64_to_raw (ab 0 + 280#64) nicheMinus2Word) with [hw] as hw_r
    wp_steps; wp_branch heq
    · iDestruct (raw_to_ptsToU64 (ab 0 + 280#64) nicheMinus2Word) with [hw_r] as hw
      iMod (v1_niche_none_to_uninit_at (ab 0) 280 nicheMinus2Word t 56 ht.2 (by decide) (by decide)) with [hw htl] as hu56
      iDestruct (uninit_rejoin_off (ab 0) 280 56 368 (by decide)) with [hu56 ha336_all] as ha280
      iApply (hb94); iFrame
    · exfalso; simp [nicheMinus2Word] at heq
  · dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]; iDestruct huc as ⟨%hbu, hauth, hep⟩
    rcases ha_c : u.auth with _ | a
    · dsimp only [OptProtoAuthenticatorOwn]; iDestruct hauth as ⟨%t, %ht, hw, htl⟩
      iDestruct (ptsToU64_to_raw (ab 0 + 280#64) vecNoneNicheWord) with [hw] as hw_r
      wp_steps; wp_branch heq2
      · exfalso; simp [vecNoneNicheWord] at heq2
      · wp_steps; wp_branch heq1
        · iDestruct (raw_to_ptsToU64 (ab 0 + 280#64) vecNoneNicheWord) with [hw_r] as hw
          iMod (v1_niche_none_to_uninit_at (ab 0) 280 vecNoneNicheWord t 48 ht.2 (by decide) (by decide)) with [hw htl] as hu48
          iMod (ptsToU64_to_uninit_v2 (ab 0 + 328#64) u.epoch) with [hep] as huep
          iDestruct (uninit_rejoin_off (ab 0) 280 48 8 (by decide)) with [hu48 huep] as hu56
          iDestruct (uninit_rejoin_off (ab 0) 280 56 368 (by decide)) with [hu56 ha336_all] as ha280
          iApply (hb94); iFrame
        · exfalso; simp [vecNoneNicheWord] at heq1
    · dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; iDestruct hauth as ⟨%hba, hct, hhmac⟩
      rw [show (ab 0 + 280#64) + 24#64 = ab 0 + 304#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 280#64) + 0x30#64 = ab 0 + 328#64 by rw [BitVec.add_assoc]; rfl] at *
      iDestruct (v1_drop_one_byteVec (ab 0 + 280#64) a.rootKey) with [hct] as ⟨%c1, %p1, %hcp1, hc1, hp1, hl1, hr1⟩
      iDestruct (v1_drop_one_byteVec (ab 0 + 304#64) a.macKey) with [hhmac] as ⟨%c2, %p2, %hcp2, hc2, hp2, hl2, hr2⟩
      iMod (ptsToU64_to_uninit_v2 (ab 0 + 328#64) u.epoch) with [hep] as huep
      iDestruct (uninit_rejoin_off (ab 0) 328 8 368 (by decide)) with [huep ha336_all] as ha328
      have hb92 :
          (ctx ∗ ptsToUninit (ab 0) 224 ∗ OptPolyEncoderPBOwn block (ab 0 + 224#64) .full mSub.sendingCt2 ∗
            ptsToUninit (ab 0 + 280#64) 24 ∗
            ptsToU64 (ab 0 + 304#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (ab 0 + 312#64) .full p2 ∗
            ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
            (if c2 = 0 then emp else ptsTo p2 .full a.macKey ∗ ptsToUninit (p2 + BitVec.ofNat 64 a.macKey.length) (c2 - a.macKey.length) ∗ block p2 c2) ∗
            ptsToUninit (ab 0 + 328#64) 376 ∗ heap pa sa ∗
            V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
          V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited 92 (v1B114Args pl msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
        iStart as [#hctx ha0 hpe hu24 hc2 hp2 hl2 hr2 ha328 hh hres]
        iDestruct (ptsToU64_to_raw (ab 0 + 304#64) (BitVec.ofNat 64 c2)) with [hc2] as hc2_r
        wp_steps
        iDestruct (raw_to_ptsToU64 (ab 0 + 304#64) (BitVec.ofNat 64 c2)) with [hc2_r] as hc2
        iDestruct (ptsToU64_to_raw (ab 0 + 312#64) p2) with [hp2] as hp2_r
        v1_free_bv c2 p2 a.macKey, hcp2, hr2, pa, sa, hh, (
          iDestruct (raw_to_ptsToU64 (ab 0 + 312#64) p2) with [hp2_r] as hp2
          iMod (v1_byteVec_hdr24_to_uninit_at (ab 0) 304 _ p2 (BitVec.ofNat 64 a.macKey.length)) with [hc2 hp2 hl2] as hu24b
          iDestruct (uninit_rejoin_off (ab 0) 280 24 24 (by decide)) with [hu24 hu24b] as hu48
          iDestruct (uninit_rejoin_off (ab 0) 280 48 376 (by decide)) with [hu48 ha328] as ha280
          iApply (hb94); iFrame)
      iDestruct (ptsToU64_to_raw (ab 0 + 280#64) (BitVec.ofNat 64 c1)) with [hc1] as hc1_r
      wp_steps; wp_branch heq2
      · exfalso; exact cap_add2_ne_zero hcp1.1 (by simpa using heq2)
      · wp_steps; wp_branch heq1
        · exfalso; exact cap_add1_ne_zero hcp1.1 (by simpa using heq1)
        · iDestruct (raw_to_ptsToU64 (ab 0 + 280#64) (BitVec.ofNat 64 c1)) with [hc1_r] as hc1
          wp_steps
          iDestruct (ptsToU64_to_raw (ab 0 + 288#64) p1) with [hp1] as hp1_r
          v1_free_bv c1 p1 a.rootKey, hcp1, hr1, pa, sa, hh, (
            iDestruct (raw_to_ptsToU64 (ab 0 + 288#64) p1) with [hp1_r] as hp1
            iMod (v1_byteVec_hdr24_to_uninit_at (ab 0) 280 _ p1 (BitVec.ofNat 64 a.rootKey.length)) with [hc1 hp1 hl1] as hu24
            iApply (hb92); iFrame)

/-! ## 4. All 11 Jump-Table Tag Arms (`v1_arm_tag1..11`) -/

private theorem v1_niche_init_2 {p : BitVec 64} {w1 w2 : BitVec 64} {a b : List (BitVec 8)}
    {sz sz1 t1 sz2 t2 : Nat} (hb : p.toNat + sz ≤ 2 ^ 64) (hsum : sz1 + sz2 = sz)
    (ha : a.length = t1) (hb_l : b.length = t2) :
    (ptsTo p .full (leBytes64 w1) ∗ ptsTo (p + 8#64) .full a ∗
     ptsTo (p + BitVec.ofNat 64 sz1) .full (leBytes64 w2) ∗
     ptsTo (p + BitVec.ofNat 64 (sz1 + 8)) .full b) ⊢
    (⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗
      (∃ₛ t : List (BitVec 8), ⌜p.toNat + sz1 ≤ 2 ^ 64 ∧ t.length = t1⌝ ∗ ptsToU64 p .full w1 ∗ ptsTo (p + 8#64) .full t) ∗
      (∃ₛ t : List (BitVec 8), ⌜(p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 ∧ t.length = t2⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 sz1) .full w2 ∗ ptsTo ((p + BitVec.ofNat 64 sz1) + 8#64) .full t)) := by
  have hb1 : p.toNat + sz1 ≤ 2 ^ 64 := by omega
  have hb2 : (p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 := add_bnd_v2 (off := sz1) (sz := sz2) (by omega)
  iStart as [hw1 ha_p hw2 hb_p]; iSplit; { exact hb }
  iSplitL [hw1 ha_p]; · iExists a; iSplit; { exact ⟨hb1, ha⟩ }; unfold AtomSep.ptsToU64; iFrame
  · iExists b; iSplit; { exact ⟨hb2, hb_l⟩ }; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold AtomSep.ptsToU64; iFrame

private theorem v1_niche_init_3 {p : BitVec 64} {a b c : List (BitVec 8)}
    {sz sz1 t1 sz2 t2 o3 sz3 t3 : Nat} (hb : p.toNat + sz ≤ 2 ^ 64) (ho3 : sz1 + sz2 = o3) (hsum : o3 + sz3 = sz)
    (ha : a.length = t1) (hb_l : b.length = t2) (hc : c.length = t3) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full a ∗
     ptsTo (p + BitVec.ofNat 64 sz1) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + BitVec.ofNat 64 (sz1 + 8)) .full b ∗
     ptsTo (p + BitVec.ofNat 64 o3) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + BitVec.ofNat 64 (o3 + 8)) .full c) ⊢
    (⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗
      (∃ₛ t : List (BitVec 8), ⌜p.toNat + sz1 ≤ 2 ^ 64 ∧ t.length = t1⌝ ∗ ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t) ∗
      (∃ₛ t : List (BitVec 8), ⌜(p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 ∧ t.length = t2⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 sz1) .full vecNoneNicheWord ∗ ptsTo ((p + BitVec.ofNat 64 sz1) + 8#64) .full t) ∗
      (∃ₛ t : List (BitVec 8), ⌜(p + BitVec.ofNat 64 o3).toNat + sz3 ≤ 2 ^ 64 ∧ t.length = t3⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 o3) .full vecNoneNicheWord ∗ ptsTo ((p + BitVec.ofNat 64 o3) + 8#64) .full t)) := by
  have hb1 : p.toNat + sz1 ≤ 2 ^ 64 := by omega
  have hb2 : (p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 := add_bnd_v2 (off := sz1) (sz := sz2) (by omega)
  have hb3 : (p + BitVec.ofNat 64 o3).toNat + sz3 ≤ 2 ^ 64 := add_bnd_v2 (off := o3) (sz := sz3) (by omega)
  iStart as [hw1 ha_p hw2 hb_p hw3 hc_p]; iSplit; { exact hb }
  iSplitL [hw1 ha_p]; · iExists a; iSplit; { exact ⟨hb1, ha⟩ }; unfold AtomSep.ptsToU64; iFrame
  iSplitL [hw2 hb_p]; · iExists b; iSplit; { exact ⟨hb2, hb_l⟩ }; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold AtomSep.ptsToU64; iFrame
  · iExists c; iSplit; { exact ⟨hb3, hc⟩ }; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold AtomSep.ptsToU64; iFrame

private theorem v1_arm_cs_b109_ok (hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (curM : V1State) (cur rest' : List (BitVec 8)) (v' : V1State.Chunked.Ct1Sampled) (pa' sa' : Nat)
    (hok : V1OkStep deps msg bs rest0 len physAvail slotsAvail cur { curM with innerState := some (.ct1Sampled v') } rest' pa' sa')
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur)
    (raw : List (BitVec 8)) (H : SepProp)
    (hraw : raw.length = 224 ∧ ∀ dst, dst.toNat + 224 ≤ 2 ^ 64 → (ptsTo dst .full raw ∗ H) ⊢ ChunkedCt1SampledPBOwn block dst .full v') :
    (ctx ∗ ptsTo (ab 0) .full raw ∗ H ∗ ptsToUninit (ab 0 + 224#64) 240 ∗ ptsToUninit (ab 0 + 464#64) 240 ∗
      V1StatePBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa') ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 109
      [.i64 msgPtr, .i64 0#64, .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
       .i64 bufPtrPtr, .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 nicheMinus2Word] := by
  have hcb := deps.calleeStackU_bounds
  have hchk3 : (v1Cfg pl (v1Mcs deps)).checkCall (some 3) 1 0 (CallSig.c 1 0 deps.dropInnerStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 3 1 0 deps.dropInnerStack (hstk := hcb.2.1)
  have hspec3 := fnSpecAt_atom_add_zero (fnSpecAt_dropGlue (deps.drop_opt_inner_ok msgPtr curM pa' sa'))
  rw [show pl.atomAddr dropOptInnerStateAtom.id + 0#64 = (v1Cfg pl (v1Mcs deps)).symAddr 3 from rfl] at hspec3
  iStart as [#hctx hraw_p hH ha224' ha464 hm hcur' hd' hh']
  iDestruct (Entails.of_eq (ptsTo_eq_ptsToQ (ab 0) raw 14 (by decide) hraw.1)) with [hraw_p] as hq_src
  dsimp only [ptsToQ]; v1_unpack_chain hq_src 14; v1_norm_addrs
  iDestruct (Entails.of_eq (v1_uninit_split_eq (ab 0 + 464#64) 224 16 240 (by decide) (by decide))) with [ha464] as [hr_dst hr_rem]
  v1_wp_steps
  v1_fold_raw (ab 0), raw, 14, 0, hraw.1 as hraw_src_re
  iMod (ptsTo_raw_to_uninit (ab 0) raw hraw.1) with [hraw_src_re] as ha0'
  v1_call_drop3 hchk3, hspec3, hb_msg, hctx, hm, hh' => hpost3
  iDestruct hpost3 as ⟨%pa2, %hpa2, hu_msg, hh2⟩
  v1_wp_steps; wp_jump; v1_wp_steps
  v1_fold_raw (ab 0 + 464#64), raw, 14, 0, hraw.1 as hraw_rl
  iMod (ptsTo_raw_to_uninit (ab 0 + 464#64) raw hraw.1) with [hraw_rl] as hu_rl
  iDestruct (v1_uninit_rejoin_off (ab 0) 464 224 16 688 240 (by decide) (by decide) (by decide)) with [hu_rl hr_rem] as ha464'
  iDestruct (uninit_704_rejoin_slow (ab 0)) with [ha0' ha224' ha464'] as ha704'
  v1_fold_raw msgPtr, raw, 14, 0, hraw.1 as hraw_m
  iAssert (V1StatePBOwn block msgPtr .full { curM with innerState := some (.ct1Sampled v') }) with [hraw_m hH] as hm_fin
  · unfold V1StatePBOwn; dsimp only; iApply (hraw.2 msgPtr hb_msg); iFrame
  wp_jump; wp_steps; wp_jump
  iApply (v1_b114_ok deps rest0 len cur rest' { curM with innerState := some (.ct1Sampled v') } pa2 sa' (hok.mono_phys hpa2) hih); iFrame

set_option linter.unusedVariables false in
local macro "def_v1_fast_arm"
    thmName:ident slowThmName:ident tagLit:term:max tagWord:term:max
    bFirst:num subSym:num armOrder:num fastMode:num
    subMf:term:max subSc:ident subOwn:ident ctor:ident mergeField:ident vecLem:ident : command => do
  let d := Lean.mkIdent `deps
  let fm := fastMode.getNat
  let armArgs ← match armOrder.getNat with
    | 1 => `(term| [.i64 word0, .i64 bufPtrPtr, .i64 nicheMinus2Word, .i64 vecNoneNicheWord,
                    .i64 (wt_f.toU32.setWidth 64), .i64 msgPtr, .i64 slicePtr,
                    .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 0x8000000000000000#64])
    | 2 => `(term| [.i64 word0, .i64 bufPtrPtr, .i64 vecNoneNicheWord, .i64 (wt_f.toU32.setWidth 64),
                    .i64 msgPtr, .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 slicePtr,
                    .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 0x8000000000000000#64, .i64 nicheMinus2Word])
    | 3 => `(term| [.i64 word0, .i64 bufPtrPtr, .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 (wt_f.toU32.setWidth 64),
                    .i64 0x8000000000000000#64, .i64 msgPtr, .i64 slicePtr,
                    .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 vecNoneNicheWord, .i64 nicheMinus2Word])
    | _ => `(term| [.i64 word0, .i64 bufPtrPtr, .i64 vecNoneNicheWord, .i64 (wt_f.toU32.setWidth 64),
                    .i64 msgPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
                    .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 0x8000000000000000#64, .i64 nicheMinus2Word])
  let matchTagTac ← if fm == 2 then
      `(tactic| (
        wp_steps; wp_branch hle_cs
        · have hne_ctor : ∀ v, curM.innerState ≠ some (.$ctor v) := fun v hv => by
            have hfalse := (v1_word0_cs_sle_iff hword0 hne_none).mpr ⟨v, hv⟩; simp [hfalse] at hle_cs
          iApply ($slowThmName $d rest0 len curM cur rest wt_f curPhys curSlots hctxL hih hne_ctor); iFrame
        have hex : ∃ v0, curM.innerState = some (.$ctor v0) := (v1_word0_cs_sle_iff hword0 hne_none).mp (by simpa using hle_cs)))
    else
      `(tactic| (
        wp_steps; wp_branch hne_tw
        · have hne_ctor : ∀ v, curM.innerState ≠ some (.$ctor v) := fun v hv => by
            rw [hv] at hword0; dsimp only [V1Word0Spec, ProtoMergeV1Vec.v1TagWord] at hword0; subst hword0; simp at hne_tw
          iApply ($slowThmName $d rest0 len curM cur rest wt_f curPhys curSlots hctxL hih hne_ctor); iFrame
        have htw_eq : word0 = $tagWord := by simpa using hne_tw
        obtain ⟨st, hst, htw⟩ := v1_word0_eq_tag_isSome hword0 (by decide) htw_eq
        have hex : ∃ v0, curM.innerState = some (.$ctor v0) := by
          cases st with | $ctor v0 => exact ⟨v0, hst⟩ | _ => exact absurd htw (by dsimp only [ProtoMergeV1Vec.v1TagWord]; decide)))
  let subPtr ← if fm == 2 then `(term| msgPtr) else `(term| msgPtr + 8#64)
  let unpackHmTac ← if fm == 2 then `(tactic| (unfold V1StatePBOwn; rw [hst]; dsimp only))
    else `(tactic| (unfold V1StatePBOwn; rw [hst]; dsimp only; iDestruct hm as ⟨%tl, %htl, htag_w, hsub_in, htl_p⟩))
  let subHyp ← if fm == 2 then `(ident| hm) else `(ident| hsub_in)
  let mkSpecSub ← if fm == 1 then
      `(tactic| (have hspec_sub := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
        (sub_message_merge_u_ok (($d).$mergeField wt_f $subPtr bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq v0 rest curPhys curSlots (by omega) hsp_can)))))
    else
      `(tactic| (have hspec_sub := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
        (sub_message_merge_u_ok (($d).$mergeField wt_f $subPtr bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq v0 rest curPhys curSlots (by omega)
          (by dsimp only [v1MaxVecLen, v1InnerMaxVecLen] at hvec_cur; rw [hst] at hvec_cur; dsimp only at hvec_cur ⊢; omega) hsp_can)))))
  let mkHvec' ← if fm == 1 then
      `(tactic| have hvec' : v1MaxVecLen { curM with innerState := some (.$ctor v') } + rest'.length ≤ ($d).codec.maxVecCap := by
        dsimp only [v1MaxVecLen, v1InnerMaxVecLen] at hvec_cur ⊢; omega)
    else
      `(tactic| have hvec' : v1MaxVecLen { curM with innerState := some (.$ctor v') } + rest'.length ≤ ($d).codec.maxVecCap := by
        have hv := $vecLem hsub
        dsimp only [v1MaxVecLen, v1InnerMaxVecLen] at hvec_cur ⊢; rw [hst] at hvec_cur; dsimp only at hvec_cur; omega)
  let frameMsgTac ← if fm == 2 then `(tactic| (unfold V1StatePBOwn; dsimp only; iFrame))
    else `(tactic| (unfold V1StatePBOwn; dsimp only; iFrame; iExists tl; iSplit; { exact htl }; iFrame))
  `(
    private theorem $thmName (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType) (word0 : BitVec 64)
        (curPhys curSlots : Nat)
        (hctxL : V1LoopCtx $d msg bs rest0 len physAvail slotsAvail ab curM cur rest $tagLit wt_f curPhys curSlots)
        (hword0 : V1Word0Spec curM.innerState word0)
        (hih : V1LoopIH $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur) :
        (ctx ∗ ptsToUninit (ab 0) 704 ∗ V1StatePBOwn block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bFirst $armArgs := by
      have hcb := ($d).calleeStackU_bounds; have hmax_lt := ($d).codec.h_maxWireLen_lt
      have hchk_sub : (v1Cfg pl (v1Mcs $d)).checkCall (some $subSym) 3 1 (CallSig.c 3 1 (($d).codec.stackNeedU 2 5600) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs $d) $subSym 3 1 (($d).codec.stackNeedU 2 5600) (hstk := hcb.1)
      have hwt_tr8 : wt_f.toU32.truncate 8 = (wt_f.toU32.setWidth 64).truncate 8 := by cases wt_f <;> decide
      iStart as [#hctx ha704 hm hcur hdata hh]
      wp_steps; wp_branch heq_n2
      · have hnone : curM.innerState = none := (v1_word0_add2_eq_iff hword0).mp (by simpa using heq_n2)
        iApply ($slowThmName $d rest0 len curM cur rest wt_f curPhys curSlots hctxL hih (fun _ h => by rw [hnone] at h; cases h)); iFrame
      · have hne_none : curM.innerState ≠ none := fun h => by
          have := (v1_word0_add2_eq_iff hword0).mpr h; simp [this] at heq_n2
        $matchTagTac:tactic
        rcases hex with ⟨v0, hst⟩
        rcases hctxL with ⟨hab0, hbs_max, hdv0, hr0_le, hlen_le, hcur_le, hvec_cur, hgt, hlt_dv, hdk, hloop_eq, hb⟩
        have hlin : mode = .linear := loopU_step_not_canon hgt hdk (by simp [v1StateStepCanon, hst]) hb
        subst hlin
        have hmf_eq : ∀ d, V1State.mergeField curM $tagLit wt_f rest d =
            (mergeMessage $subMf wt_f v0 rest d >>= fun (v', rest') => .ok ({ curM with innerState := some (.$ctor v') }, rest')) := by
          intro d; unfold V1State.mergeField V1State.InnerState.merge
          simp [hst, Bind.bind, Except.bind]; cases mergeMessage $subMf wt_f v0 rest d <;> rfl
        have ⟨hsp_p, hsp_s, hsp_can, hcan_eq⟩ := v1_sub_need_le_u $d msg bs physAvail slotsAvail
          $subSc hgt hdk hmf_eq (fun h => nomatch h) hb
        $unpackHmTac:tactic
        $mkSpecSub:tactic
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit ((v1Cfg pl (v1Mcs $d)).symAddr $subSym) _ at hspec_sub
        pm_call_submsg hctx, hspec_sub,
          (subMessageMergeV2Spec $subOwn $subOwn $subMf heap block wt_f 99 3
            $subPtr bufPtrPtr slicePtr dataPtr dq v0 bs rest curPhys curSlots
            (msgPhysNeedU .linear $subMf $subSc ($d).codec.stepPhys ($d).codec.errPhys 3 wt_f () v0 rest 99)
            (msgSlotsNeedU .linear $subMf $subSc ($d).codec.stepSlots ($d).codec.errSlots 3 wt_f () v0 rest 99)
            (($d).codec.stackNeedU 2 5600)),
          [$subHyp hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by decide, by omega, hsp_p, hsp_s⟩ => retSub hpostSub
        rcases hsub : mergeMessage $subMf wt_f v0 rest 99 with esub | ⟨v', rest'⟩
        · dsimp only; iDestruct hpostSub as ⟨%mSub, %pa', %sa', %hpe, hsub_e, hb', hs', hd', herr, hh'⟩
          obtain ⟨_, e, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩ := v1_sub_err_rem_u $d msg bs physAvail slotsAvail
            (subSc := $subSc) hdv0 hlen_le hgt hdk (hmf_eq 99) hsub hloop_eq hb hpe.1 hpe.2
          wp_steps; wp_jump
          iApply (v1_b114_err $d rest0 len { curM with innerState := some (.$ctor mSub) } retSub ⟨rfl, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩)
          dsimp only [V1ErrRes]; $frameMsgTac:tactic
        · dsimp only; iDestruct hpostSub as ⟨%pa', %sa', %hpe, hsub_ok, hcur', hd', hh'⟩
          have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
          $mkHvec':tactic
          have ⟨hloop', hb'⟩ := v1_sub_ok_loopU $d msg bs physAvail slotsAvail hgt hdk (hmf_eq 99) hsub hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
          wp_steps; wp_jump; rw [hpe.1]
          iApply (v1_b114_ok $d rest0 len cur rest' { curM with innerState := some (.$ctor v') } pa' sa' ⟨by omega, by omega, hvec', hloop', hb'⟩ hih)
          $frameMsgTac:tactic
  )

set_option linter.unusedVariables false in
local macro "def_v1_tagged_arm"
    thmName:ident tagLit:term:max tagWord:term:max
    innerSz:num tailSz:num qN:num has8:num
    bFirst:num bSlow:num subSym:num isNeZero:num armOrder:num okExtraJumps:num
    nicheKind:num o2:num t1:num t2:num o3:num t3:num
    subTy:term:max subMf:term:max subSc:ident subOwn:ident subVec:term:max
    ctor:ident mergeField:ident relocLem:ident vecLem:ident dropErrName:ident : command => do
  let d := Lean.mkIdent `deps
  let has8b := has8.getNat == 1
  let inN := innerSz.getNat
  let isCs := inN == 224
  let fastModeLit := Lean.Syntax.mkNumLit (if isCs then "2" else "0")
  let padSz := Lean.Syntax.mkNumLit (toString (224 - inN))
  let errSz := Lean.Syntax.mkNumLit (toString (inN + 8))
  let errRemSz := Lean.Syntax.mkNumLit (toString (240 - (inN + 8)))
  let relocRemSz := Lean.Syntax.mkNumLit (toString (240 - inN))
  let errSpOff := Lean.Syntax.mkNumLit (toString (224 + inN))
  let errEndOff := Lean.Syntax.mkNumLit (toString (224 + inN + 8))
  let relocEndOff := Lean.Syntax.mkNumLit (toString (464 + inN))
  let sz2Lit := Lean.Syntax.mkNumLit (toString (inN - o2.getNat))
  let sz2Hs := Lean.Syntax.mkNumLit (toString (o3.getNat - o2.getNat))
  let sz3Hs := Lean.Syntax.mkNumLit (toString (inN - o3.getNat))
  let msgEndOff := Lean.Syntax.mkNumLit (toString (8 + inN))
  let slowThmName := Lean.mkIdent (Lean.Name.mkSimple s!"{thmName.getId}_slow")
  let slowArgs ← match armOrder.getNat with
    | 1 => `(term| [.i64 bufPtrPtr, .i64 nicheMinus2Word, .i64 vecNoneNicheWord,
                    .i64 (wt_f.toU32.setWidth 64), .i64 msgPtr, .i64 slicePtr,
                    .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 0x8000000000000000#64])
    | 2 => `(term| [.i64 bufPtrPtr, .i64 vecNoneNicheWord, .i64 (wt_f.toU32.setWidth 64),
                    .i64 msgPtr, .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 slicePtr,
                    .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 nicheMinus2Word])
    | _ => `(term| [.i64 bufPtrPtr, .i64 vecNoneNicheWord, .i64 (wt_f.toU32.setWidth 64),
                    .i64 msgPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
                    .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 0x8000000000000000#64, .i64 nicheMinus2Word])
  let splitInTac ← if isCs then `(tactic| skip)
    else `(tactic| (iDestruct (Entails.of_eq (v1_uninit_split_eq (ab 0) $innerSz $padSz 224 (by decide) (by decide))) with [ha0] as [ha0 ha_pad]))
  let initDefTac ← match nicheKind.getNat with
    | 0 | 1 =>
      `(tactic| (
        $splitInTac:tactic
        iDestruct (Entails.of_eq (ptsToUninit_eq_chunks (ab 0) [8, $t1, 8, $t2] (by decide))) with [ha0] as ha_ch
        dsimp only [uninitChunks]; iDestruct ha_ch as [hc0 [hc1 [hc2 [hc3 hc_e]]]]; iClear hc_e; v1_norm_addrs
        wp_steps; iMaterialize hc1 as ⟨%ta, %hta, hta_p⟩; iMaterialize hc3 as ⟨%tb, %htb, htb_p⟩
        iAssert ($subOwn block (ab 0) .full default) with [hc0 hta_p hc2 htb_p] as hdef
        · unfold $subOwn; try dsimp only
          iApply (v1_niche_init_2 (sz := $innerSz) (sz1 := $o2) (t1 := $t1) (sz2 := $sz2Lit) (t2 := $t2)
            (show (ab 0).toNat + $innerSz ≤ 2 ^ 64 by omega) (by decide) hta htb); v1_norm_addrs; iFrame))
    | _ =>
      `(tactic| (
        $splitInTac:tactic
        iDestruct (Entails.of_eq (ptsToUninit_eq_chunks (ab 0) [8, $t1, 8, $t2, 8, $t3] (by decide))) with [ha0] as ha_ch
        dsimp only [uninitChunks]; iDestruct ha_ch as [hc0 [hc1 [hc2 [hc3 [hc4 [hc5 hc_e]]]]]]; iClear hc_e; v1_norm_addrs
        wp_steps; iMaterialize hc1 as ⟨%ta, %hta, hta_p⟩; iMaterialize hc3 as ⟨%tb, %htb, htb_p⟩; iMaterialize hc5 as ⟨%tc, %htc, htc_p⟩
        iAssert ($subOwn block (ab 0) .full default) with [hc0 hta_p hc2 htb_p hc4 htc_p] as hdef
        · unfold $subOwn; try dsimp only
          iApply (v1_niche_init_3 (sz := $innerSz) (sz1 := $o2) (t1 := $t1) (sz2 := $sz2Hs) (t2 := $t2)
            (o3 := $o3) (sz3 := $sz3Hs) (t3 := $t3)
            (show (ab 0).toNat + $innerSz ≤ 2 ^ 64 by omega) (by decide) (by decide) hta htb htc); v1_norm_addrs; iFrame))
  let splitSrcTac ← if !has8b then
      `(tactic| (iDestruct (Entails.of_eq (ptsTo_eq_ptsToQ (ab 0) raw $qN (by decide) hraw.1)) with [hraw_p] as hq_src
                 dsimp only [ptsToQ]; v1_unpack_chain hq_src $qN; v1_norm_addrs))
    else
      `(tactic| (iDestruct (Entails.of_eq (ptsTo_eq_ptsToQ_u64 (ab 0) raw $qN (by decide) hraw.1)) with [hraw_p] as [hq_src hu64_src]
                 dsimp only [ptsToQ]; v1_unpack_chain hq_src $qN; v1_norm_addrs))
  let splitErrDstTac ←
      `(tactic| (iDestruct (Entails.of_eq (v1_uninit_split_eq (ab 0 + 224#64) $errSz $errRemSz 240 (by decide) (by decide))) with [ha224] as [he_dst he_rem]))
  let reclaimSrcTac ←
      `(tactic| (v1_fold_raw (ab 0), raw, $qN, $has8, hraw.1 as hraw_src_re
                 iMod (ptsTo_raw_to_uninit (ab 0) raw hraw.1) with [hraw_src_re] as hu_src))
  let reclaimErrDstTac ←
      `(tactic| (v1_fold_raw (ab 0 + 224#64), raw, $qN, $has8, hraw.1 as hraw_ed
                 iMod (ptsTo_raw_to_uninit (ab 0 + 224#64) raw hraw.1) with [hraw_ed] as hu_ed
                 iMod (ptsTo_u64_to_uninit (ab 0 + BitVec.ofNat 64 $errSpOff) msgPtr) as hu_sp
                 iDestruct (v1_uninit_rejoin_off (ab 0) 224 $innerSz 8 $errSpOff $errSz (by decide) (by decide) (by decide)) with [hu_ed hu_sp] as hu_ed8
                 iDestruct (v1_uninit_rejoin_off (ab 0) 224 $errSz $errRemSz $errEndOff 240 (by decide) (by decide) (by decide)) with [hu_ed8 he_rem] as ha224'))
  let errBranchTac ← if isNeZero.getNat == 1 then
      `(tactic| (wp_branch hbr_err; rotate_left; · exfalso; exact hne0 (by simpa using hbr_err)))
    else `(tactic| (wp_branch hbr_err; · exfalso; exact hne0 (by simpa using hbr_err)))
  let okBranchTac ← if isNeZero.getNat == 1 then
      `(tactic| (wp_branch hbr_ok; · exfalso; simp [hpe.1] at hbr_ok))
    else `(tactic| (wp_branch hbr_ok; rotate_left; · exfalso; simp [hpe.1] at hbr_ok))
  let errFinishTac ← if isCs then
      `(tactic| (
        iMod (ptsTo_u64_to_uninit (ab 0 + 448#64) msgPtr) as hu_sp
        iDestruct (v1_uninit_rejoin_off (ab 0) 448 8 8 456 16 (by decide) (by decide) (by decide)) with [hu_sp he_rem] as hu16
        iDestruct (v1_uninit_rejoin_off (ab 0) 448 16 240 464 256 (by decide) (by decide) (by decide)) with [hu16 ha464] as ha448))
    else
      `(tactic| (
        iDestruct (v1_uninit_rejoin_eq (ab 0) $innerSz $padSz 224 (by decide) (by decide)) with [hu_src ha_pad] as ha0'
        iMod (ptsTo_u64_to_uninit (ab 0 + BitVec.ofNat 64 $errSpOff) msgPtr) as hu_sp
        iDestruct (v1_uninit_rejoin_off (ab 0) $errSpOff 8 $errRemSz $errEndOff $relocRemSz (by decide) (by decide) (by decide)) with [hu_sp he_rem] as he_tail))
  let relocStepsTac ← match okExtraJumps.getNat with
    | 0 => `(tactic| v1_wp_steps)
    | 1 => `(tactic| (v1_wp_steps; wp_jump; v1_wp_steps))
    | _ => `(tactic| (v1_wp_steps; wp_jump; v1_wp_steps; wp_jump; v1_wp_steps))
  let okFinishTac ← if isCs then
      `(tactic| (
        v1_fold_raw (ab 0), raw, $qN, $has8, hraw.1 as hraw_src_re
        $reclaimErrDstTac:tactic
        rw [hpe.1]
        iApply (v1_arm_cs_b109_ok $d rest0 len hb_msg curM cur rest' v' pa' sa' ⟨by omega, by omega, hvec', hloop', hb'⟩ hih raw H hraw); iFrame))
    else
      `(tactic| (
        $reclaimErrDstTac:tactic
        iDestruct (Entails.of_eq (v1_uninit_split_eq (ab 0 + 464#64) $innerSz $relocRemSz 240 (by decide) (by decide))) with [ha464] as [hr_dst hr_rem]
        v1_wp_steps
        $reclaimSrcTac:tactic
        iDestruct (v1_uninit_rejoin_eq (ab 0) $innerSz $padSz 224 (by decide) (by decide)) with [hu_src ha_pad] as ha0'
        have hspec_dr3 := fnSpecAt_atom_add_zero (fnSpecAt_dropGlue (($d).drop_opt_inner_ok msgPtr curM pa' sa'))
        rw [show pl.atomAddr dropOptInnerStateAtom.id + 0#64 = (v1Cfg pl (v1Mcs $d)).symAddr 3 from rfl] at hspec_dr3
        v1_call_drop3 hchk_dr3, hspec_dr3, hb_msg, hctx, hm, hh' => hpostDr3
        iDestruct hpostDr3 as ⟨%pa2, %hpa2, hu_msg, hh2⟩
        iDestruct (Entails.of_eq (v1_uninit_split_eq msgPtr 8 216 224 (by decide) (by decide))) with [hu_msg] as [hm_tag hm_216]
        iDestruct (Entails.of_eq (v1_uninit_split_eq (msgPtr + 8#64) $innerSz $tailSz 216 (by decide) (by decide))) with [hm_216] as [hm_in hm_tl]
        $relocStepsTac:tactic
        v1_fold_raw (ab 0 + 464#64), raw, $qN, $has8, hraw.1 as hraw_rl
        iMod (ptsTo_raw_to_uninit (ab 0 + 464#64) raw hraw.1) with [hraw_rl] as hu_rl
        iDestruct (v1_uninit_rejoin_off (ab 0) 464 $innerSz $relocRemSz $relocEndOff 240 (by decide) (by decide) (by decide)) with [hu_rl hr_rem] as ha464'
        iDestruct (uninit_704_rejoin_slow (ab 0)) with [ha0' ha224' ha464'] as ha704'
        v1_fold_raw (msgPtr + 8#64), raw, $qN, $has8, hraw.1 as hraw_m
        iAssert ($subOwn block (msgPtr + 8#64) .full v') with [hraw_m hH] as hsub_m
        · iApply (hraw.2 (msgPtr + 8#64) (add_bnd_v2 (off := 8) (sz := $innerSz) (by omega))); iFrame
        iMaterialize hm_tl as ⟨%tl_m, %htl_m, htl_mp⟩
        iAssert (V1StatePBOwn block msgPtr .full { curM with innerState := some (.$ctor v') }) with [hm_tag hsub_m htl_mp] as hm_fin
        · unfold V1StatePBOwn AtomSep.ptsToU64; dsimp only; iExists tl_m; iSplit; { exact ⟨hb_msg, htl_m⟩ }
          try rw [BitVec.add_assoc msgPtr 8#64 (BitVec.ofNat 64 $innerSz)]
          try rw [show (8#64 : BitVec 64) + BitVec.ofNat 64 $innerSz = BitVec.ofNat 64 $msgEndOff from rfl]
          try rw [show (8 + $innerSz : Nat) = $msgEndOff from rfl]
          try rw [show (4#64 &&& 0xffffffffffff#64 ||| 0x8000000000000000#64 : BitVec 64) = 0x8000000000000004#64 from rfl]
          try rw [show (0x8000000000000004#64 : BitVec 64) + 1#64 = 0x8000000000000005#64 from rfl]
          iFrame
        wp_jump; rw [hpe.1]
        iApply (v1_b114_ok $d rest0 len cur rest' { curM with innerState := some (.$ctor v') } pa2 sa'
          ⟨by omega, by omega, hvec', hloop', v1_loopBudgetU_mono_phys hpa2 hb'⟩ hih); iFrame))
  `(
    private theorem $slowThmName (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType)
        (curPhys curSlots : Nat)
        (hctxL : V1LoopCtx $d msg bs rest0 len physAvail slotsAvail ab curM cur rest $tagLit wt_f curPhys curSlots)
        (hih : V1LoopIH $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur)
        (hne_ctor : ∀ v, curM.innerState ≠ some (.$ctor v)) :
        (ctx ∗ ptsToUninit (ab 0) 704 ∗ V1StatePBOwn block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bSlow $slowArgs := by
      rcases hctxL with ⟨hab0, hbs_max, hdv0, hr0_le, hlen_le, hcur_le, hvec_cur, hgt, hlt_dv, hdk, hloop_eq, hb⟩
      have hcb := ($d).calleeStackU_bounds; have hmax_lt := ($d).codec.h_maxWireLen_lt
      have hchk_sub : (v1Cfg pl (v1Mcs $d)).checkCall (some $subSym) 3 1 (CallSig.c 3 1 (($d).codec.stackNeedU 2 5600) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs $d) $subSym 3 1 (($d).codec.stackNeedU 2 5600) (hstk := hcb.1)
      have hchk_dr3 : (v1Cfg pl (v1Mcs $d)).checkCall (some 3) 1 0 (CallSig.c 1 0 ($d).dropInnerStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs $d) 3 1 0 ($d).dropInnerStack (hstk := hcb.2.1)
      have hwt_tr8 : wt_f.toU32.truncate 8 = (wt_f.toU32.setWidth 64).truncate 8 := by cases wt_f <;> decide
      have hmf_eq : ∀ d, V1State.mergeField curM $tagLit wt_f rest d =
          (mergeMessage $subMf wt_f default rest d >>= fun (v', rest') => .ok ({ curM with innerState := some (.$ctor v') }, rest')) := by
        intro d; unfold V1State.mergeField V1State.InnerState.merge
        cases hst : curM.innerState with
        | none => simp [Bind.bind, Except.bind]; cases mergeMessage $subMf wt_f default rest d <;> rfl
        | some st => cases st <;> (simp_all [Bind.bind, Except.bind]; try (cases mergeMessage $subMf wt_f default rest d <;> rfl))
      have hcan_sc : mode = .canon → ∀ f' p s, v1StateStepCanon () curM $tagLit wt_f rest = some (f', p, s) →
          f' = () ∧ ∃ rf, mergeMsgCanon $subMf $subSc wt_f () default rest 99 = some (rf, p, s) := by
        intro _ f' p s hsc
        cases hst : curM.innerState with
        | none => simp [v1StateStepCanon, hst] at hsc; split at hsc <;> simp_all
        | some _ => simp [v1StateStepCanon, hst] at hsc
      have ⟨hsp_p, hsp_s, hsp_can, hcan_eq⟩ := v1_sub_need_le_u $d msg bs physAvail slotsAvail
        $subSc hgt hdk hmf_eq hcan_sc hb
      have hspec_sub := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
        (sub_message_merge_u_ok (($d).$mergeField wt_f (ab 0) bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq default rest curPhys curSlots
          (by omega) (by change ($subVec default) + rest.length ≤ _; rw [show ($subVec default) = 0 from rfl]; omega) hsp_can)))
      change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit ((v1Cfg pl (v1Mcs $d)).symAddr $subSym) _ at hspec_sub
      iStart as [#hctx ha704 hm hcur hdata hh]
      iDestruct (v1StatePBOwn_peek_word0_spec block msgPtr curM) with [hm] as ⟨%w_p, %Rest_p, %hpk, hw_p, hR_p⟩
      have hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64 := hpk.1
      iDestruct (hpk.2.2) with [hw_p hR_p] as hm
      iDestruct (Entails.of_eq (uninit_704_for_slow (ab 0))) with [ha704] as [ha0 [ha224 ha464]]
      $initDefTac:tactic
      pm_call_submsg hctx, hspec_sub,
        (subMessageMergeV2Spec $subOwn $subOwn $subMf heap block wt_f 99 3
          (ab 0) bufPtrPtr slicePtr dataPtr dq default bs rest curPhys curSlots
          (msgPhysNeedU mode $subMf $subSc ($d).codec.stepPhys ($d).codec.errPhys 3 wt_f () default rest 99)
          (msgSlotsNeedU mode $subMf $subSc ($d).codec.stepSlots ($d).codec.errSlots 3 wt_f () default rest 99)
          (($d).codec.stackNeedU 2 5600)),
        [hdef hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by decide, by omega, hsp_p, hsp_s⟩ => retSub hpostSub
      rcases hsub : mergeMessage $subMf wt_f default rest 99 with esub | ⟨v', rest'⟩
      · dsimp only; iDestruct hpostSub as ⟨%mSub, %pa', %sa', %hpe, hsub_e, hb', hs', hd', herr, hh'⟩
        iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retSub) (k := 3)) with [herr] as [%hne0 herr]
        obtain ⟨hlin, e, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩ := v1_sub_err_rem_u $d msg bs physAvail slotsAvail
          (subSc := $subSc) hdv0 hlen_le hgt hdk (hmf_eq 99) hsub hloop_eq hb hpe.1 hpe.2
        subst hlin
        iDestruct ($relocLem block mSub (ab 0) (show (ab 0).toNat + $innerSz ≤ 2 ^ 64 by omega)) with [hsub_e] as ⟨%raw, %H, %hraw, hraw_p, hH⟩
        $splitSrcTac:tactic; $splitErrDstTac:tactic; v1_wp_steps; $errBranchTac:tactic
        $reclaimSrcTac:tactic
        v1_fold_raw (ab 0 + 224#64), raw, $qN, $has8, hraw.1 as hraw_dst
        iAssert ($subOwn block (ab 0 + 224#64) .full mSub) with [hraw_dst hH] as hsub_dst
        · iApply (hraw.2 (ab 0 + 224#64) (add_bnd_v2 (off := 224) (sz := $innerSz) (by omega))); iFrame
        $errFinishTac:tactic
        iApply ($dropErrName $d rest0 len hab0 curM mSub retSub ⟨rfl, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩); dsimp only [V1ErrRes]; v1_norm_addrs; iFrame
      · dsimp only; iDestruct hpostSub as ⟨%pa', %sa', %hpe, hsub_ok, hcur', hd', hh'⟩
        have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
        have hvec' : v1MaxVecLen { curM with innerState := some (.$ctor v') } + rest'.length ≤ ($d).codec.maxVecCap := by
          have hv := $vecLem hsub; have hdef0 : ($subVec (default : $subTy)) = 0 := rfl
          change ($subVec v') + rest'.length ≤ ($subVec (default : $subTy)) + rest.length at hv
          rw [hdef0] at hv; change ($subVec v') + rest'.length ≤ ($d).codec.maxVecCap; omega
        have ⟨hloop', hb'⟩ := v1_sub_ok_loopU $d msg bs physAvail slotsAvail hgt hdk (hmf_eq 99) hsub hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
        iDestruct ($relocLem block v' (ab 0) (show (ab 0).toNat + $innerSz ≤ 2 ^ 64 by omega)) with [hsub_ok] as ⟨%raw, %H, %hraw, hraw_p, hH⟩
        $splitSrcTac:tactic; $splitErrDstTac:tactic; v1_wp_steps; $okBranchTac:tactic
        $okFinishTac:tactic

    def_v1_fast_arm $thmName $slowThmName $tagLit $tagWord $bFirst $subSym $armOrder $fastModeLit
      $subMf $subSc $subOwn $ctor $mergeField $vecLem
  )

def_v1_tagged_arm v1_arm_ks 2#32 0x8000000000000001#64 160 56 10 0 34 81 17 0 0 1 0 104 96 48 0 0
  V1State.Chunked.KeysSampled V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon ChunkedKeysSampledPBOwn
  (fun (v : V1State.Chunked.KeysSampled) => optEncMax v.sendingHdr) keysSampled merge_ks_ok relocatable_chunkedKeysSampled chunkedKS_mergeMessage_vec_le v1_drop_ks

def_v1_tagged_arm v1_arm_hs 3#32 0x8000000000000002#64 176 40 11 0 25 60 15 0 0 2 2 80 72 48 136 32
  V1State.Chunked.HeaderSent V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon ChunkedHeaderSentPBOwn
  (fun (v : V1State.Chunked.HeaderSent) => Nat.max (optEncMax v.sendingEk) (optDecMax v.receivingCt1)) headerSent merge_hs_ok relocatable_chunkedHeaderSent chunkedHS_mergeMessage_vec_le v1_drop_hs

def_v1_tagged_arm v1_arm_cr 4#32 0x8000000000000003#64 160 56 10 0 28 62 16 1 0 1 0 104 96 48 0 0
  V1State.Chunked.Ct1Received V1State.Chunked.Ct1Received.mergeField chunkedCRStepCanon ChunkedCt1ReceivedPBOwn
  (fun (v : V1State.Chunked.Ct1Received) => optEncMax v.sendingEk) ct1Received merge_cr_ok relocatable_chunkedCt1Received chunkedCR_mergeMessage_vec_le v1_drop_cr

def_v1_tagged_arm v1_arm_escr 5#32 0x8000000000000004#64 144 72 9 0 19 49 22 0 0 1 0 104 96 32 0 0
  V1State.Chunked.EkSentCt1Received V1State.Chunked.EkSentCt1Received.mergeField chunkedESCRStepCanon ChunkedEkSentCt1ReceivedPBOwn
  (fun (v : V1State.Chunked.EkSentCt1Received) => optDecMax v.receivingCt2) ekSentCt1Received merge_escr_ok relocatable_chunkedEkSentCt1Received chunkedESCR_mergeMessage_vec_le v1_drop_escr

def_v1_tagged_arm v1_arm_nhr 6#32 0x8000000000000005#64 96 120 6 0 37 83 21 0 1 0 1 40 32 48 0 0
  V1State.Chunked.NoHeaderReceived V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon ChunkedNoHeaderReceivedPBOwn
  (fun (v : V1State.Chunked.NoHeaderReceived) => optDecMax v.receivingHdr) noHeaderReceived merge_nhr_ok relocatable_chunkedNoHeaderReceived chunkedNHR_mergeMessage_vec_le v1_drop_nhr

def_v1_tagged_arm v1_arm_hr 7#32 0x8000000000000006#64 120 96 7 1 40 85 19 0 0 1 0 80 72 32 0 0
  V1State.Chunked.HeaderReceived V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon ChunkedHeaderReceivedPBOwn
  (fun (v : V1State.Chunked.HeaderReceived) => optDecMax v.receivingEk) headerReceived merge_hr_ok relocatable_chunkedHeaderReceived chunkedHR_mergeMessage_vec_le v1_drop_hr

def_v1_tagged_arm v1_arm_cs 8#32 0x8000000000000007#64 224 0 14 0 31 64 13 0 2 0 2 128 120 48 184 32
  V1State.Chunked.Ct1Sampled V1State.Chunked.Ct1Sampled.mergeField chunkedCSStepCanon ChunkedCt1SampledPBOwn
  (fun (v : V1State.Chunked.Ct1Sampled) => Nat.max (optEncMax v.sendingCt1) (optDecMax v.receivingEk)) ct1Sampled merge_cs_ok relocatable_chunkedCt1Sampled chunkedCS_mergeMessage_vec_le v1_drop_cs

def_v1_tagged_arm v1_arm_ercs 9#32 0x8000000000000008#64 184 32 11 1 46 96 23 0 0 1 0 128 120 48 0 0
  V1State.Chunked.EkReceivedCt1Sampled V1State.Chunked.EkReceivedCt1Sampled.mergeField chunkedERCSStepCanon ChunkedEkReceivedCt1SampledPBOwn
  (fun (v : V1State.Chunked.EkReceivedCt1Sampled) => optEncMax v.sendingCt1) ekReceivedCt1Sampled merge_ercs_ok relocatable_chunkedEkReceivedCt1Sampled chunkedERCS_mergeMessage_vec_le v1_drop_ercs

def_v1_tagged_arm v1_arm_ca 10#32 0x8000000000000009#64 168 48 10 1 22 51 20 0 2 2 0 128 120 32 0 0
  V1State.Chunked.Ct1Acknowledged V1State.Chunked.Ct1Acknowledged.mergeField chunkedCAStepCanon ChunkedCt1AcknowledgedPBOwn
  (fun (v : V1State.Chunked.Ct1Acknowledged) => optDecMax v.receivingEk) ct1Acknowledged merge_ca_ok relocatable_chunkedCt1Acknowledged chunkedCA_mergeMessage_vec_le v1_drop_ca

def_v1_tagged_arm v1_arm_c2s 11#32 0x800000000000000a#64 112 104 7 0 43 87 14 0 1 1 1 56 48 48 0 0
  V1State.Chunked.Ct2Sampled V1State.Chunked.Ct2Sampled.mergeField chunkedC2SStepCanon ChunkedCt2SampledPBOwn
  (fun (v : V1State.Chunked.Ct2Sampled) => optEncMax v.sendingCt2) ct2Sampled merge_c2s_ok relocatable_chunkedCt2Sampled chunkedC2S_mergeMessage_vec_le v1_drop_c2s

/-! ### Dedicated Arm 1 (`KU`: direct 56B merge at `ab 0 + 224` + inline 2-vec auth drop) -/

private theorem v1_split_tail_4x8 (p : BitVec 64) (t : List (BitVec 8)) (h32 : 32 ≤ t.length) (h48 : t.length ≤ 48) :
    ptsTo ((p + 224#64) + 8#64) .full t =
      (ptsTo (p + 232#64) .full (leBytes64 (word64OfBytesLE t 0)) ∗
       ptsTo (p + 240#64) .full (leBytes64 (word64OfBytesLE (t.drop 8) 0)) ∗
       ptsTo (p + 248#64) .full (leBytes64 (word64OfBytesLE (t.drop 16) 0)) ∗
       ptsTo (p + 256#64) .full (leBytes64 (word64OfBytesLE (t.drop 24) 0)) ∗
       ptsTo (p + 264#64) .full (t.drop 32)) := by
  have sp8 : ∀ (q : BitVec 64) (xs : List (BitVec 8)), 8 ≤ xs.length → xs.length ≤ 48 →
      ptsTo q .full xs = (ptsTo q .full (leBytes64 (word64OfBytesLE xs 0)) ∗ ptsTo (q + 8#64) .full (xs.drop 8)) := by
    intro q xs h8 hle
    have htk : leBytes64 (word64OfBytesLE xs 0) = xs.take 8 := by simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := xs) (off := 0) h8
    conv_lhs => rw [← List.take_append_drop 8 xs, ← htk]
    have ha := ptsTo_append (addr := q) (dq := .full) (bs1 := leBytes64 (word64OfBytesLE xs 0)) (bs2 := xs.drop 8) (by rw [length_leBytes64, List.length_drop]; omega)
    rwa [length_leBytes64] at ha
  rw [BitVec.add_assoc, show (224#64 + 8#64 : BitVec 64) = 232#64 from rfl, sp8 _ t (by omega) (by omega),
      BitVec.add_assoc, show (232#64 + 8#64 : BitVec 64) = 240#64 from rfl, sp8 _ (t.drop 8) (by simp; omega) (by simp; omega), List.drop_drop,
      BitVec.add_assoc, show (240#64 + 8#64 : BitVec 64) = 248#64 from rfl, sp8 _ (t.drop 16) (by simp; omega) (by simp; omega), List.drop_drop,
      BitVec.add_assoc, show (248#64 + 8#64 : BitVec 64) = 256#64 from rfl, sp8 _ (t.drop 24) (by simp; omega) (by simp; omega), List.drop_drop,
      BitVec.add_assoc, show (256#64 + 8#64 : BitVec 64) = 264#64 from rfl]

private theorem v1_rejoin_ku_6w (p : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 64)
    (tail : List (BitVec 8)) (n rem : Nat) (ht : tail.length = n) (hsum : 264 + n + rem = 704) :
    (ptsToUninit p 224 ∗ ptsTo (p + 224#64) .full (leBytes64 w0) ∗
     ptsTo (p + 232#64) .full (leBytes64 w1) ∗ ptsTo (p + 240#64) .full (leBytes64 w2) ∗
     ptsTo (p + 248#64) .full (leBytes64 w3) ∗ ptsTo (p + 256#64) .full (leBytes64 w4) ∗
     ptsTo (p + 264#64) .full tail ∗ ptsToUninit (p + BitVec.ofNat 64 (264 + n)) rem) ⊢
    |==> ptsToUninit p 704 := by
  iStart as [ha0 h0 h1 h2 h3 h4 h5 hrem]
  iMod (ptsTo_u64_to_uninit (p + 224#64) w0) with [h0] as u0
  iMod (ptsTo_u64_to_uninit (p + 232#64) w1) with [h1] as u1
  iMod (ptsTo_u64_to_uninit (p + 240#64) w2) with [h2] as u2
  iMod (ptsTo_u64_to_uninit (p + 248#64) w3) with [h3] as u3
  iMod (ptsTo_u64_to_uninit (p + 256#64) w4) with [h4] as u4
  iMod (ptsTo_raw_to_uninit (p + 264#64) tail ht) with [h5] as u5
  iDestruct (uninit_rejoin_at p 224 8 (by decide)) with [ha0 u0] as ua1
  iDestruct (uninit_rejoin_at p 232 8 (by decide)) with [ua1 u1] as ua2
  iDestruct (uninit_rejoin_at p 240 8 (by decide)) with [ua2 u2] as ua3
  iDestruct (uninit_rejoin_at p 248 8 (by decide)) with [ua3 u3] as ua4
  iDestruct (uninit_rejoin_at p 256 8 (by decide)) with [ua4 u4] as ua5
  iDestruct (v1_uninit_rejoin_eq p 264 n (264 + n) rfl (by omega)) with [ua5 u5] as ua6
  iDestruct (v1_uninit_rejoin_eq p (264 + n) rem 704 hsum (by decide)) with [ua6 hrem] as ha704
  iFrame

private theorem v1_arm_ku_b111_ok (hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (curM : V1State) (cur rest' : List (BitVec 8)) (v' : V1State.Chunked.KeysUnsampled) (pa' sa' : Nat)
    (hok : V1OkStep deps msg bs rest0 len physAvail slotsAvail cur { curM with innerState := some (.keysUnsampled v') } rest' pa' sa')
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur)
    (raw : List (BitVec 8)) (H : SepProp)
    (hraw : raw.length = 56 ∧ ∀ q, q.toNat + 56 ≤ 2 ^ 64 → (ptsTo q .full raw ∗ H) ⊢ ChunkedKeysUnsampledPBOwn block q .full v') :
    (ctx ∗ ptsToUninit (ab 0) 224 ∗ ptsToUninit (ab 0 + 280#64) 424 ∗
      ptsTo (ab 0 + 224#64) .full (leBytes64 (u64At raw 0)) ∗ ptsTo (ab 0 + 232#64) .full (leBytes64 (u64At raw 8)) ∗
      ptsTo (ab 0 + 240#64) .full (leBytes64 (u64At raw 16)) ∗ ptsTo (ab 0 + 248#64) .full (leBytes64 (u64At raw 24)) ∗
      ptsTo (ab 0 + 256#64) .full (leBytes64 (u64At raw 32)) ∗
      ptsTo (ab 0 + 264#64) .full (leBytes128 (word128OfBytesLE (raw.drop 40) 0)) ∗ H ∗
      V1StatePBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa') ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 111
      [.i64 msgPtr, .i64 (u64At raw 24), .i64 (u64At raw 32), .i64 (u64At raw 0), .i64 (u64At raw 8),
       .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 0#64, .i64 slicePtr,
       .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr] := by
  have hcb := deps.calleeStackU_bounds
  have hchk3 : (v1Cfg pl (v1Mcs deps)).checkCall (some 3) 1 0 (CallSig.c 1 0 deps.dropInnerStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 3 1 0 deps.dropInnerStack (hstk := hcb.2.1)
  have hspec3 := fnSpecAt_atom_add_zero (fnSpecAt_dropGlue (deps.drop_opt_inner_ok msgPtr curM pa' sa'))
  rw [show pl.atomAddr dropOptInnerStateAtom.id + 0#64 = (v1Cfg pl (v1Mcs deps)).symAddr 3 from rfl] at hspec3
  iStart as [#hctx ha0 ha280 hk0 hk1 hk2 hk3 hk4 hk5 hH hm hcur' hd' hh']
  pm_call_drop hctx, hspec3,
    (dropGlueV2Spec heap msgPtr 224 (V1StatePBOwn block msgPtr .full curM) pa' sa' deps.dropInnerStack),
    [hm hh'], ⟨rfl, hb_msg⟩ => hpost3
  iDestruct hpost3 as ⟨%pa2, %hpa2, hu_msg, hh2⟩
  iDestruct (Entails.of_eq (uninit_split_at msgPtr 64 160 (by decide))) with [hu_msg] as [hm_64 hm_tl]
  v1_wp_steps
  iAssert (ptsToU64 (ab 0 + 224#64) .full (u64At raw 0) ∗ ptsToU64 ((ab 0 + 224#64) + 8#64) .full (u64At raw 8) ∗
    ptsToU64 ((ab 0 + 224#64) + 0x10#64) .full (u64At raw 16) ∗ ptsToU64 ((ab 0 + 224#64) + 0x18#64) .full (u64At raw 24) ∗
    ptsToU64 ((ab 0 + 224#64) + 0x20#64) .full (u64At raw 32) ∗
    ptsTo ((ab 0 + 224#64) + 0x28#64) .full (leBytes128 (word128OfBytesLE (raw.drop 40) 0)))
    with [hk0 hk1 hk2 hk3 hk4 hk5] as hku_src
  · v1_norm_addrs; iFrame
  iMod (ptsTo_56_ku_to_uninit (ab 0 + 224#64) raw hraw.1) with [hku_src] as hu56
  iDestruct (uninit_rejoin_off (ab 0) 224 56 424 (by decide)) with [hu56 ha280] as ha480'
  iDestruct (v1_uninit_rejoin_eq (ab 0) 224 480 704 (by decide) (by decide)) with [ha0 ha480'] as ha704'
  iApply (v1_cut_wand_eq (ptsTo_56_ku (msgPtr + 8#64) raw hraw.1)); v1_norm_addrs; iFrame; iIntros hraw_m
  iAssert (ChunkedKeysUnsampledPBOwn block (msgPtr + 8#64) .full v') with [hraw_m hH] as hku_m
  · iApply (hraw.2 (msgPtr + 8#64) (add_bnd_v2 (off := 8) (sz := 56) (by omega))); iFrame
  iMaterialize hm_tl as ⟨%tl_m, %htl_m, htl_mp⟩
  iApply (v1_cut_wand (V1StatePBOwn block msgPtr .full { curM with innerState := some (.keysUnsampled v') }) _)
  iSplitR [ha704' hcur' hd' hh2]
  · unfold V1StatePBOwn; dsimp only; iExists tl_m; iSplit; { exact ⟨hb_msg, htl_m⟩ }; v1_norm_addrs; iFrame
  iIntros hm_fin
  wp_jump; wp_steps; wp_jump; wp_steps; wp_jump
  iApply (v1_b114_ok deps rest0 len cur rest' { curM with innerState := some (.keysUnsampled v') } pa2 sa' (hok.mono_phys hpa2) hih); iFrame

private theorem v1_arm_ku_slow (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType)
    (curPhys curSlots : Nat)
    (hctxL : V1LoopCtx deps msg bs rest0 len physAvail slotsAvail ab curM cur rest 1#32 wt_f curPhys curSlots)
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur)
    (hne_ku : ∀ v, curM.innerState ≠ some (.keysUnsampled v)) :
    (ctx ∗ ptsToUninit (ab 0) 704 ∗ V1StatePBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 75
      [.i64 bufPtrPtr, .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 (wt_f.toU32.setWidth 64),
       .i64 msgPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  rcases hctxL with ⟨hab0, hbs_max, hdv0, hr0_le, hlen_le, hcur_le, hvec_cur, hgt, hlt_dv, hdk, hloop_eq, hb⟩
  have hcb := deps.calleeStackU_bounds; have hstk := deps.codec.baseCalleeStack_bounds; have hmax_lt := deps.codec.h_maxWireLen_lt
  have hchk18 : (v1Cfg pl (v1Mcs deps)).checkCall (some 18) 3 1 (CallSig.c 3 1 (deps.codec.stackNeedU 2 5600) .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 18 3 1 (deps.codec.stackNeedU 2 5600) (hstk := hcb.1)
  have hwt_tr8 : wt_f.toU32.truncate 8 = (wt_f.toU32.setWidth 64).truncate 8 := by cases wt_f <;> decide
  have hmf_eq : ∀ d, V1State.mergeField curM 1#32 wt_f rest d =
      (mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f default rest d >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (.keysUnsampled v') }, rest')) := by
    intro d; unfold V1State.mergeField V1State.InnerState.merge
    cases hst : curM.innerState with
    | none => simp [Bind.bind, Except.bind]; cases mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f default rest d <;> rfl
    | some st => cases st <;> (simp_all [Bind.bind, Except.bind]; try (cases mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f default rest d <;> rfl))
  have hcan_sc : mode = .canon → ∀ f' p s, v1StateStepCanon () curM 1#32 wt_f rest = some (f', p, s) →
      f' = () ∧ ∃ rf, mergeMsgCanon V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon wt_f () default rest 99 = some (rf, p, s) := by
    intro _ f' p s hsc; unfold v1StateStepCanon at hsc
    cases hst : curM.innerState with
    | none => simp only [hst, Option.isNone_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hsc; split at hsc <;> simp_all
    | some _ => simp [hst] at hsc
  have ⟨hsp_p, hsp_s, hsp_can, hcan_eq⟩ := v1_sub_need_le_u deps msg bs physAvail slotsAvail chunkedKUStepCanon hgt hdk hmf_eq hcan_sc hb
  have hspec18 := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
    (sub_message_merge_u_ok (deps.merge_ku_ok wt_f (ab 0 + 224#64) bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq default rest curPhys curSlots (by omega) hsp_can)))
  rw [show pl.atomAddr mergeChunkedKeysUnsampledAtom.id + 0#64 = (v1Cfg pl (v1Mcs deps)).symAddr 18 from rfl] at hspec18
  iStart as [#hctx ha704 hm hcur hdata hh]
  iDestruct (v1StatePBOwn_peek_word0_spec block msgPtr curM) with [hm] as ⟨%w_p, %Rest_p, %hpk, hw_p, hR_p⟩
  have hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64 := hpk.1
  iDestruct (hpk.2.2) with [hw_p hR_p] as hm
  iDestruct (Entails.of_eq (uninit_split_at (ab 0) 224 480 (by decide))) with [ha704] as [ha0 ha480]
  iDestruct (Entails.of_eq (uninit_split_at (ab 0 + 224#64) 56 424 (by decide))) with [ha480] as [ha56 ha280]
  iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 224#64) 56 (by decide) (by decide))) with [ha56] as [ha8 ha48]
  wp_steps; iMaterialize ha48 as ⟨%tl_ku, %htl_ku, htl_kup⟩
  iAssert (ChunkedKeysUnsampledPBOwn block (ab 0 + 224#64) .full default) with [ha8 htl_kup] as hdef_ku
  · iApply (Entails.of_eq (rfl : OptUnchunkedKeysUnsampledPBOwn block (ab 0 + 224#64) .full none =
      ChunkedKeysUnsampledPBOwn block (ab 0 + 224#64) .full default))
    unfold OptUnchunkedKeysUnsampledPBOwn; dsimp only
    iExists tl_ku; iSplit; { exact ⟨add_bnd_v2 (off := 224) (sz := 56) (by omega), htl_ku⟩ }
    unfold AtomSep.ptsToU64; dsimp only [nicheMinus2Word]; v1_norm_addrs; iFrame
  pm_call_submsg hctx, hspec18,
    (subMessageMergeV2Spec ChunkedKeysUnsampledPBOwn ChunkedKeysUnsampledPBOwn V1State.Chunked.KeysUnsampled.mergeField
      heap block wt_f 99 3 (ab 0 + 224#64) bufPtrPtr slicePtr dataPtr dq default bs rest curPhys curSlots
      (msgPhysNeedU mode V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon deps.codec.stepPhys deps.codec.errPhys 3 wt_f () default rest 99)
      (msgSlotsNeedU mode V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon deps.codec.stepSlots deps.codec.errSlots 3 wt_f () default rest 99)
      (deps.codec.stackNeedU 2 5600)),
    [hdef_ku hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by decide, by omega, hsp_p, hsp_s⟩ => retSub hpostSub
  rcases hsub : mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f default rest 99 with esub | ⟨v', rest'⟩
  · dsimp only; iDestruct hpostSub as ⟨%mSub, %pa', %sa', %hpe, hsub_e, hb', hs', hd', herr, hh'⟩
    iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retSub) (k := 3)) with [herr] as [%hne0 herr]
    obtain ⟨hlin, e, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩ := v1_sub_err_rem_u deps msg bs physAvail slotsAvail
      (subSc := chunkedKUStepCanon) hdv0 hlen_le hgt hdk (hmf_eq 99) hsub hloop_eq hb hpe.1 hpe.2
    subst hlin
    have hchk0 : (v1Cfg pl (v1Mcs deps)).checkCall (some 0) 3 0 (CallSig.c 3 0 deps.codec.freeStack .sysv) false 0 0 = true :=
      checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 0 3 0 deps.codec.freeStack
        (hstk := by dsimp only [v1Mcs]; have := hcb.2.2.2.1 rfl; omega)
    have herrRem : V1ErrRem deps msg bs physAvail slotsAvail pa' sa' e := ⟨rfl, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩
    rcases huc_c : mSub.uc with _ | u
    · unfold ChunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn; rw [huc_c]; dsimp only
      iDestruct hsub_e as ⟨%t, %ht, hw, htl⟩
      iDestruct (Entails.of_eq (v1_split_tail_4x8 (ab 0) t (by omega) (by omega))) with [htl] as [ht0 [ht1 [ht2 [ht3 ht4]]]]
      iDestruct (ptsToU64_to_raw (ab 0 + 224#64) nicheMinus2Word) with [hw] as hw_r
      v1_wp_steps; wp_branch hzr_e
      · exfalso; exact hne0 (by simpa using hzr_e)
      · wp_steps; wp_branch hcc
        rotate_left; · exfalso; simp [nicheMinus2Word] at hcc
        iMod (v1_rejoin_ku_6w (ab 0) nicheMinus2Word _ _ _ _ (t.drop 32) 16 424 (by simp [ht.2]) (by decide))
          with [ha0 hw_r ht0 ht1 ht2 ht3 ht4 ha280] as ha704'
        iApply (v1_b112_err deps rest0 len curM retSub herrRem); dsimp only [V1ErrRes]; iFrame
    · unfold ChunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn UnchunkedKeysUnsampledPBOwn; rw [huc_c]; dsimp only
      iDestruct hsub_e as ⟨%hbu, hauth, hep⟩
      iDestruct (Entails.of_eq (by rw [BitVec.add_assoc]; rfl :
        ptsToU64 ((ab 0 + 224#64) + 0x30#64) .full u.epoch = ptsToU64 (ab 0 + 272#64) .full u.epoch)) with [hep] as hep
      iMod (ptsToU64_to_uninit_v2 (ab 0 + 272#64) u.epoch) with [hep] as huep
      iDestruct (uninit_rejoin_off (ab 0) 272 8 424 (by decide)) with [huep ha280] as ha272
      rcases ha_c : u.auth with _ | a
      · dsimp only [OptProtoAuthenticatorOwn]; iDestruct hauth as ⟨%t, %ht, hw, htl⟩
        iDestruct (Entails.of_eq (v1_split_tail_4x8 (ab 0) t (by omega) (by omega))) with [htl] as [ht0 [ht1 [ht2 [ht3 ht4]]]]
        iDestruct (ptsToU64_to_raw (ab 0 + 224#64) vecNoneNicheWord) with [hw] as hw_r
        v1_wp_steps; wp_branch hzr_e
        · exfalso; exact hne0 (by simpa using hzr_e)
        · wp_steps; wp_branch hcc
          rotate_left; · exfalso; simp [vecNoneNicheWord] at hcc
          iMod (v1_rejoin_ku_6w (ab 0) vecNoneNicheWord _ _ _ _ (t.drop 32) 8 432 (by simp [ht.2]) (by decide))
            with [ha0 hw_r ht0 ht1 ht2 ht3 ht4 ha272] as ha704'
          iApply (v1_b112_err deps rest0 len curM retSub herrRem); dsimp only [V1ErrRes]; iFrame
      · dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; iDestruct hauth as ⟨%hba, hct, hhmac⟩
        iDestruct (Entails.of_eq (by rw [BitVec.add_assoc]; rfl :
          SpqrByteVecOwn block ((ab 0 + 224#64) + 24#64) .full a.macKey = SpqrByteVecOwn block (ab 0 + 248#64) .full a.macKey)) with [hhmac] as hhmac
        iDestruct (v1_drop_one_byteVec (ab 0 + 224#64) a.rootKey) with [hct] as ⟨%c1, %p1, %hcp1, hc1, hp1, hl1, hr1⟩
        iDestruct (v1_drop_one_byteVec (ab 0 + 248#64) a.macKey) with [hhmac] as ⟨%c2, %p2, %hcp2, hc2, hp2, hl2, hr2⟩
        iDestruct (ptsToU64_to_raw (ab 0 + 224#64) (BitVec.ofNat 64 c1)) with [hc1] as hc1_r
        iDestruct (ptsToU64_to_raw ((ab 0 + 224#64) + 8#64) p1) with [hp1] as hp1_r
        iDestruct (ptsToU64_to_raw (ab 0 + 248#64) (BitVec.ofNat 64 c2)) with [hc2] as hc2_r
        iDestruct (ptsToU64_to_raw ((ab 0 + 248#64) + 8#64) p2) with [hp2] as hp2_r
        v1_norm_addrs; v1_wp_steps
        iMod (v1_rejoin_ku_6w (ab 0) _ _ _ _ _ (leBytes64 (BitVec.ofNat 64 a.macKey.length)) 8 432 (length_leBytes64 _) (by decide))
          with [ha0 hc1_r hp1_r hl1 hc2_r hp2_r hl2 ha272] as ha704'
        wp_branch hzr_e
        · exfalso; exact hne0 (by simpa using hzr_e)
        · wp_steps; wp_branch hcc
          · exfalso; exact cap_add2_not_lt2 hcp1.1 (by simpa using hcc)
          · have hb79 :
                (ctx ∗ ptsToUninit (ab 0) 704 ∗
                  (if c2 = 0 then emp else ptsTo p2 .full a.macKey ∗ ptsToUninit (p2 + BitVec.ofNat 64 a.macKey.length) (c2 - a.macKey.length) ∗ block p2 c2) ∗
                  heap pa' sa' ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM retSub) ⊢
                V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
                  .lengthDelimited 79
                  [.i64 (BitVec.ofNat 64 c2), .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 p2, .i64 retSub,
                   .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr] := by
              iStart as [#hctx ha704' hr2 hh' hres]; wp_steps
              v1_free_bv c2 p2 a.macKey, hcp2, hr2, pa', sa', hh', (iApply (v1_b112_err deps rest0 len curM retSub herrRem); iFrame)
            wp_steps
            v1_free_bv c1 p1 a.rootKey, hcp1, hr1, pa', sa', hh', (iApply (hb79); dsimp only [V1ErrRes]; iFrame)
  · dsimp only; iDestruct hpostSub as ⟨%pa', %sa', %hpe, hsub_ok, hcur', hd', hh'⟩
    have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
    have hvec' : v1MaxVecLen { curM with innerState := some (.keysUnsampled v') } + rest'.length ≤ deps.codec.maxVecCap := by
      dsimp only [v1MaxVecLen, v1InnerMaxVecLen] at hvec_cur ⊢; omega
    have ⟨hloop', hb'⟩ := v1_sub_ok_loopU deps msg bs physAvail slotsAvail hgt hdk (hmf_eq 99) hsub hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
    iDestruct (relocatable_chunkedKeysUnsampled block v' (ab 0 + 224#64) (add_bnd_v2 (off := 224) (sz := 56) (by omega)))
      with [hsub_ok] as ⟨%raw, %H, %hraw, hraw_p, hH⟩
    iDestruct (Entails.of_eq (ptsTo_56_ku (ab 0 + 224#64) raw hraw.1)) with [hraw_p] as [hk0 [hk1 [hk2 [hk3 [hk4 hk5]]]]]
    v1_norm_addrs; v1_wp_steps; wp_branch hzr_ok
    rotate_left; · exfalso; simp [hpe.1] at hzr_ok
    rw [hpe.1]
    iApply (v1_arm_ku_b111_ok deps rest0 len hb_msg curM cur rest' v' pa' sa' ⟨by omega, by omega, hvec', hloop', hb'⟩ hih raw H hraw); iFrame

def_v1_fast_arm v1_arm_ku v1_arm_ku_slow 1#32 0x8000000000000000#64 16 18 3 1
  V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon ChunkedKeysUnsampledPBOwn keysUnsampled merge_ku_ok chunkedKS_mergeMessage_vec_le

/-! ## 5. Main Loop (`B9..B15`, `B8` `skip_field`), Entry (`B0..B4`, `B7`), & Top-Level `AbiCallOk` -/

private theorem v1_wpSwitchG_skip {onJump : Nat → List Val → SepProp} {env : List Val}
    {v k : BitVec 64} {bid : Nat} {argIdxs : List Nat} {rest : List (BitVec 64 × Nat × List Nat)}
    {Δp Δs : AtomSep.IPM.Env SepProp} (hne : v ≠ k)
    (hrest : AtomSep.IPM.EnvsEntails Δp Δs (VDec.V2.wpSwitchG onJump env v rest)) :
    AtomSep.IPM.EnvsEntails Δp Δs (VDec.V2.wpSwitchG onJump env v ((k, bid, argIdxs) :: rest)) :=
  VDec.V2.wpSwitchG_cons_ipm (fun heq => absurd heq hne) (fun _ => hrest)

private theorem v1_wpSwitchG_hit {onJump : Nat → List Val → SepProp} {env : List Val}
    {v k : BitVec 64} {bid : Nat} {argIdxs : List Nat} {rest : List (BitVec 64 × Nat × List Nat)}
    {Δp Δs : AtomSep.IPM.Env SepProp} (heq : v = k)
    (hhit : AtomSep.IPM.EnvsEntails Δp Δs (onJump bid (VDec.IR.envGetList env argIdxs))) :
    AtomSep.IPM.EnvsEntails Δp Δs (VDec.V2.wpSwitchG onJump env v ((k, bid, argIdxs) :: rest)) :=
  VDec.V2.wpSwitchG_cons_ipm (fun _ => hhit) (fun hne => absurd heq hne)

private theorem v1_jt_byte (pl : LinkPlacement) (off : Nat) (b : BitVec 8)
    (hsub : off + 1 ≤ mergeV1StateJtAtom.size)
    (hb : (mergeV1StateJtAtom.bytes.drop off).take 1 = [b]) :
    RODataAtomLoaded mergeV1StateJtAtom pl ⊢
      ptsTo (pl.atomAddr mergeV1StateJtAtom.id + BitVec.ofNat 64 off) .discarded [b] := by
  rw [← hb]; exact roDataAtomLoaded_extract_slice hsub rfl (by decide)

local macro "v1_jt_arm" off:num jtByte:term:max jtWord:term:max tagLit:term:max armThm:ident : tactic => do
  let mkI := Lean.mkIdent
  let v_deps := mkI `deps; let v_pl := mkI `pl; let v_msgPtr := mkI `msgPtr
  let v_rest0 := mkI `rest0; let v_len := mkI `len; let v_curM := mkI `curM
  let v_cur := mkI `cur; let v_rest := mkI `rest; let v_wt := mkI `wt_f
  let v_w0 := mkI `word0; let v_cp := mkI `curPhys; let v_cs := mkI `curSlots
  let v_ht := mkI `ht; let v_hwt := mkI `hwt_val; let v_hpk := mkI `hpk
  let v_hctxL := mkI `hctxL; let v_hih := mkI `hih
  let hctxW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| #$(mkI `hctx):ident)
  let hw0W : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $(mkI `hw0_r):ident)
  let hR0W : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $(mkI `hR0):ident)
  let zeroFix ← if off.getNat == 0 then
      `(tactic| (
        iDestruct (Entails.of_eq (by rw [VDec.V2.bv_add_ofNat_zero] :
          ptsTo (($v_pl).atomAddr mergeV1StateJtAtom.id + 0#64) .discarded [$jtByte] =
          ptsTo (($v_pl).atomAddr mergeV1StateJtAtom.id) .discarded [$jtByte])) with [hjt] as hjt))
    else `(tactic| skip)
  let offRw ← if off.getNat == 0 then
      `(tactic| rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 $tagLit) - 1#32) = 0#64 from rfl, VDec.V2.bv_add_ofNat_zero])
    else
      `(tactic| rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 $tagLit) - 1#32) = BitVec.ofNat 64 $off from rfl])
  `(tactic| (
    iDestruct (Entails.trans ($v_deps).h_ro_jt (v1_jt_byte $v_pl $off $jtByte (by decide) (by decide))) with [$hctxW] as hjt
    $zeroFix:tactic
    rw [$v_ht:ident] at $v_hctxL:ident ⊢; rw [$v_hwt:ident]; wp_steps; $offRw:tactic; wp_steps
    rw [show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 $jtByte) = $jtWord from rfl]
    try dsimp only [GeneratedLean.VDec.SpqrMergeV1StateDecomp.spqrMergeV1State_ir_15]
    refine VDec.V2.wpTermG_switch_step (A := VDec.V2.arm64V2Arch) ?_
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
    repeat (first | apply v1_wpSwitchG_hit rfl | apply v1_wpSwitchG_skip (by decide))
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet]
    iDestruct (raw_to_ptsToU64 $v_msgPtr $v_w0) with [$hw0W] as hw0
    iDestruct (($v_hpk).2.2) with [hw0 $hR0W] as hm
    iApply ($armThm $v_deps $v_rest0 $v_len $v_curM $v_cur $v_rest $v_wt $v_w0 $v_cp $v_cs $v_hctxL ($v_hpk).2.1 $v_hih); iFrame))

private theorem v1_loop_jt (curM : V1State) (cur rest : List (BitVec 8)) (keyVal : BitVec 64)
    (wt_f : WireType) (curPhys curSlots : Nat)
    (hhi_eq : keyVal >>> 32 = 0#64) (htag_ne0 : keyVal.truncate 32 >>> 3 ≠ 0#32)
    (hlt60 : ¬ (96#64 ≤ keyVal)) (hwt_val : keyVal &&& 7#64 = wt_f.toU32.setWidth 64)
    (hctxL : V1LoopCtx deps msg bs rest0 len physAvail slotsAvail ab curM cur rest (keyVal.truncate 32 >>> 3) wt_f curPhys curSlots)
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur) :
    (ctx ∗ ptsToUninit (ab 0) 704 ∗ V1StatePBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 15
      [.i64 (BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3)), .i64 msgPtr,
       .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 bufPtrPtr, .i64 (keyVal &&& 7#64),
       .i64 0x8000000000000000#64, .i64 vecNoneNicheWord, .i64 nicheMinus2Word,
       .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have hcases := v1_tag_cases_lt60 hhi_eq htag_ne0 hlt60
  iStart as [#hctx ha704 hm hcur hdata hh]
  iDestruct (v1StatePBOwn_peek_word0_spec block msgPtr curM) with [hm] as ⟨%word0, %Rest0, %hpk, hw0, hR0⟩
  iDestruct (ptsToU64_to_raw msgPtr word0) with [hw0] as hw0_r
  rcases hcases with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  · v1_jt_arm 0 0x00#8 0x00#64 1#32 v1_arm_ku
  · v1_jt_arm 1 0x42#8 0x42#64 2#32 v1_arm_ks
  · v1_jt_arm 2 0x20#8 0x20#64 3#32 v1_arm_hs
  · v1_jt_arm 3 0x2c#8 0x2c#64 4#32 v1_arm_cr
  · v1_jt_arm 4 0x09#8 0x09#64 5#32 v1_arm_escr
  · v1_jt_arm 5 0x4c#8 0x4c#64 6#32 v1_arm_nhr
  · v1_jt_arm 6 0x58#8 0x58#64 7#32 v1_arm_hr
  · v1_jt_arm 7 0x36#8 0x36#64 8#32 v1_arm_cs
  · v1_jt_arm 8 0x70#8 0x70#64 9#32 v1_arm_ercs
  · v1_jt_arm 9 0x14#8 0x14#64 10#32 v1_arm_ca
  · v1_jt_arm 10 0x64#8 0x64#64 11#32 v1_arm_c2s

private theorem v1_loop (hab0 : (ab 0).toNat + 704 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (fuel : Nat) (curM : V1State) (cur : List (BitVec 8)) (curPhys curSlots : Nat)
    (hfuel : cur.length ≤ fuel) (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hloop_eq : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      curM cur (rest0.length - len.toNat) 99 curPhys curSlots) :
    (ctx ∗ ptsToUninit (ab 0) 704 ∗ V1StatePBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      .lengthDelimited 9
      [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr,
       .i64 msgPtr, .i64 (pl.atomAddr mergeV1StateJtAtom.id), .i64 0x8000000000000000#64,
       .i64 vecNoneNicheWord, .i64 nicheMinus2Word] := by
  have hmax_lt := deps.codec.h_maxWireLen_lt; have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hsp_b := deps.codec.stepPhys_bounds; have hss_b := deps.codec.stepSlots_bounds
  have hcb := deps.calleeStackU_bounds; have hstk := deps.codec.baseCalleeStack_bounds
  have hchk12 : (v1Cfg pl (v1Mcs deps)).checkCall (some 12) 1 2 (CallSig.c 1 2 deps.codec.varintStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 12 1 2 deps.codec.varintStack (hstk := hcb.2.2.1)
  revert curM cur curPhys curSlots hfuel hcur_le hvec_cur hloop_eq hb
  refine Nat.strongRecOn fuel fun fuel ih curM cur curPhys curSlots hfuel hcur_le hvec_cur hloop_eq hb => ?_
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  have hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur :=
    fun nm nc np ns hok => ih nc.length (by have := hok.hlt; omega) nm nc np ns (Nat.le_refl _) hok.hle hok.hvec hok.hloop hok.hb
  iStart as [#hctx ha704 hm hcur hdata hh]
  pm_step_subcur bufPtrPtr, slicePtr, dataPtr, bs, cur, hcur
  wp_branch hls
  · have hle := pm_ofNat_le_of_ls hcur_lt64 hlim_lt64 hls
    wp_steps; wp_branch hne
    · have hne_lim := pm_ofNat_ne_of_subPState hcur_lt64 hlim_lt64 hne
      obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_eof protoPrefixStep_v1State_mergeField hdv0 hlen_le hle hne_lim hloop_eq hb
      subst hlin
      v1_emit_b5_err 0 cur, 8, [], curM, curPhys, curSlots, hmm, (by omega), (by omega),
        (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega), (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega)
    · have heq_lim := pm_ofNat_eq_of_subPState hcur_lt64 hlim_lt64 hne
      obtain ⟨hmm, hpa', hsa'⟩ := loopU_exit_ok protoPrefixStep_v1State_mergeField hdv0 hlen_le heq_lim hloop_eq hb
      have ⟨_, hr0_sub⟩ := decodeVarint_suffix hdv0
      iDestruct (prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim)
        with [hcur] as [%hfin hbuf]
      rw [← hfin] at hmm ⊢; wp_steps; wp_jump
      iApply (v1_b6_ok deps curM cur curPhys curSlots hmm hpa' hsa'); iFrame
  · have hgt := pm_ofNat_gt_of_ls hcur_lt64 hlim_lt64 hls
    have ⟨hp_dv, hs_dv⟩ := loopBudgetU_varint_le deps.codec hgt hb
    have hdv_ok_or_lin := loopBudgetU_decode_varint_ok_or_lin hgt hb
    have hspec12 := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
      (sub_decode_varint_u_ok deps.codec bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega) hdv_ok_or_lin))
    rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = (v1Cfg pl (v1Mcs deps)).symAddr 12 from rfl] at hspec12
    pm_call_dv hctx, hspec12,
      (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack),
      [hcur hdata hh], ⟨rfl, hp_dv, hs_dv⟩ => ret0 ret1 hpostDv
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · dsimp only; iDestruct hpostDv as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
      obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
        (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
      subst hlin; wp_steps; wp_branch hbit
      · iApply (v1_b6_err deps rfl .lengthDelimited curM ret1 0 (by decide) pa' sa' e hmm
          (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega) (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega)); iFrame
      · exfalso; simp [hpe.1] at hbit
    · dsimp only; iDestruct hpostDv as ⟨%hpok, hcur, hdata, hh⟩
      have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
      wp_steps; wp_branch hbit
      · exfalso; simp [hpok.1] at hbit
      rw [hpok.2]; wp_steps; wp_branch hhi
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
          (by simp [decodeKey_err_of_hi32 hdv_k (bne_iff_ne.mp hhi)]) hloop_eq hb
        subst hlin
        v1_emit_b5_err 1 rest, 4, (leBytes64 keyVal), curM, curPhys, curSlots, hmm, (by omega), (by omega),
          (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega), (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega)
      have hhi_eq : keyVal >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi
      wp_steps; wp_branch hwt6
      · have hwt_ge : 6 ≤ (keyVal &&& 7#64).toNat := by
          have hcs : 6#64 ≤ (keyVal &&& 7#64) := by simpa using hwt6
          rw [BitVec.le_def] at hcs; exact hcs
        obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
          (by simp [decodeKey_err_of_wt_ge6 hdv_k hhi_eq (by omega)]) hloop_eq hb
        subst hlin
        v1_emit_b5_err 1 rest, 3, (leBytes64 (keyVal &&& 7#64)), curM, curPhys, curSlots, hmm, (by omega), (by omega),
          (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega), (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega)
      have hwt_lt : (keyVal &&& 7#64).toNat < 6 := by
        have hcs : ¬ (6#64 ≤ (keyVal &&& 7#64)) := by simpa using hwt6
        rw [BitVec.le_def] at hcs; change ¬ (6 ≤ (keyVal &&& 7#64).toNat) at hcs; omega
      wp_steps; wp_branch htag0
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
          (by simp [decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0)]) hloop_eq hb
        subst hlin
        v1_emit_b5_err 0 rest, 5, [], curM, curPhys, curSlots, hmm, (by omega), (by omega),
          (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega), (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega)
      have htag_ne0 : keyVal.truncate 32 >>> 3 ≠ 0#32 := by simpa using htag0
      obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
      wp_steps; wp_branch hge60
      · have hge : 96#64 ≤ keyVal := by simpa using hge60
        have hnot_rng := v1_tag_ge60_not_range hhi_eq hge
        have hsc_none : v1StateStepCanon () curM (keyVal.truncate 32 >>> 3) wt_f rest = none := by
          unfold v1StateStepCanon
          have h12 : ¬ (keyVal.truncate 32 >>> 3 ≤ 11#32) := by bv_omega
          have hne : ∀ k : BitVec 32, k ≤ 11#32 → (keyVal.truncate 32 >>> 3 == k) = false := fun k hk =>
            beq_false_of_ne (fun h => h12 (h ▸ hk))
          simp [hne 1#32 (by decide), hne 2#32 (by decide), hne 3#32 (by decide), hne 4#32 (by decide),
            hne 5#32 (by decide), hne 6#32 (by decide), hne 7#32 (by decide), hne 8#32 (by decide),
            hne 9#32 (by decide), hne 10#32 (by decide), hne 11#32 (by decide)]
        have hlin := loopU_step_not_canon hgt hdk hsc_none hb; subst hlin
        have hchk11 : (v1Cfg pl (v1Mcs deps)).checkCall (some 11) 4 1 (CallSig.c 4 1 deps.codec.skipStack .sysv) false 0 0 = true :=
          checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 11 4 1 deps.codec.skipStack
            (hstk := by dsimp only [v1Mcs]; have := hcb.2.2.2.1 rfl; omega)
        have ⟨hp_sk, hs_sk⟩ := loopBudgetU_has_step_lin hgt rfl hb
        have hspec11 := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
          (sub_skip_field_u_ok deps.codec rfl wt_f (keyVal.truncate 32 >>> 3) 99 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)))
        rw [show pl.atomAddr skipFieldAtom.id + 0#64 = (v1Cfg pl (v1Mcs deps)).symAddr 11 from rfl] at hspec11
        pm_call_skip hctx, hspec11,
          (subSkipFieldV2Spec heap block wt_f (keyVal.truncate 32 >>> 3) 99 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots
            deps.codec.skipPhys deps.codec.skipSlots deps.codec.skipStack),
          [hcur hdata hh], ⟨hwt_tr8.symm, by bv_omega, rfl, rfl, by decide, by omega, by omega⟩ => retSk hpostSk
        rcases hsk : skipField wt_f (keyVal.truncate 32 >>> 3) rest 99 with esk | rest_sk
        · dsimp only; iDestruct hpostSk as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)) with [herr] as [%hne0 herr]
          obtain ⟨_, e, hmm, hpa_rem, hsa_rem⟩ := loopU_err_of_field protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt hdk
            (show V1State.mergeField curM (keyVal.truncate 32 >>> 3) wt_f rest 99 = .error esk by
              unfold V1State.mergeField; simp [hnot_rng, hsk, Bind.bind, Except.bind]) hloop_eq hb
          wp_steps; wp_branch hnz
          · iApply (v1_b6_err deps rfl .lengthDelimited curM retSk 0 (by decide) pa' sa' e hmm
              (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega) (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega)); iFrame
          · exfalso; exact hne0 (by simpa using hnz)
        · dsimp only; iDestruct hpostSk as ⟨%hpok_sk, hcur, hdata, hh⟩
          have ⟨hlt_sk, _⟩ := skipField_suffix hsk
          have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_v1State_mergeField hgt hdk
            (nextM := curM) (rest' := rest_sk)
            (show V1State.mergeField curM (keyVal.truncate 32 >>> 3) wt_f rest 99 = .ok (curM, rest_sk) by
              unfold V1State.mergeField; simp [hnot_rng, hsk, Bind.bind, Except.bind])
            (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
            (fun (h : BudgetMode.linear = .canon) => nomatch h) (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
          try simp only [Nat.sub_zero] at hb'
          wp_steps; wp_branch hnz
          · exfalso; simp [hpok_sk] at hnz
          · iApply (hih curM rest_sk curPhys curSlots ⟨by omega, by omega, by omega, hloop', hb'⟩); iFrame
      · have hlt60 : ¬ (96#64 ≤ keyVal) := by simpa using hge60
        have hwt_val : keyVal &&& 7#64 = wt_f.toU32.setWidth 64 := by
          cases wt_f <;> (dsimp only [WireType.toU32] at hwt_tr8 ⊢; bv_omega)
        iApply (v1_loop_jt deps rest0 len curM cur rest keyVal wt_f curPhys curSlots hhi_eq htag_ne0 hlt60 hwt_val
          ⟨hab0, hbs_max, hdv0, hr0_le, hlen_le, hcur_le, hvec_cur, hgt, hlt_dv, hdk, hloop_eq, hb⟩ hih); iFrame

end V1LoopScope

end V1StateCore

private theorem merge_v1_state_deps_v2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : V1MergeDepsU onExit pl ctx mode heap block)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hvec_init : v1MaxVecLen msg + bs.length ≤ deps.codec.maxVecCap)
    (hcan : mode = .canon →
      (mergeMsgCanon V1State.mergeField v1StateStepCanon wt () msg bs 100).isSome = true) :
    AbiCallOk onExit (pl.atomAddr mergeV1StateAtom.id) ctx
      (prostMessageMergeUnifiedSpec V1StatePBOwn V1StatePBOwn V1State.mergeField
        heap block wt 100 4 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () msg bs 100)
        (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () msg bs 100)
        deps.stackNeedU) := by
  have hmax_lt := deps.codec.h_maxWireLen_lt; have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hcb := deps.calleeStackU_bounds
  have hchk12 : (v1Cfg pl (v1Mcs deps)).checkCall (some 12) 1 2 (CallSig.c 1 2 deps.codec.varintStack .sysv) false 0 0 = true :=
    checkCall_ofFn_c pl spqrMergeV1StateMachCFG spqrMergeV1StateHints (v1Mcs deps) 12 1 2 deps.codec.varintStack (hstk := hcb.2.2.1)
  have hframe : spqrMergeV1StateHints.layout.frameSize < deps.stackNeedU := by
    have h1 := hcb.1
    cases mode <;> (dsimp only [V1MergeDepsU.stackNeedU, spqrMergeV1StateHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed] at h1 ⊢; omega)
  have hchkShape : VDec.V2.checkFnCallSpecShape spqrMergeV1StateMachCFG spqrMergeV1StateHints spqrMergeV1StateIR
      (CallSig.c 3 1 0 .sysv).argLocs (CallSig.c 3 1 0 .sysv).retLocs = true := by dsimp only [CallSig.c]; decide
  refine liftFn_prostMerge_abiCallOk mergeV1StateAtom spqrMergeV1StateMachCFG spqrMergeV1StateHints spqrMergeV1StateIR
    v1StateCallOffs 704 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    deps.h_code_v1 deps.h_ven_v1 spqrMergeV1State_decompiled hframe ?_ (hchkShape := hchkShape)
  intro ab wtVal tailPost hab0 hwt_tr _ _ hp_need hs_need
  rw [v1Mcs_eq deps]
  iStart as [#hctx ha704 hm hbuf hdata hh]
  wp_steps; wp_branch hwt_ne
  · have hne2 := pm_wt_ne2 hwt_tr (by simpa using hwt_ne)
    have hlin := entry_err_wt_is_linear hne2 hcan; subst hlin
    have herr : mergeMessage V1State.mergeField wt msg bs 100 = .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, hne2.symm, Bind.bind, Except.bind]
    iMod (forget_bufCursor_v2 bufPtrPtr slicePtr dataPtr bs) with [hbuf] as [hbp' hsp']
    iDestruct (Entails.of_eq (uninit_704_for_err (ab 0))) with [ha704] as [ha0 [ha48 ha272]]
    iDestruct (Entails.of_eq (uninit_48_for_err10 (ab 0 + 224#64))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
    pm_norm_err_addrs; wp_steps; wp_jump
    have hjoin2 := pm_join2_b8 (ab 0 + 224#64) (wtVal.truncate 8) 2#8
    rw [ProtoMergeV2Defs.bv64_add224_8, ProtoMergeV2Defs.bv64_add224_9] at hjoin2
    iDestruct (hjoin2) with [ha1a ha1b] as htail2
    iApply (v1_b5_err deps rfl wt msg 6 (by decide) [wtVal.truncate 8, 2#8] (by simp) physAvail slotsAvail
      (.unexpectedWireType .lengthDelimited wt) hab0 herr
      (by dsimp only [msgPhysNeedU, mergePhysNeed] at hp_need; rw [herr] at hp_need; dsimp only at hp_need; omega)
      (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hs_need; rw [herr] at hs_need; dsimp only at hs_need; omega)
      (by dsimp only [msgPhysNeedU, mergePhysNeed]; rw [herr]; dsimp only; omega)
      (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [herr]; dsimp only; omega))
    dsimp only [List.length_cons, List.length_nil]; iFrame
  · have hwt2 := pm_wt_eq2 hwt_tr (by simpa using hwt_ne); subst hwt2
    iDestruct (prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs) with [hbuf] as hcur
    have ⟨hp_dv, hs_dv⟩ := need_ge_varint_u deps.codec (by decide) hp_need hs_need
    have hdv_ok_or_lin := entry_dv_ok_or_lin (mf := V1State.mergeField) (sc := v1StateStepCanon) hcan
    have hspec12 := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
      (sub_decode_varint_u_ok deps.codec bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail (by omega) hdv_ok_or_lin))
    rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = (v1Cfg pl (v1Mcs deps)).symAddr 12 from rfl] at hspec12
    pm_call_dv hctx, hspec12,
      (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail
        deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack),
      [hcur hdata hh], ⟨rfl, hp_dv, hs_dv⟩ => ret0 ret1 hpostDv
    rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
    · dsimp only; iDestruct hpostDv as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
      have hlin := entry_err_dv_is_linear hdv0 hcan; subst hlin
      have herr : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error edv := by
        simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, hdv0, Bind.bind, Except.bind]
      wp_steps; wp_branch hbit
      · iApply (v1_b6_err deps rfl .lengthDelimited msg ret1 0 (by decide) pa' sa' edv herr
          (by dsimp only [msgPhysNeedU, mergePhysNeed]; rw [herr]; dsimp only; omega)
          (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [herr]; dsimp only; omega)); iFrame
      · exfalso; simp [hpe.1] at hbit
    · dsimp only; iDestruct hpostDv as ⟨%hpok, hcur, hdata, hh⟩
      have ⟨hlt_dv0, _⟩ := decodeVarint_suffix hdv0
      wp_steps; wp_branch hbit
      · exfalso; simp [hpok.1] at hbit
      rw [hpok.2]; pm_step_subcur bufPtrPtr, slicePtr, dataPtr, bs, rest0, hcur
      wp_branch hcs
      · have hlen_le := pm_le_of_sub_cs (by omega : rest0.length < 2 ^ 64) (by simpa using hcs)
        have hsub_eq : BitVec.ofNat 64 rest0.length - len = BitVec.ofNat 64 (rest0.length - len.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlen_le),
              BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub_eq]; wp_steps; wp_jump
        have hb0 := loopBudgetU_init protoPrefixStep_v1State_mergeField hdv0 hlen_le hcan hp_need hs_need
        dsimp only [spqrMergeV1StateMachCFG, List.getElem?_cons_succ, List.getElem?_cons_zero]
        simp only [VDec.V2.bv_add_ofNat_zero]
        iApply (v1_loop deps rest0 len hab0 hbs_max hdv0 (by omega) hlen_le rest0.length msg rest0 physAvail slotsAvail
          (Nat.le_refl _) (Nat.le_refl _) (by omega) rfl hb0); iFrame
      · have hlen_gt := pm_lt_of_not_cs (by omega : rest0.length < 2 ^ 64) (by simpa using hcs)
        have hlin := entry_err_len_is_linear hdv0 hlen_gt hcan; subst hlin
        obtain ⟨e, herr⟩ := LibsignalBinary.Proofs.Spqr.ProtoMergeStep.mergeMessage_of_bin_none
          protoPrefixStep_v1State_mergeField
          (show CryptoVerification.SpqrV1.Prost.MessageMerge.mergeMessageBin V1State.mergeField .lengthDelimited msg bs 99 = none by
            unfold CryptoVerification.SpqrV1.Prost.MessageMerge.mergeMessageBin; simp [hdv0, Except.toOption, hlen_gt])
        v1_emit_b5_err 0 rest0, 7, [], msg, physAvail, slotsAvail, herr,
          (by dsimp only [msgPhysNeedU, mergePhysNeed] at hp_need; rw [herr] at hp_need; dsimp only at hp_need; omega),
          (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hs_need; rw [herr] at hs_need; dsimp only at hs_need; omega),
          (by dsimp only [msgPhysNeedU, mergePhysNeed]; rw [herr]; dsimp only; omega),
          (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [herr]; dsimp only; omega)

/-! ## 6. Unified & Legacy Top-Level `AbiCallOk` Theorems -/

/-- Verified unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<V1State>`
(`mergeV1StateAtom`, `depth = 100`, `maxStack = 4`). -/
public theorem merge_v1_state_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtoMergeV1Placement pl)
    (hctx : ctx ⊢ ProtoMergeV1CodeCtx pl)
    (hro : ProtoMergeV1CrossROData pl ctx)
    (hdrops : ProtoMergeV1DropDepsU onExit pl ctx mode heap block
      dropInnerStack dropPolyEncStack dropChunkedStack)
    (hbs_max : bs.length ≤ codec.maxWireLen)
    (hvec_init : v1MaxVecLen msg + bs.length ≤ codec.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ codec.growVecPhys ∧ 36 ≤ codec.growVecSlots)
    (hcan : mode = .canon →
      (mergeMsgCanon V1State.mergeField v1StateStepCanon wt () msg bs 100).isSome = true) :
    AbiCallOk onExit (pl.atomAddr mergeV1StateAtom.id) ctx
      (prostMessageMergeUnifiedSpec V1StatePBOwn V1StatePBOwn V1State.mergeField
        heap block wt 100 4 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.mergeField v1StateStepCanon codec.stepPhys codec.errPhys 4 wt () msg bs 100)
        (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon codec.stepSlots codec.errSlots 4 wt () msg bs 100)
        (v1MergeStackNeedU codec dropInnerStack dropPolyEncStack dropChunkedStack)) := by
  let gc {P : SepProp} (h : ProtoMergeV1CodeCtx pl ⊢ P) : ctx ⊢ P := Entails.trans hctx h
  have c_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)
  have c_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)
  have c_pe : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)
  have c_uc_escr : ctx ⊢ CodeAtomLoaded mergeUnchunkedEkSentCt1ReceivedAtom pl := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)
  have c_uc_cs : ctx ⊢ CodeAtomLoaded mergeUnchunkedCt1SentAtom pl := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)
  let deps : V1MergeDepsU onExit pl ctx mode heap block :=
    { codec, dropInnerStack, dropPolyEncStack, dropChunkedStack,
      h_canon_dropInner := hdrops.h_canon_dropInner,
      h_code_v1 := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel),
      h_ro_jt := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel),
      h_ven_v1 := hpl.ven_v1,
      drop_opt_inner_ok := hdrops.drop_opt_inner_ok,
      drop_poly_enc_ok := hdrops.drop_poly_enc_ok,
      drop_chunked_hs_ok := hdrops.drop_chunked_hs_ok,
      drop_chunked_cr_ok := hdrops.drop_chunked_cr_ok,
      drop_chunked_hr_ok := hdrops.drop_chunked_hr_ok,
      drop_chunked_nhr_ok := hdrops.drop_chunked_nhr_ok,
      drop_chunked_escr_ok := hdrops.drop_chunked_escr_ok,
      drop_unchunked_cser_ok := hdrops.drop_unchunked_cser_ok,
      merge_ku_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hc =>
        merge_chunked_keys_unsampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_auth hro.h_ro_cst8_48 hpl.ven_ku hpl.ven_auth,
      merge_ks_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_keys_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pe c_auth hro.h_ro_cst16_30 hro.h_ro_cst8_48 hpl.ven_ks hpl.ven_pe hpl.ven_auth,
      merge_hs_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_header_sent_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pe c_pd c_auth hro.h_ro_cst16_10 hro.h_ro_cst8_48
          hpl.ven_hs hpl.ven_pe hpl.ven_pd hpl.ven_auth,
      merge_cr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct1_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_uc_escr c_pe c_auth hro.h_ro_cst16_20 hro.h_ro_cst8_48
          hpl.ven_cr hpl.ven_uc_escr hpl.ven_pe hpl.ven_auth,
      merge_escr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ek_sent_ct1_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_uc_escr c_pd c_auth hro.h_ro_cst16_60 hro.h_ro_cst8_48
          hpl.ven_escr hpl.ven_uc_escr hpl.ven_pd hpl.ven_auth,
      merge_nhr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_no_header_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pd c_auth hro.h_ro_cst8_48 hpl.ven_nhr hpl.ven_pd hpl.ven_auth,
      merge_hr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_header_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pd c_auth hro.h_ro_cst16_40 hro.h_ro_cst8_48 hpl.ven_hr hpl.ven_pd hpl.ven_auth,
      merge_cs_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct1_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_uc_cs c_pe c_pd c_auth hro.h_ro_cst16_0 hro.h_ro_cst8_48
          hpl.ven_cs hpl.ven_uc_cs hpl.ven_pe hpl.ven_pd hpl.ven_auth,
      merge_ercs_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ek_received_ct1_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pe c_auth hro.h_ro_cst16_70 hro.h_ro_cst8_48 hpl.ven_ercs hpl.ven_pe hpl.ven_auth,
      merge_ca_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct1_acknowledged_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_uc_cs c_pd c_auth hro.h_ro_cst16_50 hro.h_ro_cst8_48
          hpl.ven_ca hpl.ven_uc_cs hpl.ven_pd hpl.ven_auth,
      merge_c2s_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct2_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pe c_auth hro.h_ro_cst8_48 hpl.ven_c2s hpl.ven_pe hpl.ven_auth }
  have hst : deps.stackNeedU = v1MergeStackNeedU codec dropInnerStack dropPolyEncStack dropChunkedStack := by cases mode <;> rfl
  rw [← hst]
  exact merge_v1_state_deps_v2_ok deps wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail hbs_max hvec_init hcan

/-- Verified `0-sorry` `AbiCallOk` contract matching `prostMessageMergeSpec` for
`prost::encoding::message::merge<V1State>` (`mergeV1StateAtom`, `depth = 100`, `maxStack = 4`). -/
public theorem merge_v1_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (codec : SpqrProtoCodecDeps onExit pl ctx m)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtoMergeV1Placement pl)
    (hctx : ctx ⊢ ProtoMergeV1CodeCtx pl)
    (hro : ProtoMergeV1CrossROData pl ctx)
    (hdrops : ProtoMergeV1DropDeps onExit pl ctx m dropInnerStack dropPolyEncStack dropChunkedStack)
    (hbs_max : bs.length ≤ codec.maxWireLen)
    (hvec_init : v1MaxVecLen msg + bs.length ≤ codec.maxVecCap) :
    AbiCallOk onExit (pl.atomAddr mergeV1StateAtom.id) ctx
      (prostMessageMergeSpec V1StatePBOwn V1State.mergeField
        m.Heap m.Block wt 100 4 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed V1State.mergeField codec.stepPhys codec.errPhys 4 wt msg bs 100)
        (mergeSlotsNeed V1State.mergeField codec.stepSlots codec.errSlots 4 wt msg bs 100)
        (v1MergeStackNeed codec dropInnerStack dropPolyEncStack dropChunkedStack)) := by
  exact merge_v1_state_unified_atom_ok (spqrProtoCodecDepsToU codec)
    dropInnerStack dropPolyEncStack dropChunkedStack wt msgPtr bufPtrPtr slicePtr dataPtr dq
    msg bs physAvail slotsAvail hpl hctx hro
    { h_canon_dropInner := fun h => nomatch h
      drop_opt_inner_ok := hdrops.drop_opt_inner_ok
      drop_poly_enc_ok := fun _ => hdrops.drop_poly_enc_ok
      drop_chunked_hs_ok := fun _ => hdrops.drop_chunked_hs_ok
      drop_chunked_cr_ok := fun _ => hdrops.drop_chunked_cr_ok
      drop_chunked_hr_ok := fun _ => hdrops.drop_chunked_hr_ok
      drop_chunked_nhr_ok := fun _ => hdrops.drop_chunked_nhr_ok
      drop_chunked_escr_ok := fun _ => hdrops.drop_chunked_escr_ok
      drop_unchunked_cser_ok := fun _ => hdrops.drop_unchunked_cser_ok }
    hbs_max hvec_init (fun _ => growVec_min_of_codec codec) (fun h => nomatch h)

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1State

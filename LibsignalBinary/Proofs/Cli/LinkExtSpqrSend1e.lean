/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.SizeDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
import Mathlib.Data.Finset.Card
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.SpqrV1Sync.ErasureDefs
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase
import LibsignalBinary.Proofs.Spqr.PolyCodec
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.ProtoDropStates
import LibsignalBinary.Proofs.Spqr.ProtoDropPb
import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon
import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase
import LibsignalBinary.Proofs.Spqr.PoolAlloc1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a2
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a

/-!
# SPQR Ownership Bridges, `decode_state`, & `States::{into_pb, from_pb}` (`Cli.LinkExtSpqrSend1e`)

Part of [LibsignalBinary](../../../README.md).

Proves `Spqr.*` ↔ `Cli.SpqrSend*` ownership equality bridges (`Chain`, `V1State`,
`PqRatchetState`, `States`, `Message`), `.gib2` `cli_spqr_send_decode_state_of_nonProtocolNoMlKem`,
and `.gib2` `States::{into_pb, from_pb}` contracts under `BOkTight`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1e

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac GName Entails Reaches ptsToU8
  pers_and_eq_sepConj sepAnd_intro sepConj_comm
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_mono)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Error Pt PolyEncoder ProtoPolynomialEncoder PolyDecoder
  ProtoPolynomialDecoder PolynomialError Authenticator ChainEpoch ChainEpochPB Chain ChainPB
  VersionNegotiationPB Message V1State PqRatchetState States StatesResult CIPHERTEXT1_SIZE
  u16ToBeBytes spqrPolyApi spqrAuthApi pbToProtoPolyEncoder pbToProtoPolyDecoder
  protoPolyEncoderToPb protoPolyDecoderToPb)
open CryptoVerification.SpqrV1Sync.Erasure (needed msgPoints)
open CryptoVerification.SpqrV1Sync.SendTotal (AuthOk EncWF DecWFTight BOkTight)
open CryptoVerification.SignalSession (Inputs realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Spqr.Defs (spqrDecodeStateSym spqrStatesFromPbSym spqrStatesIntoPbSym)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (spqrLoaded_to_kdfAuthCodeCtx
  spqrLoaded_to_protoDropCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderFromPbAtom polyDecoderFromPbAtom)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (optAllocPhys optAllocSlots)
open LibsignalBinary.Proofs.Spqr.PolyCodec (intoPbPhysCost intoPbSlotsCost encIntoPbReqs
  decIntoPbReqs encFromPbPhysCost encFromPbSlotsCost decFromPbPhysCost decFromPbSlotsCost
  polyEncoderFromPbStackNeed polyDecoderFromPbStackNeed polyEncoderFromPbTag64Spec
  polyDecoderFromPbSpec PolyEncoderResTag64Own)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (auth_from_pb_call_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDropStates (drop_glue_poly16_ok drop_glue_poly_encoder_ok
  drop_glue_unchunked_ct1_sent_ok drop_glue_unchunked_ek_sent_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDropPb (drop_glue_proto_poly_encoder_ok
  drop_glue_pb_unchunked_ct1_sent_ek_received_ok)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderFromPbOutOwn PolyDecoderFromPbOutOwn
  polyEncoderFromPbCallSpec polyDecoderFromPbCallSpec)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (SpqrStatesFromPbDeps inlineAuthPhysCost
  inlineAuthSlotsCost)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optInlineAuthPhys optInlineAuthSlots
  optCallAuthPhys optCallAuthSlots optEncPhys optEncSlots optDecPhys optDecSlots
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed statesFromPbStackNeed)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (statesIntoPbPhysNeed statesIntoPbSlotsNeed
  statesIntoPbStackNeed)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (SPQR_DECODE_POOL_PHYS SPQR_DECODE_POOL_SLOTS)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a2 (states_into_pb_heapMax_ok)
open LibsignalBinary.Proofs.Spqr.Top (spqr_full_satisfies states_from_pb_heapMax_ok)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2OnExit)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (spqrDecodeStateSpec statesFromPbSpec
  statesIntoPbSpec)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolNoMlKemLoaded
  cliStartupPlacement_of_full noMlKem_to_runtime noMlKem_to_spqrExtRo noMlKem_to_spqrFull
  cli_memcpy_uninit_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool (cli_spqr_decode_state_pool_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cliGib2_heap_le_max_onExit
  cliSpqrKdfAuthExtDeps_of_nonProtocolNoMlKem cliSpqrPolyExtDeps_of_nonProtocolNoMlKem
  unpooledEncIntoPbPhys unpooledEncIntoPbSlots unpooledDecIntoPbPhys unpooledDecIntoPbSlots
  cli_poly_encoder_into_pb_gib2_of_nonProtocolNoMlKem
  cli_poly_decoder_into_pb_gib2_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a (polyEncoderOwn_eq polyEncoderTag64Own_eq
  polyDecoderOwn_eq)

/-! ## 1. `Spqr.*` ↔ `Cli.SpqrSend*` Ownership Equality Bridges -/

theorem spqrByteVecOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    Spqr.Defs.SpqrByteVecOwn block p dq bs = SpqrSendDefs.SpqrByteVecOwn block p dq bs := rfl

private theorem spqrByteVecSliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (vs : List (List (BitVec 8))) (p : BitVec 64),
      Spqr.Defs.SpqrByteVecSliceOwn block p dq vs = SpqrSendDefs.SpqrByteVecSliceOwn block p dq vs
  | [], _ => rfl
  | _ :: rest, p => by
    dsimp only [Spqr.Defs.SpqrByteVecSliceOwn, SpqrSendDefs.SpqrByteVecSliceOwn, RustVecU8SliceOwn]
    rw [spqrByteVecSliceOwn_eq block dq rest (p + 24#64)]; rfl

private theorem spqrErrorOwn_eq (ptr : BitVec 64) (dq : Dfrac) (err : Error) :
    Spqr.Defs.SpqrErrorOwn ptr dq err = SpqrSendDefs.SpqrErrorOwn ptr dq err := by
  unfold Spqr.Defs.SpqrErrorOwn SpqrSendDefs.SpqrErrorOwn
    Spqr.Defs.SpqrErrorBytesMatch SpqrSendDefs.SpqrErrorBytesMatch
  cases err <;> rfl

theorem messageOwn_eq (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi) :
    Spqr.Defs.MessageOwn ptr dq msg = SpqrSendDefs.MessageOwn ptr dq msg := by
  unfold Spqr.Defs.MessageOwn SpqrSendDefs.MessageOwn; cases msg.payload <;> rfl

private theorem chainEpochSliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (es : List ChainEpoch) (p : BitVec 64),
      Spqr.Defs.ChainEpochSliceOwn block p dq es = SpqrSendDefs.ChainEpochSliceOwn block p dq es
  | [], _ => rfl
  | _ :: rest, p => by
    dsimp only [Spqr.Defs.ChainEpochSliceOwn, SpqrSendDefs.ChainEpochSliceOwn]
    rw [chainEpochSliceOwn_eq block dq rest (p + 0x70#64)]; rfl

theorem chainOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) (ch : Chain) :
    Spqr.Defs.ChainOwn block p dq ch = SpqrSendDefs.ChainOwn block p dq ch := by
  unfold Spqr.Defs.ChainOwn SpqrSendDefs.ChainOwn
    Spqr.Defs.VecDequeChainEpochOwn SpqrSendDefs.VecDequeChainEpochOwn
  simp only [chainEpochSliceOwn_eq]; rfl

theorem chainResultOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac)
    (res : Except Error Chain) :
    Spqr.Defs.ChainResultOwn block p dq res = SpqrSendDefs.ChainResultOwn block p dq res := by
  cases res with
  | ok ch => exact chainOwn_eq block p dq ch
  | error err =>
    dsimp only [Spqr.Defs.ChainResultOwn, SpqrSendDefs.ChainResultOwn]
    simp only [show Spqr.Defs.vecNoneNicheWord = Protocol.DefsLayout.vecNoneNicheWord from rfl,
      spqrErrorOwn_eq]

theorem sendKeyResultOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac)
    (res : Except Error (BitVec 32 × List (BitVec 8))) :
    Spqr.ChainDefs.SendKeyResultOwn block p dq res =
      SpqrSendDefs.SendKeyResultOwn block p dq res := by
  cases res with
  | ok _ => rfl
  | error err =>
    dsimp only [Spqr.ChainDefs.SendKeyResultOwn, SpqrSendDefs.SendKeyResultOwn]
    simp only [spqrErrorOwn_eq]

private theorem chainEpochPBSliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (es : List ChainEpochPB) (p : BitVec 64),
      Spqr.Defs.ChainEpochPBSliceOwn block p dq es =
        SpqrSendDefs.ChainEpochPBSliceOwn block p dq es
  | [], _ => rfl
  | e :: rest, p => by
    dsimp only [Spqr.Defs.ChainEpochPBSliceOwn, SpqrSendDefs.ChainEpochPBSliceOwn,
      Spqr.Defs.ChainEpochPBOwn, SpqrSendDefs.ChainEpochPBOwn]
    rw [chainEpochPBSliceOwn_eq block dq rest (p + 0x70#64)]
    cases e.send <;> cases e.recv <;> rfl

theorem chainPBOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (pb : ChainPB) :
    Spqr.Defs.ChainPBOwn block p dq pb = SpqrSendDefs.ChainPBOwn block p dq pb := by
  unfold Spqr.Defs.ChainPBOwn SpqrSendDefs.ChainPBOwn
  simp only [chainEpochPBSliceOwn_eq]; cases pb.params <;> rfl

theorem versionNegotiationPBOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (vn : VersionNegotiationPB) :
    Spqr.Defs.VersionNegotiationPBOwn block p dq vn =
      SpqrSendDefs.VersionNegotiationPBOwn block p dq vn := by
  unfold Spqr.Defs.VersionNegotiationPBOwn SpqrSendDefs.VersionNegotiationPBOwn
  cases vn.chainParams <;> rfl

private theorem optPolyEncPBOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (opt : Option CryptoVerification.LibsignalSpqrV1.PolynomialEncoder) :
    Spqr.ProtoPBDefs.OptPolyEncoderPBOwn block p dq opt =
      SpqrSendOwn.OptPolyEncoderPBOwn block p dq opt := by
  cases opt with
  | none => rfl
  | some _ =>
    dsimp only [Spqr.ProtoPBDefs.OptPolyEncoderPBOwn, SpqrSendOwn.OptPolyEncoderPBOwn,
      Spqr.ProtoPBDefs.PolynomialEncoderPBOwn, SpqrSendOwn.PolynomialEncoderPBOwn,
      Spqr.Defs.ProtoPolyEncoderOwn, SpqrSendDefs.ProtoPolyEncoderOwn,
      Spqr.Defs.SpqrNestedByteVecOwn, SpqrSendDefs.SpqrNestedByteVecOwn]
    simp only [spqrByteVecSliceOwn_eq]

private theorem optPolyDecPBOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (opt : Option CryptoVerification.LibsignalSpqrV1.PolynomialDecoder) :
    Spqr.ProtoPBDefs.OptPolyDecoderPBOwn block p dq opt =
      SpqrSendOwn.OptPolyDecoderPBOwn block p dq opt := by
  cases opt with
  | none => rfl
  | some _ =>
    dsimp only [Spqr.ProtoPBDefs.OptPolyDecoderPBOwn, SpqrSendOwn.OptPolyDecoderPBOwn,
      Spqr.ProtoPBDefs.PolynomialDecoderPBOwn, SpqrSendOwn.PolynomialDecoderPBOwn,
      Spqr.Defs.ProtoPolyDecoderOwn, SpqrSendDefs.ProtoPolyDecoderOwn,
      Spqr.Defs.SpqrNestedByteVecOwn, SpqrSendDefs.SpqrNestedByteVecOwn]
    simp only [spqrByteVecSliceOwn_eq]

private theorem v1StatePBOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (pb : V1State) :
    Spqr.ProtoPBDefs.V1StatePBOwn block p dq pb = SpqrSendOwn.V1StatePBOwn block p dq pb := by
  unfold Spqr.ProtoPBDefs.V1StatePBOwn SpqrSendOwn.V1StatePBOwn
  cases pb.innerState with
  | none => rfl
  | some s =>
    cases s with
    | keysUnsampled st | keysSampled st | ct1Received st | ekReceivedCt1Sampled st | ct2Sampled st
    | headerSent st | ct1Sampled st | ekSentCt1Received st | noHeaderReceived st
    | headerReceived st | ct1Acknowledged st =>
      dsimp only [Spqr.ProtoPBDefs.ChunkedKeysUnsampledPBOwn, SpqrSendOwn.ChunkedKeysUnsampledPBOwn,
        Spqr.ProtoPBDefs.ChunkedKeysSampledPBOwn, SpqrSendOwn.ChunkedKeysSampledPBOwn,
        Spqr.ProtoPBDefs.ChunkedCt1ReceivedPBOwn, SpqrSendOwn.ChunkedCt1ReceivedPBOwn,
        Spqr.ProtoPBDefs.ChunkedEkReceivedCt1SampledPBOwn, SpqrSendOwn.ChunkedEkReceivedCt1SampledPBOwn,
        Spqr.ProtoPBDefs.ChunkedCt2SampledPBOwn, SpqrSendOwn.ChunkedCt2SampledPBOwn,
        Spqr.ProtoPBDefs.ChunkedHeaderSentPBOwn, SpqrSendOwn.ChunkedHeaderSentPBOwn,
        Spqr.ProtoPBDefs.ChunkedCt1SampledPBOwn, SpqrSendOwn.ChunkedCt1SampledPBOwn,
        Spqr.ProtoPBDefs.ChunkedEkSentCt1ReceivedPBOwn, SpqrSendOwn.ChunkedEkSentCt1ReceivedPBOwn,
        Spqr.ProtoPBDefs.ChunkedNoHeaderReceivedPBOwn, SpqrSendOwn.ChunkedNoHeaderReceivedPBOwn,
        Spqr.ProtoPBDefs.ChunkedHeaderReceivedPBOwn, SpqrSendOwn.ChunkedHeaderReceivedPBOwn,
        Spqr.ProtoPBDefs.ChunkedCt1AcknowledgedPBOwn, SpqrSendOwn.ChunkedCt1AcknowledgedPBOwn]
      try simp only [optPolyEncPBOwn_eq, optPolyDecPBOwn_eq]
      cases st.uc with | none => rfl | some u => cases u.auth <;> rfl

private theorem pqRatchetStateResultOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (res : Except Error PqRatchetState) :
    Spqr.ProtoPBDefs.PqRatchetStateResultOwn block p dq res =
      SpqrSendOwn.PqRatchetStateResultOwn block p dq res := by
  cases res with
  | error err =>
    dsimp only [Spqr.ProtoPBDefs.PqRatchetStateResultOwn, SpqrSendOwn.PqRatchetStateResultOwn]
    simp only [show Spqr.ProtoPBDefs.nicheMinus2Word = SpqrSendOwn.nicheMinus2Word from rfl,
      spqrErrorOwn_eq]
  | ok st =>
    dsimp only [Spqr.ProtoPBDefs.PqRatchetStateResultOwn, SpqrSendOwn.PqRatchetStateResultOwn,
      Spqr.ProtoPBDefs.PqRatchetStatePBOwn, SpqrSendOwn.PqRatchetStatePBOwn]
    have hvn : Spqr.Defs.OptVersionNegotiationPBOwn block p dq st.versionNegotiation =
        SpqrSendDefs.OptVersionNegotiationPBOwn block p dq st.versionNegotiation := by
      cases st.versionNegotiation with | none => rfl | some _ => exact versionNegotiationPBOwn_eq ..
    have hch : Spqr.Defs.OptChainPBOwn block (p + 48#64) dq st.chain =
        SpqrSendDefs.OptChainPBOwn block (p + 48#64) dq st.chain := by
      cases st.chain with | none => rfl | some _ => exact chainPBOwn_eq ..
    rw [hvn, hch]
    cases st.inner with
    | none => rfl
    | some s =>
      cases s
      dsimp only [Spqr.ProtoPBDefs.OptPqRatchetInnerPBOwn, SpqrSendOwn.OptPqRatchetInnerPBOwn]
      rw [v1StatePBOwn_eq]

private theorem statesOwn_eq {F : ShaCompress} (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (st : States spqrPolyApi (spqrAuthApi F)) :
    Spqr.StatesDefs.StatesOwn block p dq st = SpqrSendOwn.StatesOwn block p dq st := by
  have he : ∀ (p : BitVec 64) (dq : Dfrac) (e : spqrPolyApi.PolyEncoder),
      Spqr.Defs.PolyEncoderOwn block p dq e = SpqrSendDefs.PolyEncoderOwn block p dq e :=
    polyEncoderOwn_eq block
  have het : ∀ (p : BitVec 64) (dq : Dfrac) (e : spqrPolyApi.PolyEncoder),
      Spqr.StatesDefs.PolyEncoderTag64Own block p dq e = SpqrSendOwn.PolyEncoderTag64Own block p dq e :=
    polyEncoderTag64Own_eq block
  have hd : ∀ (p : BitVec 64) (dq : Dfrac) (d : spqrPolyApi.PolyDecoder),
      Spqr.Defs.PolyDecoderOwn block p dq d = SpqrSendDefs.PolyDecoderOwn block p dq d :=
    polyDecoderOwn_eq block
  unfold Spqr.StatesDefs.StatesOwn SpqrSendOwn.StatesOwn
  cases st with
  | keysUnsampled _ => rfl
  | ct1Sampled _ => dsimp only; rw [het, hd]; rfl
  | keysSampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _ | noHeaderReceived _
  | headerReceived _ | ekReceivedCt1Sampled _ | ct1Acknowledged _ | ct2Sampled _ =>
    dsimp only [Spqr.StatesDefs.ChunkedHeaderSentOwn, SpqrSendOwn.ChunkedHeaderSentOwn,
      Spqr.StatesDefs.ChunkedCt1ReceivedOwn, SpqrSendOwn.ChunkedCt1ReceivedOwn,
      Spqr.StatesDefs.ChunkedEkSentCt1ReceivedOwn, SpqrSendOwn.ChunkedEkSentCt1ReceivedOwn,
      Spqr.StatesDefs.ChunkedEkReceivedCt1SampledOwn, SpqrSendOwn.ChunkedEkReceivedCt1SampledOwn,
      Spqr.StatesDefs.ChunkedCt2SampledOwn, SpqrSendOwn.ChunkedCt2SampledOwn]
    congr 1; funext _; simp only [he, hd]; rfl

private theorem statesResultOwn_eq {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (res : StatesResult (States spqrPolyApi (spqrAuthApi F))) :
    Spqr.StatesDefs.StatesResultOwn block p dq res =
      SpqrSendOwn.StatesResultOwn block p dq res := by
  cases res with
  | ok st => exact statesOwn_eq block p dq st
  | error e =>
    cases e with
    | panic _ => rfl
    | err err =>
      dsimp only [Spqr.StatesDefs.StatesResultOwn, SpqrSendOwn.StatesResultOwn]
      simp only [show Spqr.Defs.vecNoneNicheWord = Protocol.DefsLayout.vecNoneNicheWord from rfl,
        spqrErrorOwn_eq]

/-! ## 2. `BOkTight` Pure Cost Bounds -/

private theorem keep_pure {P : SepProp} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P := by
  rw [← pers_and_eq_sepConj]; exact sepAnd_intro h Entails.rfl

private theorem needed_le_37 {len : Nat} (h : len ≤ 1152) (j : Nat) : needed len j ≤ 37 := by
  unfold needed; split <;> omega

private theorem flatMap_const_len {α β : Type} (f : α → List β) (k : Nat) (hf : ∀ x, (f x).length = k) :
    ∀ xs : List α, (xs.flatMap f).length = k * xs.length
  | [] => by simp
  | _ :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hf,
      flatMap_const_len f k hf xs, Nat.mul_succ]
    omega

private theorem decWFTight_vec_len_le74 {n : Nat} {dec : PolyDecoder}
    (hdec : DecWFTight n dec) (hn : n ≤ 576) :
    dec.pts.length = 16 ∧ ∀ b ∈ dec.pts, b.vec.length ≤ 74 := by
  obtain ⟨⟨hptsNeeded, hlen16, hsorted⟩, hcard_ge⟩ := hdec
  refine ⟨hlen16, fun b hb => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  let ks := dec.pts[j].vec.map fun pt => pt.x.value.toNat
  have hcard_eq : ks.toFinset.card = dec.pts[j].vec.length := by
    rw [List.toFinset_card_of_nodup ((hsorted j hj).imp fun hlt => Nat.ne_of_lt hlt), List.length_map]
  let nec := dec.necessaryPoints j
  have hnec_le : nec ≤ 37 := by dsimp only [nec, PolyDecoder.necessaryPoints]; rw [hptsNeeded]; split <;> omega
  have hsub : ks.toFinset ⊆ Finset.range nec ∪ ks.toFinset.filter (nec ≤ ·) := fun x hx =>
    if hlt : x < nec then Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Nat.le_of_not_lt hlt⟩)
  have hcard_u : ks.toFinset.card ≤ nec + (ks.toFinset.filter (nec ≤ ·)).card :=
    Nat.le_trans (Finset.card_le_card hsub) (by simpa using Finset.card_union_le (Finset.range nec) _)
  have hhi : (ks.toFinset.filter (nec ≤ ·)).card ≤ nec := hcard_ge j hj
  omega

private theorem optMalloc_le_300 {r : Nat} (h : r ≤ 300) :
    (if r = 0 then 0 else mallocPhysCost r) ≤ 145472 ∧
    (if r = 0 then 0 else mallocSlotsCost r) ≤ 32 := by
  split
  · exact ⟨by decide, by decide⟩
  · refine ⟨?_, ?_⟩
    · unfold mallocPhysCost MMAP_THRESHOLD; split
      · rw [show Nat.min = min from rfl]; omega
      · omega
    · unfold mallocSlotsCost MMAP_THRESHOLD; split <;> omega

private theorem intoPbCost_le_300 : ∀ {rs : List Nat}, (∀ r ∈ rs, r ≤ 300) →
    intoPbPhysCost rs ≤ rs.length * 145472 ∧ intoPbSlotsCost rs ≤ rs.length * 32
  | [], _ => ⟨by simp [intoPbPhysCost], by simp [intoPbSlotsCost]⟩
  | x :: xs, hall => by
    dsimp only [intoPbPhysCost, intoPbSlotsCost, List.length_cons]
    have ⟨_, _⟩ := optMalloc_le_300 (hall x (.head _))
    have ⟨_, _⟩ := intoPbCost_le_300 (fun r hr => hall r (.tail _ hr))
    exact ⟨by omega, by omega⟩

private theorem sum_optAlloc_le : ∀ {xss : List (List (BitVec 8))} {k : Nat},
    (∀ bs ∈ xss, k * bs.length ≤ 300) →
    (xss.map fun bs => optAllocPhys (k * bs.length)).sum ≤ xss.length * 145472 ∧
    (xss.map fun bs => optAllocSlots (k * bs.length)).sum ≤ xss.length * 32
  | [], _, _ => ⟨by simp, by simp⟩
  | bs :: _, k, hall => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h0 := optMalloc_le_300 (hall bs (.head _))
    have hp : optAllocPhys (k * bs.length) ≤ 145472 := h0.1
    have hs : optAllocSlots (k * bs.length) ≤ 32 := h0.2
    have ⟨_, _⟩ := sum_optAlloc_le (k := k) (fun x hx => hall x (.tail _ hx))
    exact ⟨by omega, by omega⟩

private theorem encWF_unpooledIntoPb_le {len : Nat} {enc : PolyEncoder}
    (henc : EncWF len enc) (hlen : len ≤ 1152) :
    unpooledEncIntoPbPhys enc ≤ 2626560 ∧ unpooledEncIntoPbSlots enc ≤ 576 := by
  have hm384 : mallocPhysCost 384 = 149504 := by decide
  have hs384 : mallocSlotsCost 384 = 32 := by decide
  obtain ⟨msg, hinv, rfl⟩ := henc
  have ⟨hl16, hall⟩ : (encIntoPbReqs enc).length = 16 ∧ ∀ r ∈ encIntoPbReqs enc, r ≤ 300 := by
    unfold encIntoPbReqs
    rcases hinv with hs | ⟨polys, hs, h16, hpolys⟩
    · rw [hs]
      refine ⟨by simp [msgPoints], fun r hr => ?_⟩
      rcases List.mem_map.mp hr with ⟨pt, hpt, rfl⟩
      rcases List.mem_map.mp (by unfold msgPoints at hpt; exact hpt) with ⟨j, _, rfl⟩
      simp only [List.length_map, List.length_range]; have := needed_le_37 hlen j; omega
    · rw [hs]
      refine ⟨by simp [h16], fun r hr => ?_⟩
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      have := (hpolys j hj).1; have := needed_le_37 hlen j; omega
  have ⟨hp, hs⟩ := intoPbCost_le_300 hall
  rw [hl16] at hp hs; unfold unpooledEncIntoPbPhys unpooledEncIntoPbSlots; omega

private theorem decWFTight_unpooledIntoPb_le {n : Nat} {dec : PolyDecoder}
    (hdec : DecWFTight n dec) (hn : n ≤ 576) :
    unpooledDecIntoPbPhys dec ≤ 2477056 ∧ unpooledDecIntoPbSlots dec ≤ 544 := by
  have hm384 : mallocPhysCost 384 = 149504 := by decide
  have hs384 : mallocSlotsCost 384 = 32 := by decide
  obtain ⟨h16, hb74⟩ := decWFTight_vec_len_le74 hdec hn
  have ⟨hp, hs⟩ := intoPbCost_le_300 (rs := decIntoPbReqs dec.pts) fun r hr => by
    rcases List.mem_map.mp (by unfold decIntoPbReqs at hr; exact hr) with ⟨b, hb, rfl⟩
    have := hb74 b hb; omega
  rw [show (decIntoPbReqs dec.pts).length = 16 by unfold decIntoPbReqs; simp [h16]] at hp hs
  unfold unpooledDecIntoPbPhys unpooledDecIntoPbSlots; omega

private theorem encWF_fromPb_cost_le {len : Nat} {enc : PolyEncoder}
    (henc : EncWF len enc) (hlen : len ≤ 1152) :
    encFromPbPhysCost (pbToProtoPolyEncoder (spqrPolyApi.encoder_into_pb enc)) ≤ 4426240 ∧
      encFromPbSlotsCost (pbToProtoPolyEncoder (spqrPolyApi.encoder_into_pb enc)) ≤ 1024 := by
  have hm2 : mallocPhysCost 2 = 131168 := by decide
  have hs2 : mallocSlotsCost 2 = 32 := by decide
  obtain ⟨msg, hinv, rfl⟩ := henc
  dsimp only [spqrPolyApi, pbToProtoPolyEncoder, protoPolyEncoderToPb, PolyEncoder.intoPb,
    encFromPbPhysCost, encFromPbSlotsCost]
  rcases hinv with hs | ⟨polys, hs, h16, hpolys⟩
  · simp only [hs, List.map_nil, List.sum_nil, Nat.add_zero]
    let ptSer : CryptoVerification.LibsignalSpqrV1.Point → List (BitVec 8) :=
      fun pt => pt.value.flatMap fun x => u16ToBeBytes x.value
    have ⟨hp, hs_c⟩ := sum_optAlloc_le (k := 2) (xss := List.map ptSer (msgPoints msg)) fun c hc => by
      rcases List.mem_map.mp hc with ⟨pt, hpt, rfl⟩
      dsimp only [ptSer]; rw [flatMap_const_len _ 2 (fun _ => rfl)]
      rcases List.mem_map.mp (by unfold msgPoints at hpt; exact hpt) with ⟨j, _, rfl⟩
      simp only [List.length_map, List.length_range]; have := needed_le_37 hlen j; omega
    rw [show (List.map ptSer (msgPoints msg)).length = 16 by simp [msgPoints]] at hp hs_c
    dsimp only [ptSer] at hp hs_c; exact ⟨by omega, by omega⟩
  · simp only [hs, List.map_nil, List.sum_nil]
    have ⟨hp, hs_c⟩ := sum_optAlloc_le (k := 1)
      (xss := polys.map CryptoVerification.LibsignalSpqrV1.Poly.serialize) fun c hc => by
        rcases List.mem_map.mp hc with ⟨p, hp_m, rfl⟩
        unfold CryptoVerification.LibsignalSpqrV1.Poly.serialize
        rw [flatMap_const_len _ 2 (fun _ => rfl)]
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp_m
        have := (hpolys j hj).1; have := needed_le_37 hlen j; omega
    simp only [Nat.one_mul, List.length_map, h16] at hp hs_c; exact ⟨by omega, by omega⟩

private theorem decWFTight_fromPb_cost_le {n : Nat} {dec : PolyDecoder}
    (hdec : DecWFTight n dec) (hn : n ≤ 576) :
    decFromPbPhysCost (pbToProtoPolyDecoder (spqrPolyApi.decoder_into_pb dec)) ≤ 2327552 ∧
      decFromPbSlotsCost (pbToProtoPolyDecoder (spqrPolyApi.decoder_into_pb dec)) ≤ 512 := by
  obtain ⟨h16, hb74⟩ := decWFTight_vec_len_le74 hdec hn
  dsimp only [spqrPolyApi, pbToProtoPolyDecoder, protoPolyDecoderToPb, PolyDecoder.intoPb,
    decFromPbPhysCost, decFromPbSlotsCost]
  have ⟨hp, hs⟩ := sum_optAlloc_le (k := 1)
    (xss := dec.pts.map fun b => b.vec.flatMap Pt.serialize) fun c hc => by
      rcases List.mem_map.mp hc with ⟨b, hb, rfl⟩
      rw [flatMap_const_len _ 4 (fun _ => rfl)]; have := hb74 b hb; omega
  simp only [Nat.one_mul, List.length_map, h16] at hp hs; exact ⟨by omega, by omega⟩

private theorem inlineAuth_cost_le {F : ShaCompress} {a : Authenticator} (ha : AuthOk a) :
    inlineAuthPhysCost ((spqrAuthApi F).into_pb a) ≤ 265216 ∧
      inlineAuthSlotsCost ((spqrAuthApi F).into_pb a) ≤ 64 := by
  rcases ha with ⟨hrk, hmk⟩
  dsimp only [spqrAuthApi, Authenticator.intoPb, inlineAuthPhysCost, inlineAuthSlotsCost,
    Spqr.StatesFromPbBase.optAllocPhysCost, Spqr.StatesFromPbBase.optAllocSlotsCost]
  rw [hrk, hmk]
  have hp32 : mallocPhysCost 32 = 132608 := by decide
  have hs32 : mallocSlotsCost 32 = 32 := by decide
  simp [hp32, hs32]

set_option hygiene false in
local macro "ipb_close" : tactic => `(tactic| (
  dsimp only [statesIntoPbPhysNeed, statesIntoPbSlotsNeed, spqrPolyApi]
  try rw [hb.2.1.2.2, hp_ct1, hs_ct1]
  try rw [hb.2.1.2.1, hp_ct1, hs_ct1]
  exact ⟨by omega, by omega⟩))

set_option hygiene false in
local macro "fpb_close" : tactic => `(tactic| (
  dsimp only [States.into_pb, statesFromPbPhysNeed, statesFromPbSlotsNeed,
    optInlineAuthPhys, optInlineAuthSlots, optCallAuthPhys, optCallAuthSlots,
    optEncPhys, optEncSlots, optDecPhys, optDecSlots, cliSpqrStatesFromPbDeps,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.into_pb]
  exact ⟨by omega, by omega⟩))

/-! ## 3. `.gib2` `decode_state` & `States::{into_pb, from_pb}` Contracts -/

section WithCliEnvNoMlKem
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
  {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr)
  (i : Inputs) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull)
    sp0 i phdrAddr phnum γ).Ctx)

include hstat hm in
/-- `onExit`-polymorphic `.gib2` contract matching `CliSpqrSendExtDeps.decode_state_ok`. -/
theorem cli_spqr_send_decode_state_of_nonProtocolNoMlKem (lseFlag : BitVec 8)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hbs : bs.length ≤ 300000) (htight : TopStateTight realCrypto.F realPqxdhPrims.K bs) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec m.Heap m.Block vecHdrPtr sretPtr dq bs pa sa
        (cliSpqrSendBudgets.decodeStatePhys bs.length)
        (cliSpqrSendBudgets.decodeStateSlots bs.length)
        cliSpqrSendBudgets.decodeStateStack) := by
  intro m
  have hp : cliSpqrSendBudgets.decodeStatePhys bs.length = SPQR_DECODE_POOL_PHYS := by
    dsimp only [cliSpqrSendBudgets, SPQR_DECODE_POOL_PHYS]; simp [hbs]
  have hs : cliSpqrSendBudgets.decodeStateSlots bs.length = SPQR_DECODE_POOL_SLOTS := by
    dsimp only [cliSpqrSendBudgets, SPQR_DECODE_POOL_SLOTS]; simp [hbs]
  exact AbiCallOk.conseq
    (spec := Spqr.ProtoCodecDefs.spqrDecodeStateSpec m.Heap m.Block
      vecHdrPtr sretPtr dq bs pa sa (cliSpqrSendBudgets.decodeStatePhys bs.length)
      (cliSpqrSendBudgets.decodeStateSlots bs.length) cliSpqrSendBudgets.decodeStateStack)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => by
      dsimp only [Spqr.ProtoCodecDefs.spqrDecodeStateSpec, spqrDecodeStateSpec]
      refine sepExists_mono fun _ => sepExists_mono fun _ => ?_
      rw [pqRatchetStateResultOwn_eq]; exact Entails.rfl)
    (cli_spqr_decode_state_pool_of_nonProtocolNoMlKem hfull i sp0 γ lseFlag hstat hlse hm
      vecHdrPtr sretPtr dq bs pa sa _ _ _ htight (by rw [hp]) (by rw [hs])
      (by dsimp [cliSpqrSendBudgets]; decide))

variable (hrt : RuntimeSatisfiesModule pl)

include hrt hstat hm in
/-- `onExit`-polymorphic `.gib2` contract matching `CliSpqrSendExtDeps.states_into_pb_ok`. -/
theorem cli_spqr_states_into_pb_of_nonProtocolNoMlKem
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi realCrypto.F))
    (pa sa : Nat) (hbok : BOkTight st) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st pa sa
        cliSpqrSendBudgets.statesIntoPbPhys cliSpqrSendBudgets.statesIntoPbSlots
        cliSpqrSendBudgets.statesIntoPbStack) := by
  intro m
  have hrt_ctx := noMlKem_to_runtime hstat
  have hms : m.mallocStackNeed = 4880 := rfl; have hfs : m.freeStackNeed = 1680 := rfl
  have ⟨hcP, hcS⟩ : statesIntoPbPhysNeed unpooledEncIntoPbPhys unpooledDecIntoPbPhys st ≤
        cliSpqrSendBudgets.statesIntoPbPhys ∧
      statesIntoPbSlotsNeed unpooledEncIntoPbSlots unpooledDecIntoPbSlots st ≤
        cliSpqrSendBudgets.statesIntoPbSlots := by
    dsimp only [cliSpqrSendBudgets]
    have hp_ct1 : Spqr.StatesIntoPbBase.optAllocPhysCost CIPHERTEXT1_SIZE = 177152 := by decide
    have hs_ct1 : Spqr.StatesIntoPbBase.optAllocSlotsCost CIPHERTEXT1_SIZE = 32 := by decide
    rcases hbok with ⟨hb, hdt⟩
    cases st with
    | keysUnsampled _ => simp [statesIntoPbPhysNeed, statesIntoPbSlotsNeed]
    | keysSampled _ | ct1Received _ | ekReceivedCt1Sampled _ =>
      have ⟨_, _⟩ := encWF_unpooledIntoPb_le hb.2.2 (by decide); ipb_close
    | headerSent _ | ct1Sampled _ =>
      have ⟨_, _⟩ := encWF_unpooledIntoPb_le hb.2.2.1 (by decide)
      have ⟨_, _⟩ := decWFTight_unpooledIntoPb_le hdt (by decide); ipb_close
    | ekSentCt1Received _ | noHeaderReceived _ | headerReceived _ | ct1Acknowledged _ =>
      have ⟨_, _⟩ := decWFTight_unpooledIntoPb_le hdt (by decide); ipb_close
    | ct2Sampled _ =>
      have ⟨_, _⟩ := encWF_unpooledIntoPb_le hb.2 (by decide); ipb_close
  exact AbiCallOk.conseq
    (spec := Spqr.StatesDefs.statesIntoPbSpec m.Heap m.Block selfPtr sretPtr
      st pa sa (statesIntoPbPhysNeed unpooledEncIntoPbPhys unpooledDecIntoPbPhys st)
      (statesIntoPbSlotsNeed unpooledEncIntoPbSlots unpooledDecIntoPbSlots st)
      (statesIntoPbStackNeed (224 + max 4880 (32 + 1680)) (160 + max 4880 (32 + 1680)) 4880 1680))
    (by dsimp only [Spqr.StatesDefs.statesIntoPbSpec, statesIntoPbSpec,
          statesIntoPbStackNeed, cliSpqrSendBudgets]; decide)
    (fun _ => by
      dsimp only [Spqr.StatesDefs.statesIntoPbSpec, statesIntoPbSpec]; rw [statesOwn_eq]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [Spqr.StatesDefs.statesIntoPbSpec, statesIntoPbSpec]; rw [v1StatePBOwn_eq]
      refine sepExists_mono fun _ => sepExists_mono fun _ =>
        pure_sepConj_elim_left fun ⟨h1, h2⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    (states_into_pb_heapMax_ok (F := realCrypto.F) m hfull.spqrFull (noMlKem_to_spqrFull hstat)
      unpooledEncIntoPbPhys unpooledEncIntoPbSlots unpooledDecIntoPbPhys unpooledDecIntoPbSlots
      (224 + max 4880 (32 + 1680)) (160 + max 4880 (32 + 1680)) 4880 1680
      (cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat .full) (hrt.rust_no_alloc_shim_ok hrt_ctx)
      (fun a s => hms ▸ hrt.rust_alloc_ok m a s hrt_ctx hm)
      (fun p r a s => hfs ▸ hrt.rust_dealloc_block_ok m p r a s hrt_ctx hm)
      (fun oP sP enc a s _ _ _ _ =>
        cli_poly_encoder_into_pb_gib2_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm oP sP enc a s)
      (fun oP sP dec a s _ _ _ _ =>
        cli_poly_decoder_into_pb_gib2_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm oP sP dec a s)
      (cliGib2_heap_le_max_onExit hfull i sp0 γ) selfPtr sretPtr st pa sa)

omit [SepPersistent ctx] in
private theorem lift_with_heap_max {pc : BitVec 64} {pa sa : Nat} {φ : Prop}
    {callSpec rawSpec : AbiSpec}
    (hheap : ∀ rb, callSpec.pre rb ⊢
      (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Heap pa sa)
    (hbound : (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Heap pa sa ⊢ ⌜φ⌝)
    (hstk : rawSpec.stackNeed ≤ callSpec.stackNeed)
    (hpre : ∀ rb, φ → callSpec.pre rb ⊢ rawSpec.pre rb)
    (hpost : ∀ rb rb', rawSpec.post rb rb' ⊢ callSpec.post rb rb')
    (hraw : AbiCallOk onExit pc ctx rawSpec) : AbiCallOk onExit pc ctx callSpec := fun rb cap hsp hneed =>
  Reaches.mono_pre
    (keep_pure (Entails.trans (Entails.trans (by sep_cancel) (hheap rb)) hbound))
    (Reaches.pure_left fun hpa =>
      AbiCallOk.conseq hstk (fun r => hpre r hpa) hpost hraw rb cap hsp hneed)

include hrt hstat hm in
private theorem cli_poly_enc_from_pb_gib2_ok (outPtr pbPtr : BitVec 64)
    (epb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbCallSpec m.Heap m.Block outPtr pbPtr epb res pa sa
        (encFromPbPhysCost epb) (encFromPbSlotsCost epb) (polyEncoderFromPbStackNeed 4880 1680)) :=
  let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
  lift_with_heap_max hfull i sp0 γ
    (rawSpec := polyEncoderFromPbTag64Spec m.Heap m.Block outPtr pbPtr epb res pa sa
      m.mallocStackNeed m.freeStackNeed)
    (fun _ => by dsimp only [polyEncoderFromPbCallSpec]; sep_cancel)
    (cliGib2_heap_le_max_onExit (phdrAddr := phdrAddr) (phnum := phnum) hfull i sp0 γ pa sa)
    (by dsimp only [polyEncoderFromPbTag64Spec, polyEncoderFromPbCallSpec]; rfl)
    (fun _ hpa => by
      dsimp only [polyEncoderFromPbCallSpec, polyEncoderFromPbTag64Spec]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, Or.inr hpa, h6, h7⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [polyEncoderFromPbTag64Spec, polyEncoderFromPbCallSpec]
      refine Entails.trans ?_ (sepExists_intro _ (pa - encFromPbPhysCost epb))
      refine Entails.trans ?_ (sepExists_intro _ (sa - encFromPbSlotsCost epb))
      refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
      rw [show PolyEncoderResTag64Own m.Block outPtr res = PolyEncoderFromPbOutOwn m.Block outPtr res by
        cases res with | ok _ => rfl | error e => cases e <;> rfl]
      exact Entails.rfl)
    ((spqr_full_satisfies hfull.spqrFull).poly_encoder_from_pb_tag64_ok m outPtr pbPtr epb res
      pa sa m.mallocStackNeed m.freeStackNeed m.reallocStackNeed (noMlKem_to_spqrFull hstat)
      (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm))

include hrt hstat hm in
private theorem cli_poly_dec_from_pb_gib2_ok (outPtr pbPtr : BitVec 64)
    (dpb : ProtoPolynomialDecoder) (res : Except PolynomialError PolyDecoder) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
      (polyDecoderFromPbCallSpec m.Heap m.Block outPtr pbPtr dpb res pa sa
        (decFromPbPhysCost dpb) (decFromPbSlotsCost dpb) (polyDecoderFromPbStackNeed 4880 1680)) :=
  let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
  lift_with_heap_max hfull i sp0 γ
    (rawSpec := polyDecoderFromPbSpec m.Heap m.Block outPtr pbPtr dpb res pa sa
      m.mallocStackNeed m.freeStackNeed)
    (fun _ => by dsimp only [polyDecoderFromPbCallSpec]; sep_cancel)
    (cliGib2_heap_le_max_onExit (phdrAddr := phdrAddr) (phnum := phnum) hfull i sp0 γ pa sa)
    (by dsimp only [polyDecoderFromPbSpec, polyDecoderFromPbCallSpec]; rfl)
    (fun _ hpa => by
      dsimp only [polyDecoderFromPbCallSpec, polyDecoderFromPbSpec]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, Or.inr hpa, h6, h7⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [polyDecoderFromPbSpec, polyDecoderFromPbCallSpec]
      refine Entails.trans ?_ (sepExists_intro _ (pa - decFromPbPhysCost dpb))
      refine Entails.trans ?_ (sepExists_intro _ (sa - decFromPbSlotsCost dpb))
      refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (AtomSep.sepConj_mono_left _ ?_)
      cases res with
      | ok _ =>
        dsimp only [Spqr.PolyBase.PolyDecoderResOwn, PolyDecoderFromPbOutOwn]
        exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun _ => Entails.rfl)
      | error e => cases e <;> exact Entails.rfl)
    ((spqr_full_satisfies hfull.spqrFull).poly_decoder_from_pb_ok m outPtr pbPtr dpb res pa sa
      m.mallocStackNeed m.freeStackNeed m.reallocStackNeed (noMlKem_to_spqrFull hstat)
      (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm))

include hrt hstat hm in
private def cliSpqrStatesFromPbDeps :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    SpqrStatesFromPbDeps realCrypto.F onExit pl ctx m :=
  let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
  let hrt_ctx := noMlKem_to_runtime hstat
  let hms : m.mallocStackNeed = 4880 := rfl; let hfs : m.freeStackNeed = 1680 := rfl
  let hspqr := noMlKem_to_spqrFull hstat
  let kdfCtx := spqrLoaded_to_kdfAuthCodeCtx hspqr (noMlKem_to_spqrExtRo hstat)
  let kdfDeps : Spqr.KdfAuthDefs.SpqrKdfAuthExtDeps
      realCrypto.F onExit pl ctx m 4880 4928 1680 208 :=
    hms ▸ hfs ▸ cliSpqrKdfAuthExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
  let hdrop := hfull.spqrFull.protoDrop; let dropCtx := spqrLoaded_to_protoDropCodeCtx hspqr
  let hde := fun p r pa sa => hfs ▸ hrt.rust_dealloc_block_ok m p r pa sa hrt_ctx hm
  { allocSN := 4880, deallocSN := 1680
    authPhysNeed := inlineAuthPhysCost, authSlotsNeed := inlineAuthSlotsCost
    authStackNeed := 64 + 4880, auth_phys_ge := fun _ => Nat.le_refl _
    encPhysNeed := encFromPbPhysCost, encSlotsNeed := encFromPbSlotsCost
    encStackNeed := polyEncoderFromPbStackNeed 4880 1680
    decPhysNeed := decFromPbPhysCost, decSlotsNeed := decFromPbSlotsCost
    decStackNeed := polyDecoderFromPbStackNeed 4880 1680
    dropPoly16SN := 32 + 1680, dropPolyEncSN := 32 + 1680, dropProtoEncSN := 48 + 1680
    dropCt1SentSN := 32 + 1680, dropEkSentSN := 32 + 1680, dropPbCt1EkSN := 32 + 1680
    shim_ok := hrt.rust_no_alloc_shim_ok hrt_ctx
    alloc_ok := fun pa sa => hms ▸ hrt.rust_alloc_ok m pa sa hrt_ctx hm
    dealloc_ok := hde, memcpy_ok := cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat
    auth_from_pb_ok := fun oP pP dq a pa sa hrk hmk =>
      auth_from_pb_call_ok hfull.spqrFull.kdfAuth kdfCtx kdfDeps
        oP pP dq a pa sa hrk hmk (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    poly_enc_from_pb_ok := cli_poly_enc_from_pb_gib2_ok hfull i sp0 γ hstat hm hrt
    poly_dec_from_pb_ok := cli_poly_dec_from_pb_gib2_ok hfull i sp0 γ hstat hm hrt
    drop_poly16_polys_ok := fun p ps pa sa h => drop_glue_poly16_ok m p ps pa sa 1680 h hdrop dropCtx hde
    drop_poly_enc_ok := fun p e pa sa => drop_glue_poly_encoder_ok m p e pa sa 1680 hdrop dropCtx hde
    drop_proto_poly_enc_ok := fun p e pa sa => drop_glue_proto_poly_encoder_ok m p e pa sa 1680 hdrop dropCtx hde
    drop_ct1_sent_ok := fun p u pa sa => drop_glue_unchunked_ct1_sent_ok m p u pa sa 1680 hdrop dropCtx hde
    drop_ek_sent_ok := fun p u pa sa => drop_glue_unchunked_ek_sent_ok m p u pa sa 1680 hdrop dropCtx hde
    drop_pb_ct1_ek_ok := fun p u pa sa =>
      drop_glue_pb_unchunked_ct1_sent_ek_received_ok m p u pa sa 1680 hdrop dropCtx hde }

include hrt hstat hm in
/-- `onExit`-polymorphic `.gib2` contract matching `CliSpqrSendExtDeps.states_from_pb_ok`. -/
theorem cli_spqr_states_from_pb_of_nonProtocolNoMlKem
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa : Nat)
    (hpb : ∃ st0, BOkTight (F := realCrypto.F) st0 ∧ pb = st0.into_pb) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec realCrypto.F m.Heap m.Block pbPtr sretPtr pb pa sa
        cliSpqrSendBudgets.statesFromPbPhys cliSpqrSendBudgets.statesFromPbSlots
        cliSpqrSendBudgets.statesFromPbStack) := by
  intro m; obtain ⟨st0, hbok, rfl⟩ := hpb
  let deps := cliSpqrStatesFromPbDeps hfull i sp0 γ hstat hm hrt
  have ⟨hcP, hcS⟩ : statesFromPbPhysNeed deps st0.into_pb ≤ cliSpqrSendBudgets.statesFromPbPhys ∧
      statesFromPbSlotsNeed deps st0.into_pb ≤ cliSpqrSendBudgets.statesFromPbSlots := by
    dsimp only [deps, cliSpqrSendBudgets]; rcases hbok with ⟨hb, hdt⟩
    cases st0 with
    | keysUnsampled _ =>
      have ⟨_, _⟩ := inlineAuth_cost_le (F := realCrypto.F) hb; fpb_close
    | keysSampled _ | ct1Received _ | ekReceivedCt1Sampled _ =>
      have ⟨_, _⟩ := inlineAuth_cost_le (F := realCrypto.F) hb.1
      have ⟨_, _⟩ := encWF_fromPb_cost_le hb.2.2 (by decide); fpb_close
    | headerSent _ | ct1Sampled _ =>
      have ⟨_, _⟩ := inlineAuth_cost_le (F := realCrypto.F) hb.1
      have ⟨_, _⟩ := encWF_fromPb_cost_le hb.2.2.1 (by decide)
      have ⟨_, _⟩ := decWFTight_fromPb_cost_le hdt (by decide); fpb_close
    | ekSentCt1Received _ | noHeaderReceived _ | headerReceived _ | ct1Acknowledged _ =>
      have ⟨_, _⟩ := inlineAuth_cost_le (F := realCrypto.F) hb.1
      have ⟨_, _⟩ := decWFTight_fromPb_cost_le hdt (by decide); fpb_close
    | ct2Sampled _ =>
      have ⟨_, _⟩ := inlineAuth_cost_le (F := realCrypto.F) hb.1
      have ⟨_, _⟩ := encWF_fromPb_cost_le hb.2 (by decide); fpb_close
  exact AbiCallOk.conseq
    (spec := Spqr.StatesDefs.statesFromPbSpec realCrypto.F m.Heap m.Block
      pbPtr sretPtr st0.into_pb pa sa (statesFromPbPhysNeed deps st0.into_pb)
      (statesFromPbSlotsNeed deps st0.into_pb) (statesFromPbStackNeed deps))
    (by dsimp only [Spqr.StatesDefs.statesFromPbSpec, statesFromPbSpec,
          deps, cliSpqrStatesFromPbDeps, statesFromPbStackNeed, statesSubStackNeed,
          polyEncoderFromPbStackNeed, polyDecoderFromPbStackNeed, cliSpqrSendBudgets]; decide)
    (fun _ => by
      dsimp only [Spqr.StatesDefs.statesFromPbSpec, statesFromPbSpec]; rw [v1StatePBOwn_eq]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [Spqr.StatesDefs.statesFromPbSpec, statesFromPbSpec]; rw [statesResultOwn_eq]
      refine sepExists_mono fun _ => sepExists_mono fun _ =>
        pure_sepConj_elim_left fun ⟨h1, h2⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    (states_from_pb_heapMax_ok hfull.spqrFull deps (noMlKem_to_spqrFull hstat)
      (cliGib2_heap_le_max_onExit hfull i sp0 γ) pbPtr sretPtr st0.into_pb pa sa)

end WithCliEnvNoMlKem

end LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1e

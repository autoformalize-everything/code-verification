/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple2
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendEk1
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmHeaderSent
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmEkSentCt1
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendCt
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmCt1Sampled

/-!
# SPQR v1.6.0 `States::recv` Top-Level Assembly (`StatesRecv`)

Assembles all 11 `ChunkedRecv*` callee contracts into `spqrChunkedRecvContracts` and dispatches all
11 `States` jump-table arms (`0..10`) to establish `AbiCallOk` for `statesRecvAtom` (`States::recv`),
both with explicit `LogFilterOff` framing and under the persistent `SpqrMaxLogOffCtx` invariant,
as well as on `MessageOwnCt1AckByte` without any `.ct1Ack` side condition
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecv

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsToUninit regsOwn StackBelow Reaches
  sepConj_emp pers_dup
  sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem States Message spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (MessageOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf StatesRootKeyMaxOk LogFilterOff
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (
  MessageOwnCt1AckByte messageOwnCt1AckByte_to_MessageOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf (
  ct2NextStackNeed ct2_sampled_recv_next_epoch_ok
  sendCt2EncPhysNeed sendCt2EncSlotsNeed sendCt2EncStackNeed send_ct2_encoder_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk (
  ct1RecvEkStackNeed ct1_sent_recv_ek_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2 (
  sendCt2PhysNeed sendCt2SlotsNeed sendCt2StackNeed ct1_sent_ek_recv_send_ct2_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid (
  ekRecvAckPhysNeed ekRecvAckSlotsNeed ekRecvAckStackNeed
  ek_recv_ct1_sampled_recv_ct1_ack_ok
  ct1AckPhysNeed ct1AckSlotsNeed ct1AckStackNeed ct1_ack_recv_ek_chunk_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr (
  noHdrPhysNeed noHdrSlotsNeed noHdrStackNeed no_hdr_recv_hdr_chunk_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple (
  keysSampledPhysNeed keysSampledSlotsNeed keysSampledStackNeed
  keys_sampled_recv_ct1_chunk_ok
  ct1RecvPhysNeed ct1RecvSlotsNeed ct1RecvStackNeed ct1_recv_recv_ct2_chunk_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent (
  hdrSentPhysNeed hdrSentSlotsNeed hdrSentStackNeed header_sent_recv_ct1_chunk_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2 (
  ekSentCt1PhysNeed ekSentCt1SlotsNeed ekSentCt1StackNeed
  ek_sent_ct1_recv_recv_ct2_chunk_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple (
  arm_keysUnsampled_ok arm_headerReceived_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple2 (
  RecvPostOut SplitCt1AckMsgOwn arm_ct2Sampled_ok
  arm_ekReceivedCt1Sampled_ok arm_ekReceivedCt1Sampled_ct1Ack_reaches
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendEk1 (
  arm_keysSampled_ok arm_ct1Received_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmHeaderSent (arm_headerSent_ok)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmEkSentCt1 (arm_ekSentCt1Received_ok)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendCt (
  arm_noHeaderReceived_ok arm_ct1Acknowledged_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmCt1Sampled (arm_ct1Sampled_ok)

/-! ## 1. Concrete `SpqrChunkedRecvContracts` Bundle & Resource Budgets -/

/-- Assembles all 11 machine-code `ChunkedRecv*` transition contracts from `SpqrRecvDeps`. -/
@[expose] noncomputable def spqrChunkedRecvContracts {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) :
    SpqrChunkedRecvContracts F K onExit pl ctx m where
  ct2NextSN := ct2NextStackNeed deps
  ct1RecvEkSN := ct1RecvEkStackNeed deps
  sendCt2PN := sendCt2PhysNeed deps
  sendCt2SlN := sendCt2SlotsNeed deps
  sendCt2SN := sendCt2StackNeed deps
  sendCt2EncPN := sendCt2EncPhysNeed deps
  sendCt2EncSlN := sendCt2EncSlotsNeed deps
  sendCt2EncSN := sendCt2EncStackNeed deps
  ekRecvAckPN := ekRecvAckPhysNeed deps
  ekRecvAckSlN := ekRecvAckSlotsNeed deps
  ekRecvAckSN := ekRecvAckStackNeed deps
  ct1AckPN := ct1AckPhysNeed deps
  ct1AckSlN := ct1AckSlotsNeed deps
  ct1AckSN := ct1AckStackNeed deps
  noHdrPN := noHdrPhysNeed deps
  noHdrSlN := noHdrSlotsNeed deps
  noHdrSN := noHdrStackNeed deps
  keysSampledPN := keysSampledPhysNeed deps
  keysSampledSlN := keysSampledSlotsNeed deps
  keysSampledSN := keysSampledStackNeed deps
  hdrSentPN := hdrSentPhysNeed deps
  hdrSentSlN := hdrSentSlotsNeed deps
  hdrSentSN := hdrSentStackNeed deps
  ct1RecvPN := ct1RecvPhysNeed deps
  ct1RecvSlN := ct1RecvSlotsNeed deps
  ct1RecvSN := ct1RecvStackNeed deps
  ekSentCt1PN := ekSentCt1PhysNeed deps
  ekSentCt1SlN := ekSentCt1SlotsNeed deps
  ekSentCt1SN := ekSentCt1StackNeed deps
  ct2_next_ok := ct2_sampled_recv_next_epoch_ok hpl hctx deps
  ct1_recv_ek_ok := ct1_sent_recv_ek_ok hpl hctx deps
  send_ct2_ok := ct1_sent_ek_recv_send_ct2_ok hpl hctx deps
  send_ct2_enc_ok := send_ct2_encoder_ok hpl hctx deps
  ek_recv_ack_ok := ek_recv_ct1_sampled_recv_ct1_ack_ok hpl hctx deps
  ct1_ack_ok := ct1_ack_recv_ek_chunk_ok hpl hctx deps
  no_hdr_ok := no_hdr_recv_hdr_chunk_ok hpl hctx deps
  keys_sampled_ok := keys_sampled_recv_ct1_chunk_ok hpl hctx deps
  hdr_sent_ok := header_sent_recv_ct1_chunk_ok hpl hctx deps
  ct1_recv_ok := ct1_recv_recv_ct2_chunk_ok hpl hctx deps
  ek_sent_ct1_ok := ek_sent_ct1_recv_recv_ct2_chunk_ok hpl hctx deps

/-- Concrete physical-byte budget for `States::recv` instantiated on `spqrChunkedRecvContracts`. -/
@[expose] noncomputable def spqrStatesRecvPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (st : States spqrPolyApi (spqrAuthApi F)) : Nat :=
  statesRecvPhysNeed deps (spqrChunkedRecvContracts hpl hctx deps) st

/-- Concrete allocator-slot budget for `States::recv` instantiated on `spqrChunkedRecvContracts`. -/
@[expose] noncomputable def spqrStatesRecvSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (st : States spqrPolyApi (spqrAuthApi F)) : Nat :=
  statesRecvSlotsNeed deps (spqrChunkedRecvContracts hpl hctx deps) st

/-- Concrete stack-byte budget for `States::recv` instantiated on `spqrChunkedRecvContracts`. -/
@[expose] noncomputable def spqrStatesRecvStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  statesRecvStackNeed deps (spqrChunkedRecvContracts hpl hctx deps)

/-! ## 2. 11-Arm `States::recv` Dispatch (`MessageOwn` & `MessageOwnCt1AckByte`) -/

/-- `AbiSpec` for `States::recv` consuming `MessageOwnCt1AckByte` (from `Message::deserialize`)
and returning `MessageOwn` with no `.ct1Ack` payload side condition. -/
@[expose] def statesRecvCt1AckByteSpec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (extraPre extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      !(st.recv K msg).isPanic ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x3c0 ∗
    StatesOwn block selfPtr .full st ∗
    MessageOwnCt1AckByte msgPtr dqMsg msg ∗
    heap physAvail slotsAvail ∗
    extraPre
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      StatesRecvResultOwn (F := F) block outPtr .full (st.recv K msg) ∗
      ptsToUninit selfPtr 0x3a0 ∗
      MessageOwn msgPtr dqMsg msg ∗
      heap physAfter slotsAfter ∗
      extraPost

#derive_abi_frames statesRecvCt1AckByteSpec

/-- 11-arm `States::recv` contract parameterized by `SpqrChunkedRecvContracts` and `LogFilterOff`. -/
theorem states_recv_atom_log_ok_of_contracts {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf st)
    (hrk : StatesRootKeyMaxOk st ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hno_ack : ∀ s b, st = .ekReceivedCt1Sampled s → msg.payload ≠ .ct1Ack b) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts st)
        (statesRecvSlotsNeed deps contracts st)
        (statesRecvStackNeed deps contracts)) := by
  cases st with
  | keysUnsampled s => exact arm_keysUnsampled_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg physAvail slotsAvail hctx hpl hwf
  | keysSampled s => exact arm_keysSampled_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg physAvail slotsAvail hctx hpl hwf
  | headerSent s => exact arm_headerSent_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg physAvail slotsAvail hctx hpl hwf
  | ct1Received s => exact arm_ct1Received_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg physAvail slotsAvail hctx hpl hwf
  | ekSentCt1Received s => exact arm_ekSentCt1Received_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg physAvail slotsAvail hctx hpl hwf hrk
  | noHeaderReceived s => exact arm_noHeaderReceived_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg physAvail slotsAvail hctx hpl hwf
  | headerReceived s => exact arm_headerReceived_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg physAvail slotsAvail hctx hpl hwf
  | ct1Sampled s => exact arm_ct1Sampled_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg physAvail slotsAvail hctx hpl hwf
  | ekReceivedCt1Sampled s => exact arm_ekReceivedCt1Sampled_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg physAvail slotsAvail hctx hpl hwf (fun b => hno_ack s b rfl)
  | ct1Acknowledged s => exact arm_ct1Acknowledged_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg physAvail slotsAvail hctx hpl hwf
  | ct2Sampled s => exact arm_ct2Sampled_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg physAvail slotsAvail hctx hpl hwf

/-- `States::recv` contract instantiated on `spqrChunkedRecvContracts` with `LogFilterOff`. -/
theorem states_recv_atom_log_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf st)
    (hrk : StatesRootKeyMaxOk st ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hno_ack : ∀ s b, st = .ekReceivedCt1Sampled s → msg.payload ≠ .ct1Ack b) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (spqrStatesRecvPhysNeed hpl hctx deps st)
        (spqrStatesRecvSlotsNeed hpl hctx deps st)
        (spqrStatesRecvStackNeed hpl hctx deps)) :=
  states_recv_atom_log_ok_of_contracts deps (spqrChunkedRecvContracts hpl hctx deps)
    outPtr selfPtr msgPtr dqMsg dqLog logVal st msg physAvail slotsAvail
    hctx hpl hwf hrk hno_ack

private theorem discharge_maxLogOff_std {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {fnAddr : BitVec 64}
    {specLog specEmp : AbiSpec}
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hstk : specLog.stackNeed ≤ specEmp.stackNeed)
    (hpre : ∀ rb, (specEmp.pre rb ∗ LogFilterOff pl .discarded 0#64) ⊢ specLog.pre rb)
    (hpost : ∀ rb ret, specLog.post rb ret ⊢ specEmp.post rb ret)
    (hok : AbiCallOk onExit fnAddr ctx specLog) :
    AbiCallOk onExit fnAddr ctx specEmp := by
  intro rb cap hsp hneed
  have hctx_log : ctx ⊢ ctx ∗ LogFilterOff pl .discarded 0#64 := by
    conv_lhs => rw [pers_dup ctx]
    exact sepConj_mono_right _ (Entails.trans hlog
      (pure_sepConj_intro_left (by decide) Entails.rfl))
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hok rb cap hsp (Nat.le_trans hstk hneed)))
  · refine Entails.trans (sepConj_mono_left _ hctx_log) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (specEmp.pre rb ∗ LogFilterOff pl .discarded 0#64)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb)))
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun ret => ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb ret)))

/-- `States::recv` contract with `extraPre = emp, extraPost = emp` under `SpqrMaxLogOffCtx`
(matching `SpqrTopApiDeps.states_recv_ok`). -/
theorem states_recv_atom_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hwf : StatesWf st)
    (hrk : StatesRootKeyMaxOk st ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hno_ack : ∀ s b, st = .ekReceivedCt1Sampled s → msg.payload ≠ .ct1Ack b) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg emp emp
        physAvail slotsAvail
        (spqrStatesRecvPhysNeed hpl hctx deps st)
        (spqrStatesRecvSlotsNeed hpl hctx deps st)
        (spqrStatesRecvStackNeed hpl hctx deps)) :=
  discharge_maxLogOff_std hlog (by rfl)
    (fun _ => by dsimp only [statesRecvSpec]; simp only [sepConj_emp]; sep_perm)
    (fun _ _ => by
      dsimp only [statesRecvSpec]
      refine sepExists_mono fun _ => sepExists_mono fun _ => ?_
      simp only [sepConj_emp]; sep_cancel)
    (states_recv_atom_log_ok deps outPtr selfPtr msgPtr dqMsg .discarded 0#64
      st msg physAvail slotsAvail hctx hpl hwf hrk hno_ack)

/-- Unconditional 11-arm `States::recv` contract on `MessageOwnCt1AckByte` (no `hno_ack` needed). -/
theorem states_recv_atom_ct1AckByte_log_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf st)
    (hrk : StatesRootKeyMaxOk st ∨ physAvail ≤ MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (spqrStatesRecvPhysNeed hpl hctx deps st)
        (spqrStatesRecvSlotsNeed hpl hctx deps st)
        (spqrStatesRecvStackNeed hpl hctx deps)) := by
  let contracts := spqrChunkedRecvContracts hpl hctx deps
  by_cases hack : ∃ s b, st = .ekReceivedCt1Sampled s ∧ msg.payload = .ct1Ack b
  · rcases hack with ⟨s, b, rfl, hpay⟩
    rcases msg with ⟨ep, pay⟩
    dsimp only at hpay; subst hpay
    intro rb cap hsp hneed
    refine Reaches.mono_pre
      (show _ ⊢ ∃ₛ tail38 : List (BitVec 8),
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 960 ≤ 2 ^ 64 ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 928 ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 48 ≤ 2 ^ 64 ∧
            !(States.recv K (.ekReceivedCt1Sampled s) { epoch := ep, payload := .ct1Ack b }).isPanic ∧
            statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail ∧
            statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail⌝ ∗
          ptsToUninit outPtr 960 ∗ StatesOwn m.Block selfPtr .full (.ekReceivedCt1Sampled s) ∗
          SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38 ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) by
        dsimp only [statesRecvCt1AckByteSpec, MessageOwnCt1AckByte, SplitCt1AckMsgOwn,
          spqrStatesRecvPhysNeed, spqrStatesRecvSlotsNeed, contracts]
        rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_left,
            sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
            sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
        exact sepExists_mono fun _ => by sep_perm)
      (Reaches.exists_left fun tail38 => ?_)
    refine Reaches.mono_post ?_
      (arm_ekReceivedCt1Sampled_ct1Ack_reaches deps contracts
        outPtr selfPtr msgPtr dqMsg dqLog logVal s ep b tail38 physAvail slotsAvail hctx hpl hwf
        rb cap hsp hneed)
    intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
    refine sepConj_mono_right _ (Entails.trans (AtomSep.sepConj_elim_right ctx _)
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [RecvPostOut, statesRecvCt1AckByteSpec, spqrStatesRecvPhysNeed,
      spqrStatesRecvSlotsNeed, contracts]
    refine sepExists_mono fun _ => sepExists_mono fun _ => ?_
    have hmsg_ent : SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38 ⊢
        MessageOwn msgPtr dqMsg { epoch := ep, payload := .ct1Ack b } := by
      refine Entails.trans ?_
        (messageOwnCt1AckByte_to_MessageOwn msgPtr dqMsg { epoch := ep, payload := .ct1Ack b })
      unfold SplitCt1AckMsgOwn MessageOwnCt1AckByte; dsimp only
      refine sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_intro (fun t => ⌜t.length = 38⌝ ∗ AtomSep.ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
          AtomSep.ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗
          AtomSep.ptsTo (msgPtr + 0x0a#64) dqMsg t) tail38))
    sep_rw [hmsg_ent]; sep_perm
  · have hno_ack : ∀ s b, st = .ekReceivedCt1Sampled s → msg.payload ≠ .ct1Ack b :=
      fun s b hst hpay => hack ⟨s, b, hst, hpay⟩
    refine AbiCallOk.conseq
      (spec := statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (spqrStatesRecvPhysNeed hpl hctx deps st)
        (spqrStatesRecvSlotsNeed hpl hctx deps st)
        (spqrStatesRecvStackNeed hpl hctx deps))
      (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl)
      (states_recv_atom_log_ok deps outPtr selfPtr msgPtr dqMsg dqLog logVal
        st msg physAvail slotsAvail hctx hpl hwf hrk hno_ack)
    intro rb
    dsimp only [statesRecvCt1AckByteSpec, statesRecvSpec]
    sep_rw [messageOwnCt1AckByte_to_MessageOwn msgPtr dqMsg msg]
    sep_perm

/-- Unconditional 11-arm `States::recv` contract on `MessageOwnCt1AckByte` under `SpqrMaxLogOffCtx`
(`extraPre = emp, extraPost = emp`, no `hno_ack` needed). -/
theorem states_recv_atom_ct1AckByte_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hwf : StatesWf st)
    (hrk : StatesRootKeyMaxOk st ∨ physAvail ≤ MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg emp emp
        physAvail slotsAvail
        (spqrStatesRecvPhysNeed hpl hctx deps st)
        (spqrStatesRecvSlotsNeed hpl hctx deps st)
        (spqrStatesRecvStackNeed hpl hctx deps)) :=
  discharge_maxLogOff_std hlog (by rfl)
    (fun _ => by dsimp only [statesRecvCt1AckByteSpec]; simp only [sepConj_emp]; sep_perm)
    (fun _ _ => by
      dsimp only [statesRecvCt1AckByteSpec]
      refine sepExists_mono fun _ => sepExists_mono fun _ => ?_
      simp only [sepConj_emp]; sep_cancel)
    (states_recv_atom_ct1AckByte_log_ok deps outPtr selfPtr msgPtr dqMsg .discarded 0#64
      st msg physAvail slotsAvail hctx hpl hwf hrk)

end LibsignalBinary.Proofs.Spqr.StatesRecv

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit

/-!
# SPQR v1.6.0 `V1State::merge` Shared Dependencies & Sub-Message Bridges (`ProtoMergeV1Base`)

Shared dependency bundle (`V1MergeDepsU`), `bl` call-offset table (`v1StateCallOffs`), stack
budget bounds, and `LoopBudgetU` sub-message bridge lemmas for `mergeV1StateAtom` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  decodeKey_length_lt mergeLoopBin protoPrefixStep_v1State_mergeField
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  PolynomialEncoderPBOwn UnchunkedCt1SentEkReceivedPBOwn ChunkedKeysUnsampledPBOwn
  ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn ChunkedCt1ReceivedPBOwn
  ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn
  ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn ChunkedCt1AcknowledgedPBOwn
  ChunkedCt2SampledPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeV1StateAtom mergeV1StateJtAtom
  mergeChunkedKeysUnsampledAtom mergeChunkedKeysSampledAtom mergeChunkedHeaderSentAtom
  mergeChunkedCt1ReceivedAtom mergeChunkedEkSentCt1ReceivedAtom mergeChunkedNoHeaderReceivedAtom
  mergeChunkedHeaderReceivedAtom mergeChunkedCt1SampledAtom mergeChunkedEkRecvCt1SampledAtom
  mergeChunkedCt1AcknowledgedAtom mergeChunkedCt2SampledAtom
  dropOptInnerStateAtom dropPolyEncoderPbAtom dropChunkedHeaderSentPbAtom
  dropChunkedCt1ReceivedPbAtom dropChunkedHeaderReceivedPbAtom dropChunkedNoHeaderReceivedPbAtom
  dropChunkedEkSentCt1ReceivedPbAtom dropUnchunkedCt1SentEkReceivedPbAtom
  prostErrStepPhys prostErrStepSlots mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax optDecMax)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU loopU_err_of_field
  prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  chunkedKUStepCanon chunkedKSStepCanon chunkedHSStepCanon chunkedCRStepCanon
  chunkedESCRStepCanon chunkedNHRStepCanon chunkedHRStepCanon chunkedCSStepCanon
  chunkedERCSStepCanon chunkedCAStepCanon chunkedC2SStepCanon v1StateStepCanon
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU)

/-! ## 1. Call Offsets & `V1MergeDepsU` -/

/-- All 56 `bl` call-site offsets inside `mergeV1StateAtom`. -/
@[expose] def v1StateCallOffs : List Nat :=
  [0x38, 0x78, 0xcc, 0xe8, 0x144, 0x170, 0x1a0, 0x1d0, 0x1f8, 0x228, 0x250, 0x280, 0x2b0, 0x2e0,
   0x310, 0x32c, 0x368, 0x380, 0x3cc, 0x40c, 0x428, 0x46c, 0x484, 0x4e8, 0x50c, 0x564, 0x578,
   0x5b8, 0x5d4, 0x604, 0x618, 0x630, 0x66c, 0x684, 0x6b0, 0x6c8, 0x700, 0x718, 0x768, 0x77c,
   0x790, 0x7a8, 0x7fc, 0x810, 0x838, 0x86c, 0x8ec, 0x980, 0xa08, 0xa54, 0xac4, 0xb2c, 0xb94,
   0xc04, 0xc84, 0xd50]

abbrev v1DropContract {M : Type} (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) (heap : Nat → Nat → SepProp)
    (atomId : AtomSep.ObjLink.AtomId) (sz stack : Nat) (own : BitVec 64 → Dfrac → M → SepProp) : Prop :=
  ∀ (ptr : BitVec 64) (v : M) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr atomId) ctx
      (dropGlueSpec heap ptr sz (own ptr .full v) pa sa stack)

abbrev v1SubMergeAbi {M : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (own : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (sc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat))
    (atomId : AtomSep.ObjLink.AtomId) (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (v : M) (bs : List (BitVec 8)) (pa sa : Nat) : Prop :=
  AbiCallOk onExit (pl.atomAddr atomId) ctx
    (prostMessageMergeUnifiedSpec own own mf heap block wt 99 3
      msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
      (msgPhysNeedU mode mf sc codec.stepPhys codec.errPhys 3 wt () v bs 99)
      (msgSlotsNeedU mode mf sc codec.stepSlots codec.errSlots 3 wt () v bs 99)
      (codec.stackNeedU 2 5600))

abbrev v1SubMergeContract {M : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (own : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (sc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat))
    (atomId : AtomSep.ObjLink.AtomId) (vecMax : M → Nat) : Prop :=
  ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : M) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen → vecMax v + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon mf sc wt () v bs 99).isSome = true) →
    v1SubMergeAbi codec own mf sc atomId wt msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa

structure V1MergeDepsU (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mode : BudgetMode)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) where
  codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block
  dropInnerStack : Nat
  dropPolyEncStack : Nat
  dropChunkedStack : Nat
  h_canon_dropInner : mode = .canon → dropInnerStack ≤ 5600
  h_code_v1 : ctx ⊢ CodeAtomLoaded mergeV1StateAtom pl
  h_ro_jt : ctx ⊢ RODataAtomLoaded mergeV1StateJtAtom pl
  h_ven_v1 : AtomNoVeneers pl mergeV1StateAtom.id v1StateCallOffs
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
  merge_ku_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.KeysUnsampled) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.KeysUnsampled.mergeField
      chunkedKUStepCanon wt () v bs 99).isSome = true) →
    v1SubMergeAbi codec ChunkedKeysUnsampledPBOwn V1State.Chunked.KeysUnsampled.mergeField
      chunkedKUStepCanon mergeChunkedKeysUnsampledAtom.id wt msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
  merge_ks_ok : v1SubMergeContract codec ChunkedKeysSampledPBOwn V1State.Chunked.KeysSampled.mergeField
    chunkedKSStepCanon mergeChunkedKeysSampledAtom.id (fun v => optEncMax v.sendingHdr)
  merge_hs_ok : v1SubMergeContract codec ChunkedHeaderSentPBOwn V1State.Chunked.HeaderSent.mergeField
    chunkedHSStepCanon mergeChunkedHeaderSentAtom.id
    (fun v => Nat.max (optEncMax v.sendingEk) (optDecMax v.receivingCt1))
  merge_cr_ok : v1SubMergeContract codec ChunkedCt1ReceivedPBOwn V1State.Chunked.Ct1Received.mergeField
    chunkedCRStepCanon mergeChunkedCt1ReceivedAtom.id (fun v => optEncMax v.sendingEk)
  merge_escr_ok : v1SubMergeContract codec ChunkedEkSentCt1ReceivedPBOwn
    V1State.Chunked.EkSentCt1Received.mergeField chunkedESCRStepCanon
    mergeChunkedEkSentCt1ReceivedAtom.id (fun v => optDecMax v.receivingCt2)
  merge_nhr_ok : v1SubMergeContract codec ChunkedNoHeaderReceivedPBOwn
    V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon
    mergeChunkedNoHeaderReceivedAtom.id (fun v => optDecMax v.receivingHdr)
  merge_hr_ok : v1SubMergeContract codec ChunkedHeaderReceivedPBOwn
    V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon
    mergeChunkedHeaderReceivedAtom.id (fun v => optDecMax v.receivingEk)
  merge_cs_ok : v1SubMergeContract codec ChunkedCt1SampledPBOwn V1State.Chunked.Ct1Sampled.mergeField
    chunkedCSStepCanon mergeChunkedCt1SampledAtom.id
    (fun v => Nat.max (optEncMax v.sendingCt1) (optDecMax v.receivingEk))
  merge_ercs_ok : v1SubMergeContract codec ChunkedEkReceivedCt1SampledPBOwn
    V1State.Chunked.EkReceivedCt1Sampled.mergeField chunkedERCSStepCanon
    mergeChunkedEkRecvCt1SampledAtom.id (fun v => optEncMax v.sendingCt1)
  merge_ca_ok : v1SubMergeContract codec ChunkedCt1AcknowledgedPBOwn
    V1State.Chunked.Ct1Acknowledged.mergeField chunkedCAStepCanon
    mergeChunkedCt1AcknowledgedAtom.id (fun v => optDecMax v.receivingEk)
  merge_c2s_ok : v1SubMergeContract codec ChunkedCt2SampledPBOwn V1State.Chunked.Ct2Sampled.mergeField
    chunkedC2SStepCanon mergeChunkedCt2SampledAtom.id (fun v => optEncMax v.sendingCt2)

namespace V1MergeDepsU

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}

@[expose] def calleeStackU (d : V1MergeDepsU onExit pl ctx mode heap block) : Nat :=
  match mode with
  | .linear => Nat.max (d.codec.levelStackNeed 2)
      (Nat.max d.dropInnerStack (Nat.max d.dropPolyEncStack d.dropChunkedStack))
  | .canon => 5600

@[expose] def stackNeedU (d : V1MergeDepsU onExit pl ctx mode heap block) : Nat :=
  0x330 + d.calleeStackU

theorem calleeStackU_bounds (d : V1MergeDepsU onExit pl ctx mode heap block) :
    d.codec.stackNeedU 2 5600 ≤ d.calleeStackU ∧
    d.dropInnerStack ≤ d.calleeStackU ∧
    d.codec.varintStack ≤ d.calleeStackU ∧
    (mode = .linear → d.codec.baseCalleeStack ≤ d.calleeStackU) ∧
    (mode = .linear → d.dropPolyEncStack ≤ d.calleeStackU) ∧
    (mode = .linear → d.dropChunkedStack ≤ d.calleeStackU) := by
  cases mode with
  | linear =>
    have h0 : d.codec.baseCalleeStack ≤ d.codec.levelStackNeed 2 := by
      dsimp only [SpqrProtoCodecDepsU.levelStackNeed]; omega
    have h1 := d.codec.baseCalleeStack_bounds
    unfold calleeStackU SpqrProtoCodecDepsU.stackNeedU
    simp only [Nat.max_def]; split_ifs <;> omega
  | canon =>
    have hdi := d.h_canon_dropInner rfl
    have hdv := (d.codec.h_canon_stacks rfl).1
    dsimp only [calleeStackU, SpqrProtoCodecDepsU.stackNeedU]
    exact ⟨Nat.le_refl _, hdi, by omega, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩

end V1MergeDepsU

/-! ## 2. Sub-Message `LoopBudgetU` Bridge Lemmas (`V1State.mergeField`) -/

section SubBridge

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

omit [SepPersistent ctx] in
theorem v1_sub_need_le_u {M : Type}
    {subMf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (subSc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat))
    {wrap : M → V1State.InnerState} {curPhys curSlots : Nat}
    {curM : V1State} {subInit : M} {cur rest : List (BitVec 8)}
    {endLen : Nat} {tag : BitVec 32} {wt_f : WireType}
    (hgt : endLen < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_eq : ∀ d, V1State.mergeField curM tag wt_f rest d =
      (mergeMessage subMf wt_f subInit rest d >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (wrap v') }, rest')))
    (hcan_sc : mode = .canon → ∀ f' p s, v1StateStepCanon () curM tag wt_f rest = some (f', p, s) →
      f' = () ∧ ∃ rf, mergeMsgCanon subMf subSc wt_f () subInit rest 99 = some (rf, p, s))
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      endLen 99 curPhys curSlots) :
    msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () subInit rest 99 ≤ curPhys ∧
    msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () subInit rest 99 ≤ curSlots ∧
    (mode = .canon → (mergeMsgCanon subMf subSc wt_f () subInit rest 99).isSome = true) ∧
    (mode = .canon → v1StateStepCanon () curM tag wt_f rest =
      some ((),
        msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () subInit rest 99,
        msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () subInit rest 99)) :=
  sub_msg_need_le_u (subSc := subSc) (subF0 := ()) (nextF := ()) (by decide : 3 ≤ 4)
    hgt (decodeKey_length_lt hdk) hdk
    (fun e h => by rw [hmf_eq 99, h]; rfl)
    (fun s' r' h => ⟨_, by rw [hmf_eq 99, h]; rfl⟩)
    hcan_sc hb

omit [SepPersistent ctx] in
theorem v1_sub_ok_loopU {M : Type}
    {subMf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {subSc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)}
    {wrap : M → V1State.InnerState} {curPhys curSlots pa' sa' : Nat}
    {curM : V1State} {subInit v' : M} {rest0 cur rest rest' : List (BitVec 8)}
    {len : BitVec 64} {tag : BitVec 32} {wt_f : WireType}
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_eq : V1State.mergeField curM tag wt_f rest 99 =
      (mergeMessage subMf wt_f subInit rest 99 >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (wrap v') }, rest')))
    (hsub : mergeMessage subMf wt_f subInit rest 99 = .ok (v', rest'))
    (hcan_eq : mode = .canon → v1StateStepCanon () curM tag wt_f rest =
      some ((),
        msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () subInit rest 99,
        msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () subInit rest 99))
    (hpa_sub : curPhys - msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () subInit rest 99 ≤ pa')
    (hsa_sub : curSlots - msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () subInit rest 99 ≤ sa')
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (rest'.length - (rest0.length - len.toNat))
        { curM with innerState := some (wrap v') } rest' (rest0.length - len.toNat) 99 ∧
    LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      { curM with innerState := some (wrap v') } rest' (rest0.length - len.toNat) 99 pa' sa' :=
  sub_msg_ok_loopU protoPrefixStep_v1State_mergeField hgt (decodeKey_length_lt hdk) hdk hsub
    (by rw [hmf_eq, hsub]; rfl) hcan_eq hpa_sub hsa_sub hloop hb

omit [SepPersistent ctx] in
theorem v1_sub_err_rem_u {M : Type}
    {subMf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {subSc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)}
    {wrap : M → V1State.InnerState} {subInit : M}
    {rest0 cur rest : List (BitVec 8)} {len : BitVec 64} {curM : V1State}
    {tag : BitVec 32} {wt_f : WireType} {esub : DecodeErr} {curPhys curSlots pa' sa' : Nat}
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_eq : V1State.mergeField curM tag wt_f rest 99 =
      (mergeMessage subMf wt_f subInit rest 99 >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (wrap v') }, rest')))
    (hsub : mergeMessage subMf wt_f subInit rest 99 = .error esub)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots)
    (hpa_sub : curPhys - msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () subInit rest 99 ≤ pa')
    (hsa_sub : curSlots - msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () subInit rest 99 ≤ sa') :
    mode = .linear ∧
    ∃ e, mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e ∧
      prostErrStepPhys ≤ pa' ∧ prostErrStepSlots ≤ sa' ∧
      physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa' - prostErrStepPhys ∧
      slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa' - prostErrStepSlots := by
  have herr : V1State.mergeField curM tag wt_f rest 99 = .error esub := by
    rw [hmf_eq, hsub]; rfl
  obtain ⟨hlin, e, hmm, hp_rem, hs_rem⟩ := loopU_err_of_field protoPrefixStep_v1State_mergeField
    hdv0 hlen_le hgt hdk herr hloop hb
  subst hlin
  dsimp only [msgPhysNeedU, msgSlotsNeedU] at hp_rem hs_rem
  dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hpa_sub hsa_sub
  rw [hsub] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
  have hep := deps.codec.errPhys_bounds; have hes := deps.codec.errSlots_bounds
  have hsp := deps.codec.stepPhys_bounds; have hss := deps.codec.stepSlots_bounds
  exact ⟨rfl, e, hmm, by omega, by omega, by omega, by omega⟩

end SubBridge

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base

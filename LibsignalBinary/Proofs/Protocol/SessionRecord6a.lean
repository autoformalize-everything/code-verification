/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge3b

/-!
# `SessionRecord::deserialize` Spec & Generalized Cost Interface (`P055`, `Protocol.SessionRecord6a`)

Defines `sessionRecordDeserializeSpec` (`100%` `rfl`-identical to
`Cli.StoresSpecs.sessionRecordDeserializeSpec`), the cost-model-parameterized
`RecordDeserCodecs` bundle (specializing by `rfl` to `ProtocolSessionRecordCodecs`
while letting `PoolAlloc` plug in pooled `merge_field` / `bytes::merge` / `grow_one`
budgets with zero proof duplication), and `.rodata` extraction helpers
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails
  ptsTo ptsToU64 ptsToUninit ptsTo_append
  sepExists_intro sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left emp_sepConj
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
  freePhysRefund
)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes)
open LibsignalBinary.Proofs.Runtime.Defs (
  growOneVecU8Sym rawVecGrowOne24Cap rawVecGrowOne24FreshSpec rawVecGrowOne24ReallocSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  grow_one_vec_u8_fresh_in_runtime_ctx grow_one_vec_u8_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolMergedRoCtx
  ro_alias_cst16_off250 ro_alias_cst16_off260
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeVecAtom ProstBufCursorOwn ProstDecodeErr0Own prostBytesMergeSubStack
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData mergeSessionStructureField
  varintErrPhys varintErrSlots bytesFieldPhys bytesFieldSlots
  submessageLoopPhys submessageLoopSlots lengthDelimitedPhys lengthDelimitedSlots
  ssMergeFieldPhys ssMergeFieldSlots
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn ssMaxVecLen)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps mergeAllocStack chainMergeSubStack chainMergeSubStack_bounds
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (sub_bytes_merge_vec_ok)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  FILE_CAP sessionRecordDeserializeAtom sessionStructureMergeFieldAtom
  SessionRecordDeserResultOwn mergeRecordField grow24Phys grow24Slots
  ProtocolSessionRecordCodecs
)
open LibsignalBinary.Generated.Protocol (
  cst16_off250Atom cst16_off250AtomId
  cst16_off260Atom cst16_off260AtomId
)

/-! ## 1. `sessionRecordDeserializeSpec` (`rfl`-Aligned with `Cli.StoresSpecs`) & Stack Bounds -/

/-- `SessionRecord::deserialize(sretPtr @ x8 : 368 B, slicePtr @ x0, sliceLen @ x1)`
(`100%` `rfl`-identical to `Cli.StoresSpecs.sessionRecordDeserializeSpec`). -/
@[expose] def sessionRecordDeserializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (dec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - codecPhys ≤ pa ∧ slotsAvail - codecSlots ≤ sa⌝ ∗
      SessionRecordDeserResultOwn m.Block sretPtr (dec bs) ∗
      ptsTo slicePtr dqSlice bs ∗
      m.Heap pa sa

#derive_abi_frames sessionRecordDeserializeSpec

@[expose] def sessDeserSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  30864 + mergeAllocStack m

@[expose] def sessDeserStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  32768 + mergeAllocStack m

theorem sessDeserSubStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    1904 + sessDeserSubStack m = sessDeserStackNeed m ∧
    32 ≤ sessDeserSubStack m ∧
    512 + chainMergeSubStack 99 m ≤ sessDeserSubStack m ∧
    96 * (100 + 1) + 192 + m.mallocStackNeed ≤ sessDeserSubStack m ∧
    224 + prostBytesMergeSubStack m ≤ sessDeserSubStack m ∧
    80 + 32 + m.mallocStackNeed ≤ sessDeserSubStack m ∧
    96 + m.mallocStackNeed ≤ sessDeserSubStack m ∧
    192 + m.mallocStackNeed ≤ sessDeserSubStack m ∧
    32 + m.mallocStackNeed ≤ sessDeserSubStack m ∧
    176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ sessDeserSubStack m ∧
    112 + m.mallocStackNeed ≤ sessDeserSubStack m ∧
    112 + Nat.max 64 m.reallocStackNeed ≤ sessDeserSubStack m ∧
    128 + m.freeStackNeed ≤ sessDeserSubStack m ∧
    48 + m.freeStackNeed ≤ sessDeserSubStack m ∧
    m.freeStackNeed ≤ sessDeserSubStack m := by
  have _hb := chainMergeSubStack_bounds 99 m (by decide)
  have hm : m.mallocStackNeed ≤ mergeAllocStack m :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hr : m.reallocStackNeed ≤ mergeAllocStack m :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hf : m.freeStackNeed ≤ mergeAllocStack m :=
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have h64 : 64 ≤ mergeAllocStack m := Nat.le_max_left _ _
  have hmr : m.mallocStackNeed.max m.reallocStackNeed ≤ mergeAllocStack m :=
    Nat.max_le.mpr ⟨hm, hr⟩
  have h64r : (64 : Nat).max m.reallocStackNeed ≤ mergeAllocStack m :=
    Nat.max_le.mpr ⟨h64, hr⟩
  unfold sessDeserSubStack sessDeserStackNeed chainMergeSubStack prostBytesMergeSubStack
  change _ ∧ _ ∧ _ ∧ _ ∧ (224 + (176 + mergeAllocStack m) ≤ _) ∧ _
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

attribute [local irreducible] chainMergeSubStack sessDeserSubStack

/-! ## 2. Cost-Model-Parameterized `RecordDeserCodecs` (`PoolAlloc`-Ready) -/

/-- `P029` `AbiSpec` parameterized by custom `(ssPhys, ssSlots)` at `depth = 99`. -/
@[expose] def sessionStructureMergeFieldGenSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (ssPhys : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat)
    (ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat)
    (tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 512 + chainMergeSubStack 99 m
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      rb.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      rb.x2.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x3 = bufPtrPtr ∧
      rb.x4.truncate 32 = BitVec.ofNat 32 99 ∧
      1 ≤ tag ∧ tag < 2 ^ 29 ∧
      2 ≤ 99 ∧ 99 < 2 ^ 32 ∧
      bs.length ≤ PROTO_LEN_CAP ∧
      ssMaxVecLen sd + bs.length ≤ PROTO_LEN_CAP ∧
      ssPhys sd tag wt bs ≤ physAvail ∧
      ssSlots sd tag wt bs ≤ slotsAvail⌝ ∗
    SessionStructureOwn m.Block selfPtr .full sd ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeSessionStructureField 99 sd tag wt bs with
    | some (sd', bs') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧
          physAvail - ssPhys sd tag wt bs ≤ pa ∧
          slotsAvail - ssSlots sd tag wt bs ≤ sa⌝ ∗
        SessionStructureOwn m.Block selfPtr .full sd' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗
        m.Heap pa sa
    | none =>
      ∃ₛ sdErr : ProtoSessionData, ∃ₛ pa sa : Nat,
        ⌜physAvail - ssPhys sd tag wt bs ≤ pa ∧
          slotsAvail - ssSlots sd tag wt bs ≤ sa⌝ ∗
        SessionStructureOwn m.Block selfPtr .full sdErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 3 rb'.x0 ∗
        m.Heap pa sa

#derive_abi_frames sessionStructureMergeFieldGenSpec

/-- `subBytesMergeVecSpec` parameterized by custom `(bPhys, bSlots)`. -/
@[expose] def subBytesMergeGenSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bPhys : Nat → Nat) (bSlots : Nat) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldBs bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + prostBytesMergeSubStack m
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bPhys cur.length ≤ physAvail ∧ bSlots ≤ slotsAvail⌝ ∗
    RustVecU8Own m.Block vecPtr .full oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeBytes wt cur with
    | some (valBs, cur') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧ physAvail - bPhys cur.length ≤ pa ∧
          slotsAvail - bSlots ≤ sa ∧
          cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
        RustVecU8Own m.Block vecPtr .full valBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
        ptsTo dataPtr dq bs ∗ m.Heap pa sa
    | none =>
      ∃ₛ pa sa : Nat,
        ⌜mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
          physAvail - bPhys cur.length ≤ pa - mallocPhysCost 128 ∧
          slotsAvail - bSlots ≤ sa - mallocSlotsCost 128⌝ ∗
        RustVecU8Own m.Block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErr0Own m.Block rb'.x0 ∗ m.Heap pa sa

#derive_abi_frames subBytesMergeGenSpec

/-- `RawVec<Vec<u8>>::grow_one` fresh (`cap = 0`) spec parameterized by `(gPhys0, gSlots0)`. -/
@[expose] def growVec24FreshGenSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (gPhys0 gSlots0 : Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      gPhys0 ≤ physAvail ∧ gSlots0 ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64, ∃ₛ pa sa : Nat,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 96 ≤ USER_VA_LIMIT ∧
        newPtr.toNat + 96 ≤ 2 ^ 64 ∧ physAvail - gPhys0 ≤ pa ∧ slotsAvail - gSlots0 ≤ sa⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr 96 ∗ m.Block newPtr 96 ∗ m.Heap pa sa

#derive_abi_frames growVec24FreshGenSpec

/-- `RawVec<Vec<u8>>::grow_one` realloc (`0 < oldCap`) spec parameterized by `(gPhys, gSlots)`. -/
@[expose] def growVec24ReallocGenSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (gPhys gSlots : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max 64 m.reallocStackNeed
  pre := fun rb =>
    let newReq := 24 * rawVecGrowOne24Cap oldCap
    ⌜rb.x0 = selfPtr ∧ selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      0 < oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ 24 * oldCap ∧ newReq ≤ MAX_MALLOC_REQ ∧
      gPhys ≤ physAvail ∧ gSlots ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (24 * oldCap - bs.length) ∗
    m.Block oldPtr (24 * oldCap) ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let newCap := rawVecGrowOne24Cap oldCap
    let newReq := 24 * newCap
    ∃ₛ newPtr : BitVec 64, ∃ₛ pa sa : Nat,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
        newPtr.toNat + newReq ≤ 2 ^ 64 ∧ physAvail - gPhys ≤ pa ∧ slotsAvail - gSlots ≤ sa⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      m.Block newPtr newReq ∗ m.Heap pa sa

#derive_abi_frames growVec24ReallocGenSpec

/-- Generalized codec/growth bundle for `SessionRecord::deserialize` (`P055`), allowing custom
`(ssPhys, ssSlots, bPhys, bSlots, gPhys, gSlots)` cost functions. -/
structure RecordDeserCodecs (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ssPhys ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat)
    (bPhys : Nat → Nat) (bSlots : Nat)
    (gPhys gSlots : Nat → Nat) : Prop where
  mergeExt : ProtocolMergeExtDeps onExit pl ctx m
  merge_field_ok : ∀ tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa,
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (sessionStructureMergeFieldGenSpec m ssPhys ssSlots tag wt
        selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa)
  bytes_merge_ok : ∀ wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (subBytesMergeGenSpec m bPhys bSlots wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa)
  grow_fresh_ok : ∀ selfPtr oldPtr pa sa,
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (growVec24FreshGenSpec m (gPhys 0) (gSlots 0) selfPtr oldPtr pa sa)
  grow_realloc_ok : ∀ selfPtr oldPtr oldCap bs pa sa,
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (growVec24ReallocGenSpec m (gPhys oldCap) (gSlots oldCap) selfPtr oldPtr oldCap bs pa sa)

@[expose] def recordFieldGenPhys
    (ssPhys : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat)
    (bPhys gPhys : Nat → Nat)
    (st : List (List (BitVec 8)) × Option ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 =>
    lengthDelimitedPhys (mergeSessionStructureField 99) ssPhys wt
      (st.2.getD emptySessionData) bs + mallocPhysCost 128
  | 2 => bPhys bs.length + gPhys st.1.length + mallocPhysCost 128
  | _ => varintErrPhys

@[expose] def recordFieldGenSlots
    (ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat)
    (bSlots : Nat) (gSlots : Nat → Nat)
    (st : List (List (BitVec 8)) × Option ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 =>
    lengthDelimitedSlots (mergeSessionStructureField 99) ssSlots wt
      (st.2.getD emptySessionData) bs + mallocSlotsCost 128
  | 2 => bSlots + gSlots st.1.length + mallocSlotsCost 128
  | _ => varintErrSlots

@[expose] def recordDecodeGenPhys
    (ssPhys : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat)
    (bPhys gPhys : Nat → Nat) (bs : List (BitVec 8)) : Nat :=
  submessageLoopPhys mergeRecordField (recordFieldGenPhys ssPhys bPhys gPhys)
    0 (bs.length + 1) ([], none) bs

@[expose] def recordDecodeGenSlots
    (ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat)
    (bSlots : Nat) (gSlots : Nat → Nat) (bs : List (BitVec 8)) : Nat :=
  submessageLoopSlots mergeRecordField (recordFieldGenSlots ssSlots bSlots gSlots)
    0 (bs.length + 1) ([], none) bs

/-- Stateless instantiation of `RecordDeserCodecs` from `ProtocolSessionRecordCodecs`
(`recordDecodeGenPhys` / `recordDecodeGenSlots` equal `recordDecodePhys` / `recordDecodeSlots` by `rfl`). -/
theorem RecordDeserCodecs.ofStateless {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hrp : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    RecordDeserCodecs onExit pl ctx m
      (ssMergeFieldPhys 99) (ssMergeFieldSlots 99)
      bytesFieldPhys bytesFieldSlots grow24Phys grow24Slots := by
  refine ⟨codecs.mergeExt,
    fun tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa =>
      codecs.merge_field_ok 99 tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa,
    fun wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa =>
      sub_bytes_merge_vec_ok codecs.mergeExt.prost wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa,
    ?_, ?_⟩
  · intro selfPtr oldPtr pa sa
    refine AbiCallOk.conseq
      (spec := rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr pa sa m.mallocStackNeed)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
      (grow_one_vec_u8_fresh_in_runtime_ctx m selfPtr oldPtr pa sa hrp hrt hm)
    · dsimp only [growVec24FreshGenSpec, rawVecGrowOne24FreshSpec, grow24Phys, grow24Slots]
      refine pure_sepConj_elim_left fun ⟨h0, hnz, hal, h16, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h0, hnz, hal, h16,
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_add_right _ _) hp),
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_add_right _ _) hs)⟩ Entails.rfl
    · dsimp only [growVec24FreshGenSpec, rawVecGrowOne24FreshSpec, grow24Phys, grow24Slots]
      refine sepExists_mono fun newPtr => pure_sepConj_elim_left fun ⟨hnz, hal, hva, hbnd⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro (fun p => ∃ₛ s, _) (pa - mallocPhysCost 96))
      refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 96))
      exact pure_sepConj_intro_left ⟨hnz, hal, hva, hbnd,
        Nat.sub_le_sub_left (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)) pa,
        Nat.sub_le_sub_left (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)) sa⟩ Entails.rfl
  · intro selfPtr oldPtr oldCap bs pa sa
    refine AbiCallOk.conseq
      (spec := rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa
        (Nat.max 64 m.reallocStackNeed))
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
      (grow_one_vec_u8_realloc_in_runtime_ctx m selfPtr oldPtr oldCap bs pa sa hrp hrt hm)
    · dsimp only [growVec24ReallocGenSpec, rawVecGrowOne24ReallocSpec, grow24Phys, grow24Slots]
      refine pure_sepConj_elim_left fun ⟨h0, hnz, hal, h16, hpos, honz, hlen, hmax, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h0, hnz, hal, h16, hpos, honz, hlen, hmax,
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hp),
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hs)⟩ Entails.rfl
    · dsimp only [growVec24ReallocGenSpec, rawVecGrowOne24ReallocSpec, grow24Phys, grow24Slots]
      refine sepExists_mono fun newPtr => pure_sepConj_elim_left fun ⟨hnz, hal, hva, hbnd⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro (fun p => ∃ₛ s, _)
        (pa - reallocPhysCost (24 * rawVecGrowOne24Cap oldCap) + freePhysRefund (24 * oldCap)))
      refine Entails.trans ?_ (sepExists_intro _ (sa - reallocSlotsCost (24 * rawVecGrowOne24Cap oldCap)))
      exact pure_sepConj_intro_left ⟨hnz, hal, hva, hbnd,
        Nat.le_trans (Nat.sub_le_sub_left (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _)) pa)
          (Nat.le_add_right _ _),
        Nat.sub_le_sub_left (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _)) sa⟩ Entails.rfl

/-! ## 3. `.rodata` Constants (`cst16_off250`, `cst16_off260`) & `Err` Result Packing -/

theorem cst16_off250_extract {pl : LinkPlacement} (hpl : ProtocolPlacementCore pl) :
    ProtocolMergedRoCtx pl ⊢
      ptsTo (pl.atomAddr cst16_off250AtomId) .discarded cst16_off250Atom.bytes :=
  Entails.trans (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (ro_alias_cst16_off250 hpl))
    (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide))

theorem cst16_off250_le128 :
    leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0) =
      leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by
  decide

@[expose] def speDeserErrTag : Nat :=
  (word64OfBytesLE cst16_off260Atom.bytes 8 - speTagBaseWord).toNat

theorem speDeserErrTag_isCopy : isSpeCopyTag speDeserErrTag = true := by
  decide

theorem cst16_off260_extract {pl : LinkPlacement} (hpl : ProtocolPlacementCore pl) :
    ProtocolMergedRoCtx pl ⊢
      ptsTo (pl.atomAddr cst16_off260AtomId) .discarded cst16_off260Atom.bytes :=
  Entails.trans (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (ro_alias_cst16_off260 hpl))
    (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide))

theorem cst16_off260_le128 :
    leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0) =
      leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 speDeserErrTag) := by
  decide

theorem pack_deser_err_result (block : BitVec 64 → Nat → SepProp)
    (sretPtr ptr181 : BitVec 64) (u24 tail312 : List (BitVec 8))
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hu24 : u24.length = 24) (ht312 : tail312.length = 312) :
    (ptsTo sretPtr .full
        (leBytes64 vecNoneNicheWord ++
          leBytes64 (speTagBaseWord + BitVec.ofNat 64 speDeserErrTag)) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 ptr181 ++ leBytes64 40#64) ∗
      ptsTo (sretPtr + 32#64) .full u24 ∗
      ptsTo (sretPtr + 56#64) .full tail312) ⊢
    SessionRecordDeserResultOwn block sretPtr none := by
  have hs0 : ptsTo sretPtr .full
      (leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 speDeserErrTag)) =
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
        ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 speDeserErrTag)) := by
    dsimp only [ptsToU64]
    rw [ptsTo_append (addr := sretPtr) (dq := .full)
      (bs1 := leBytes64 vecNoneNicheWord)
      (bs2 := leBytes64 (speTagBaseWord + BitVec.ofNat 64 speDeserErrTag)) (by simp)]
    rfl
  let payload40 := (leBytes64 ptr181 ++ leBytes64 40#64) ++ u24
  have hp40_len : payload40.length = 40 := by simp [payload40, hu24]
  have hs8_48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hjoin40 : (ptsTo (sretPtr + 16#64) .full (leBytes64 ptr181 ++ leBytes64 40#64) ∗
      ptsTo (sretPtr + 32#64) .full u24) = ptsTo ((sretPtr + 8#64) + 8#64) .full payload40 := by
    have ha := (ptsTo_append (addr := sretPtr + 16#64) (dq := .full)
      (bs1 := leBytes64 ptr181 ++ leBytes64 40#64) (bs2 := u24) (by simp [hu24])).symm
    simp only [List.length_append, AtomSep.length_leBytes64, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at ha ⊢
    exact ha
  rw [hs0]; sep_rw [Entails.of_eq hjoin40]
  have hspe : (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 speDeserErrTag) ∗
      ptsTo ((sretPtr + 8#64) + 8#64) .full payload40) ⊢
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full := by
    dsimp only [SignalProtocolErrorAnyOwn]
    refine Entails.trans ?_ (sepExists_intro _ (.copy speDeserErrTag payload40))
    dsimp only [SignalProtocolErrorValOwn]
    rw [pure_eq_emp ⟨hs8_48, speDeserErrTag_isCopy, hp40_len⟩, emp_sepConj]; exact Entails.rfl
  sep_rw [hspe]
  dsimp only [SessionRecordDeserResultOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail312)
  rw [pure_eq_emp ⟨hsret368, ht312⟩, emp_sepConj]; sep_frame

end LibsignalBinary.Proofs.Protocol.SessionRecord6a

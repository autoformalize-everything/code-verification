/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import

/-!
# Shared `prost::encoding` Primitive `AbiSpec` Interfaces (`Protocol.CodecsProstSpecs`)

Shared `AbiSpec` contracts for the 6 `prost::encoding` primitives in `GeneratedLean.ProtocolAtoms`:
1. `P044` `prost::encoding::varint::decode_varint_slice` (`decodeVarintSliceSpec`),
2. `P050` `prost::encoding::int32::merge::<&mut &[u8]>` (`prostInt32MergeSpec`),
3. `P051` `prost::encoding::uint64::merge::<&mut &[u8]>` (`prostUint64MergeSpec`),
4. `P038` `prost::encoding::bytes::merge::<Vec<u8>, &mut &[u8]>` (`prostBytesMergeVecSpec`),
5. `P042` `prost::encoding::skip_field::<&mut &[u8]>` (`prostSkipFieldSpec`),
6. `P039` `prost::encoding::varint::encode_varint::<Vec<u8>>` (`prostEncodeVarintCapSpec`),
decoupling Prost primitive proofs from wire/session codec callers in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProstSpecs

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint skipField mergeBytes
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProstStackEntry ProstStackBufOwn ProstKindNonOwning
  ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
)
open LibsignalBinary.Generated.Protocol (
  rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5int325mergeQRShECsaH01afIOROt_18libsignal_protocolAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6uint645mergeQRShECsaH01afIOROt_18libsignal_protocolAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtom
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtom
)

abbrev decodeVarintSliceAtom :=
  rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtom
#derive_code_word_tree decodeVarintSliceAtom

abbrev prostInt32MergeAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5int325mergeQRShECsaH01afIOROt_18libsignal_protocolAtom

abbrev prostUint64MergeAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6uint645mergeQRShECsaH01afIOROt_18libsignal_protocolAtom

abbrev prostBytesMergeVecAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtom
#derive_code_word_tree prostBytesMergeVecAtom

abbrev prostSkipFieldAtom :=
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtom

abbrev prostEncodeVarintVecAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtom

/-! ## 1. Cursor, Pre-Reserved `Vec<u8>`, & `DecodeError` Envelopes -/

/-- Two-level `&mut &[u8]` cursor (`rfl`-identical to `Cli.ParseProstVarint1.CliProstBufCursorOwn`). -/
@[expose] def ProstBufCursorOwn (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
    dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
  ptsToU64 bufPtrPtr .full slicePtr ∗
  ptsToU64 slicePtr .full dataPtr ∗
  ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)

/-- Pre-reserved `Vec<u8>` header + buffer ownership (`0 < cap`, `bs.length ≤ cap`) for zero-alloc
`encode_varint` and message encoding (`rfl`-aligned with `Cli.SpqrSendOwn.SpqrByteVecCapOwn`). -/
@[expose] def VecU8CapOwn (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
    bs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
  ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
  ptsTo bufPtr .full bs ∗
  ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)

/-- Fresh `Box<prost::error::Inner>` with non-owning `DecodeErrorKind`, `cap = 0`, `es = []`
(`rfl`-identical to `Cli.ParseProstVarint1.CliProstDecodeErr0Own`). -/
@[expose] def ProstDecodeErr0Own (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) : SepProp :=
  ∃ₛ kindBytes : List (BitVec 8),
    ⌜ProstKindNonOwning kindBytes⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 []

theorem prostDecodeErr0Own_peek_nz (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    ProstDecodeErr0Own block boxPtr ⊢
      ⌜boxPtr ≠ 0#64⌝ ∗ ProstDecodeErr0Own block boxPtr := by
  unfold ProstDecodeErr0Own
  refine sepExists_elim fun kb => pure_sepConj_elim_left fun hkind => ?_
  unfold ProstDecodeErrorInnerOwn
  refine sepExists_elim fun sp => pure_sepConj_elim_left fun hbnd => ?_
  refine pure_sepConj_intro_left hbnd.1 ?_
  let inner : BitVec 64 → SepProp := fun stackPtr =>
    ⌜boxPtr ≠ 0#64 ∧ boxPtr.toNat % 16 = 0 ∧ boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧
      boxPtr.toNat + 72 ≤ 2 ^ 64 ∧ kb.length = 48⌝ ∗
    ptsToU64 boxPtr .full (BitVec.ofNat 64 0) ∗
    ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
    ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 ([] : List ProstStackEntry).length) ∗
    ptsTo (boxPtr + 24#64) .full kb ∗
    block boxPtr 72 ∗
    ProstStackBufOwn block 0 stackPtr []
  exact Entails.trans
    (Entails.trans (pure_sepConj_intro_left hbnd Entails.rfl) (sepExists_intro inner sp))
    (Entails.trans (pure_sepConj_intro_left hkind Entails.rfl)
      (sepExists_intro (fun kb' => ⌜ProstKindNonOwning kb'⌝ ∗
        ProstDecodeErrorInnerOwn block boxPtr kb' 0 []) kb))

/-! ## 2. `decode_varint_slice`, `int32::merge`, `uint64::merge`, `bytes::merge`, `skip_field`, `encode_varint` -/

/-- `prost::encoding::varint::decode_varint_slice(sretPtr @ x0 : 24 B, dataPtr @ x1, len @ x2)`:
called when `bs ≠ []` and either `11 ≤ bs.length` or `(bs.getLast hne).getLsbD 7 = false`. -/
@[expose] def decodeVarintSliceSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail mallocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + 32 + mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dataPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      (∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false) ∧
      bs.length < 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsTo dataPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    match decodeVarint bs with
    | some (val, bs') =>
      ptsToU64 sretPtr .full 0#64 ∗
      ptsToU64 (sretPtr + 8#64) .full val ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (bs.length - bs'.length)) ∗
      ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail
    | none =>
      ∃ₛ boxPtr : BitVec 64, ∃ₛ pad8 : List (BitVec 8),
        ⌜pad8.length = 8⌝ ∗
        ptsToU64 sretPtr .full 1#64 ∗
        ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
        ptsTo (sretPtr + 16#64) .full pad8 ∗
        ProstDecodeErr0Own block boxPtr ∗
        ptsTo dataPtr dq bs ∗
        heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

#derive_abi_frames decodeVarintSliceSpec

/-- Pure `prost::encoding::int32::merge` / `uint64::merge` step (`wt = .varint`). -/
@[expose] def mergeVarintField (wt : WireType) (bs : List (BitVec 8)) :
    Option (BitVec 64 × List (BitVec 8)) :=
  if wt == .varint then decodeVarint bs else none

/-- `prost::encoding::int32::merge::<&mut &[u8]>(wt @ w0, valPtr @ x1 : &mut u32, bufPtrPtr @ x2)`. -/
@[expose] def prostInt32MergeSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 32) (bs : List (BitVec 8))
    (physAvail slotsAvail mallocStackNeed : Nat) : AbiSpec where
  stackNeed := 192 + mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1 = valPtr ∧ rb.x2 = bufPtrPtr ∧
      valPtr.toNat + 4 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ptsToU32 valPtr .full oldVal ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeVarintField wt bs with
    | some (val, bs') =>
      ⌜rb'.x0 = 0#64⌝ ∗
      ptsToU32 valPtr .full (val.truncate 32) ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail
    | none =>
      ptsToU32 valPtr .full oldVal ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗
      ProstDecodeErr0Own block rb'.x0 ∗
      heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

#derive_abi_frames prostInt32MergeSpec

/-- `prost::encoding::uint64::merge::<&mut &[u8]>(wt @ w0, valPtr @ x1 : &mut u64, bufPtrPtr @ x2)`. -/
@[expose] def prostUint64MergeSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail mallocStackNeed : Nat) : AbiSpec where
  stackNeed := 192 + mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1 = valPtr ∧ rb.x2 = bufPtrPtr ∧
      valPtr.toNat + 8 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ptsToU64 valPtr .full oldVal ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeVarintField wt bs with
    | some (val, bs') =>
      ⌜rb'.x0 = 0#64⌝ ∗
      ptsToU64 valPtr .full val ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail
    | none =>
      ptsToU64 valPtr .full oldVal ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗
      ProstDecodeErr0Own block rb'.x0 ∗
      heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

#derive_abi_frames prostUint64MergeSpec

/-- Per-step physical memory upper bound for `bytes::merge` (`rfl`-aligned with `Cli.ParseProstBytes1`). -/
@[expose] def bytesMergeStepPhys (maxReq : Nat) : Nat :=
  Nat.max 1081344 (Arm64.Process.pageAlignUp (maxReq + 20) + 16384)

/-- Sub-stack budget for `bytes::merge` (`rfl`-aligned with `Cli.ParseProstBytes1`). -/
@[expose] def prostBytesMergeSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  176 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

/-- `prost::encoding::bytes::merge::<Vec<u8>, &mut &[u8]>` (`prostBytesMergeVecAtom`, `rfl`-aligned
with `Cli.ParseProstBytes1.cliProstBytesMergeSpec`, with monotonic `∃ₛ pa sa` post-heap so
`clear`+realloc refunds compose without losing headroom). -/
@[expose] def prostBytesMergeVecSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + prostBytesMergeSubStack m
  pre := fun rb =>
    let stepPhys := bytesMergeStepPhys (Nat.max 72 (2 * bs.length))
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1 = vecPtr ∧
      rb.x2 = bufPtrPtr ∧
      bs.length < 2 ^ 62 ∧
      Nat.max 72 (2 * bs.length) ≤ MAX_MALLOC_REQ ∧
      2 * stepPhys ≤ physAvail ∧
      72 ≤ slotsAvail⌝ ∗
    RustVecU8Own m.Block vecPtr .full oldBs ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let stepPhys := bytesMergeStepPhys (Nat.max 72 (2 * bs.length))
    match mergeBytes wt bs with
    | some (valBs, bs') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧ physAvail - 2 * stepPhys ≤ pa ∧ slotsAvail - 72 ≤ sa⌝ ∗
        RustVecU8Own m.Block vecPtr .full valBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗
        m.Heap pa sa
    | none =>
      ∃ₛ pa sa : Nat,
        ⌜physAvail - 2 * stepPhys ≤ pa ∧ slotsAvail - 72 ≤ sa⌝ ∗
        RustVecU8Own m.Block vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErr0Own m.Block rb'.x0 ∗
        m.Heap pa sa

#derive_abi_frames prostBytesMergeVecSpec

/-- `prost::encoding::skip_field::<&mut &[u8]>` (`prostSkipFieldAtom`, `rfl`-aligned with
`Cli.ParseProstSkip1.cliProstSkipFieldSpec`). -/
@[expose] def prostSkipFieldSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail mallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 * (depth + 1) + 192 + mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1.truncate 32 = tag ∧
      rb.x2 = bufPtrPtr ∧
      rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧
      depth < 2 ^ 32 ∧ bs.length < 2 ^ 64 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    match skipField (2 * bs.length + 2) depth tag.toNat wt bs with
    | some bs' =>
      ⌜rb'.x0 = 0#64⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail
    | none =>
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗
      ProstDecodeErr0Own block rb'.x0 ∗
      heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

#derive_abi_frames prostSkipFieldSpec

/-- Pre-reserved `prost::encoding::varint::encode_varint(val @ x0, vecPtr @ x1)` (`0` heap
allocations, `rfl`-identical to `Cli.SpqrSendVarint.prostEncodeVarintCapSpec`). -/
@[expose] def prostEncodeVarintCapSpec (val vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
    VecU8CapOwn vecPtr bufPtr cap bs
  post := fun _ _ => VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint val)

#derive_abi_frames prostEncodeVarintCapSpec

/-- Hypothesis bundle of the 6 `prost::encoding` primitive contracts consumed by wire and
session storage codec proofs. -/
structure ProtocolProstPrimitives (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  decode_varint_slice_ok : ∀ sretPtr dataPtr dq bs pa sa,
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (decodeVarintSliceSpec m.Heap m.Block sretPtr dataPtr dq bs pa sa m.mallocStackNeed)
  int32_merge_ok : ∀ wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs pa sa,
    AbiCallOk onExit (pl.atomAddr prostInt32MergeAtom.id) ctx
      (prostInt32MergeSpec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs
        pa sa m.mallocStackNeed)
  uint64_merge_ok : ∀ wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs pa sa,
    AbiCallOk onExit (pl.atomAddr prostUint64MergeAtom.id) ctx
      (prostUint64MergeSpec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs
        pa sa m.mallocStackNeed)
  bytes_merge_vec_ok : ∀ wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa,
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (prostBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa)
  skip_field_ok : ∀ wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa,
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (prostSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        pa sa m.mallocStackNeed)
  encode_varint_cap_ok : ∀ val vecPtr bufPtr cap bs,
    AbiCallOk onExit (pl.atomAddr prostEncodeVarintVecAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs)

end LibsignalBinary.Proofs.Protocol.CodecsProstSpecs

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
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4e -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4f -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc4e5
import LibsignalBinary.Proofs.Protocol.CodecsProst9

/-!
# Unified 4-`Vec` Protobuf Deserialization Loop Interface (`Protocol.AutoArm64W1S6DeserDefs`)

Parameterizes the 4-`Vec<u8>` protobuf decode loops (`P035` `SignalMessage::try_from` and `P028`
`PreKeySignalMessage::try_from`) over a single `ProtoDeser4LoopIface` abstraction with two
constructors:

1. `ProtoDeser4LoopIface.ofStandard`: linear per-byte worst-case budget on an arbitrary
   `MallocngIface`.
2. `ProtoDeser4LoopIface.ofDeser4`: amortized potential-tracked `Deser4State` pool budget on
   `mkMallocngIfaceGib2` under `FILE_CAP`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails GName MachineRegs Reaches
  SepPersistent SepProp StackBelow emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  ptsTo_append sepConj_assoc sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists sepExists_elim sepExists_intro sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  Gib2IfacePred MallocngBlock MallocngHeapPAt MallocngIface MallocngPlacement mkMallocngIfaceGib2
)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint mergeBytes mergeUint32 recursionLimit skipField
)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolPlacementCore decodeVarintSlowSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OptVecU8Own ProstDecodeErrorInnerOwn ProstKindNonOwning RustVecU8Own vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  DecodeVarintSlowPost ProtocolExtWire SliceRefOwn decodeVarintSlowCallSpec invalidVarintKindWord
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own ProtocolProstPrimitives
  decodeVarintSliceAtom decodeVarintSliceSpec mergeVarintField
  prostBytesMergeSubStack prostBytesMergeVecAtom
  prostInt32MergeAtom prostInt32MergeSpec prostSkipFieldAtom prostSkipFieldSpec
  prostDecodeErr0Own_peek_nz
)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (mallocSlotsCost_le_32)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  decodeVarintAux_suffix decodeVarint_none_of_varintSlow_none drop_chain
  mergeBytes_some_suffix prostKindNonOwning_of_word skipField_some_suffix
  smStepPhys smStepSlots smSubStackNeed suffix_of_drop_k varintSlow_some_iff
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  DecodeVarintSlowOk cursor_chain_ptr mergeVarintField_eq_mergeUint32
  ptsToU64_pair_eq ptsTo_split_at_drop reaches_pre_pure sub_ptr_bound
  smSubBytesMergeVecSpec smSubDecodeVarintSliceSpec smSubDecodeVarintSlowSpec
  smSubInt32MergeSpec smSubSkipFieldSpec
  sm_sub_bytes_merge_vec_ok sm_sub_decode_varint_slice_ok sm_sub_decode_varint_slow_ok
  sm_sub_int32_merge_ok sm_sub_skip_field_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e (
  OptVecU8CapOwn RustVecU8CapOwn optVecU8CapOwn_to_own pack_rustVecU8CapOwn
  prostBytesMergeDeserSubStack
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e5 (
  prostBytesMergeVecDeserSpec prost_bytes_merge_vec_deser_atom_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4f (
  Deser4State decode_varint_slice_deser_ok decode_varint_slow_deser_ok
  deserGuardHeap_err deserGuardHeap_ok mergeBytes_some_len_add
  prost_int32_merge_deser_ok prost_skip_field_deser_ok
)

/-! ## 1. Shared `VecTailOwn` & Unpack/Repack Primitives -/

/-- Tail ownership of `RustVecU8Own` / `RustVecU8CapOwn` once `ptsToU64 slot .full (ofNat cap)` is exposed. -/
@[expose] def VecTailOwn (block : BitVec 64 → Nat → SepProp)
    (slot : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 (slot + 8#64) .full bufPtr ∗
    ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full bs ∗
       (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block bufPtr cap))

private theorem optVecU8_none_unpack_aux (block : BitVec 64 → Nat → SepProp) (slot : BitVec 64) :
    OptVecU8Own block slot .full none ⊢
      ∃ₛ t1 : List (BitVec 8), ∃ₛ t2 : List (BitVec 8),
        ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ t1.length = 8 ∧ t2.length = 8⌝ ∗
        ptsToU64 slot .full vecNoneNicheWord ∗
        ptsTo (slot + 8#64) .full t1 ∗
        ptsTo (slot + 16#64) .full t2 := by
  unfold OptVecU8Own
  refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨hbnd, hlen⟩ => ?_
  have ht1 : (tail.take 8).length = 8 := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have ht2 : (tail.drop 8).length = 8 := by rw [List.length_drop]; omega
  have hsplit : ptsTo (slot + 8#64) .full tail =
      (ptsTo (slot + 8#64) .full (tail.take 8) ∗ ptsTo (slot + 16#64) .full (tail.drop 8)) := by
    have hcat := (List.take_append_drop 8 tail).symm
    conv => lhs; rw [hcat]
    rw [ptsTo_append (by rw [ht1, ht2]; decide), ht1,
      show slot + 8#64 + 8#64 = slot + 16#64 by bv_omega]
  rw [hsplit]
  let body : List (BitVec 8) → List (BitVec 8) → SepProp := fun a b =>
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ a.length = 8 ∧ b.length = 8⌝ ∗
    ptsToU64 slot .full vecNoneNicheWord ∗
    ptsTo (slot + 8#64) .full a ∗ ptsTo (slot + 16#64) .full b
  refine Entails.trans ?_
    (Entails.trans (sepExists_intro (body (tail.take 8)) (tail.drop 8))
      (sepExists_intro (fun a => sepExists (body a)) (tail.take 8)))
  dsimp only [body]
  exact pure_sepConj_intro_left ⟨hbnd, ht1, ht2⟩ (by sep_frame)

private theorem rustVecU8_zero_init_aux (block : BitVec 64 → Nat → SepProp) {slot : BitVec 64}
    (hbnd : slot.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo slot .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (slot + 16#64) .full (leBytes64 0#64)) ⊢
      RustVecU8Own block slot .full [] := by
  rw [ptsToU64_pair_eq]; unfold RustVecU8Own
  let body : Nat → BitVec 64 → SepProp := fun cap bufPtr =>
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (slot + 8#64) .full bufPtr ∗
    ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full [] ∗
       (if (.full : Dfrac) = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
            (cap - ([] : List (BitVec 8)).length) ∗
          block bufPtr cap
        else emp))
  refine Entails.trans ?_
    (Entails.trans (sepExists_intro (body 0) 1#64)
      (sepExists_intro (fun c => sepExists (body c)) 0))
  dsimp only [body, List.length_nil]; simp only [↓reduceIte, sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbnd, by decide, by decide, by decide, by decide⟩
    (by dsimp [ptsToU64]; sep_frame)

private theorem rustVecU8_unpack_aux (block : BitVec 64 → Nat → SepProp)
    (slot : BitVec 64) (bs : List (BitVec 8)) :
    OptVecU8Own block slot .full (some bs) ⊢
      ∃ₛ cap : Nat,
        ⌜cap < 2 ^ 63 ∧ True⌝ ∗
        ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗
        VecTailOwn block slot cap bs := by
  unfold OptVecU8Own RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => ?_
  simp only [↓reduceIte]
  refine pure_sepConj_elim_left fun hbnd => ?_
  let outBody : Nat → SepProp := fun c =>
    ⌜c < 2 ^ 63 ∧ True⌝ ∗ ptsToU64 slot .full (BitVec.ofNat 64 c) ∗ VecTailOwn block slot c bs
  refine Entails.trans ?_ (sepExists_intro outBody cap)
  dsimp only [outBody]; refine pure_sepConj_intro_left ⟨hbnd.2.2.1, trivial⟩ ?_
  let tailBody : BitVec 64 → SepProp := fun bp =>
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bp ≠ 0#64 ∧ bp.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 (slot + 8#64) .full bp ∗
    ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bp .full bs ∗
       (ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block bp cap))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro tailBody bufPtr))
  dsimp only [tailBody]
  exact sepConj_mono_right _ (pure_sepConj_intro_left hbnd Entails.rfl)

private theorem rustVecU8_repack_aux (block : BitVec 64 → Nat → SepProp)
    (slot : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    (ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗ VecTailOwn block slot cap bs) ⊢
      RustVecU8Own block slot .full bs := by
  unfold VecTailOwn RustVecU8Own
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun bufPtr => ?_
  rw [← sepConj_assoc]
  have hp : (ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗
      ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝) =
      (⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
       ptsToU64 slot .full (BitVec.ofNat 64 cap)) := by sep_perm
  rw [hp, sepConj_assoc]
  refine pure_sepConj_elim_left fun hbnd => ?_
  let body : Nat → BitVec 64 → SepProp := fun c bp =>
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧
      bp ≠ 0#64 ∧ bp.toNat + c ≤ 2 ^ 64⌝ ∗
    ptsToU64 slot .full (BitVec.ofNat 64 c) ∗
    ptsToU64 (slot + 8#64) .full bp ∗
    ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if c = 0 then emp
     else ptsTo bp .full bs ∗
       (if (.full : Dfrac) = .full then
          ptsToUninit (bp + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block bp c
        else emp))
  refine Entails.trans ?_
    (Entails.trans (sepExists_intro (body cap) bufPtr)
      (sepExists_intro (fun c => sepExists (body c)) cap))
  dsimp only [body]; simp only [↓reduceIte]
  exact pure_sepConj_intro_left hbnd (by sep_frame)

private theorem rustVecU8Cap_zero_init_aux (block : BitVec 64 → Nat → SepProp)
    {slot : BitVec 64} (hslot : slot.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo slot .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (slot + 16#64) .full (leBytes64 0#64)) ⊢
      RustVecU8CapOwn block slot .full 0 [] := by
  have hp := ptsToU64_pair_eq slot 0#64 1#64
  have h := pack_rustVecU8CapOwn block slot 1#64 0 [] hslot
    (Nat.le_refl 0) (by decide) (by decide) (by decide)
  simp only [↓reduceIte, List.length_nil] at h
  exact Entails.trans (sepConj_mono_left _ (Entails.of_eq hp))
    (by dsimp [ptsToU64] at h ⊢; sep_rw [h]; sep_frame)

private theorem rustVecU8Cap_unpack_aux (block : BitVec 64 → Nat → SepProp)
    (slot : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    OptVecU8CapOwn block slot .full cap (some bs) ⊢
      ∃ₛ c : Nat,
        ⌜c < 2 ^ 63 ∧ c = cap⌝ ∗
        ptsToU64 slot .full (BitVec.ofNat 64 c) ∗
        VecTailOwn block slot c bs := by
  unfold OptVecU8CapOwn RustVecU8CapOwn
  refine sepExists_elim fun bufPtr => ?_
  simp only [↓reduceIte]
  refine pure_sepConj_elim_left fun hbnd => ?_
  let outBody : Nat → SepProp := fun c =>
    ⌜c < 2 ^ 63 ∧ c = cap⌝ ∗ ptsToU64 slot .full (BitVec.ofNat 64 c) ∗ VecTailOwn block slot c bs
  refine Entails.trans ?_ (sepExists_intro outBody cap)
  dsimp only [outBody]; refine pure_sepConj_intro_left ⟨hbnd.2.2.1, rfl⟩ ?_
  let tailBody : BitVec 64 → SepProp := fun bp =>
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bp ≠ 0#64 ∧ bp.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 (slot + 8#64) .full bp ∗
    ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bp .full bs ∗
       (ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block bp cap))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro tailBody bufPtr))
  dsimp only [tailBody]
  exact sepConj_mono_right _ (pure_sepConj_intro_left hbnd Entails.rfl)

private theorem rustVecU8Cap_repack_aux (block : BitVec 64 → Nat → SepProp)
    (slot : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    (ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗ VecTailOwn block slot cap bs) ⊢
      RustVecU8CapOwn block slot .full cap bs := by
  unfold VecTailOwn RustVecU8CapOwn
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun bufPtr => ?_
  rw [← sepConj_assoc]
  have hp : (ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗
      ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝) =
      (⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
       ptsToU64 slot .full (BitVec.ofNat 64 cap)) := by sep_perm
  rw [hp, sepConj_assoc]
  refine pure_sepConj_elim_left fun hbnd => ?_
  let body : BitVec 64 → SepProp := fun bp =>
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bp ≠ 0#64 ∧ bp.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (slot + 8#64) .full bp ∗
    ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bp .full bs ∗
       (if (.full : Dfrac) = .full then
          ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bp cap
        else emp))
  refine Entails.trans ?_ (sepExists_intro body bufPtr)
  dsimp only [body]; simp only [↓reduceIte]
  exact pure_sepConj_intro_left hbnd (by sep_frame)

/-! ## 2. `ProtoDeser4StateOps`, Unified Sub-Slice `AbiSpec`s, & `ProtoDeser4LoopIface` -/

/-- State and slot predicates for a 4-`Vec<u8>` protobuf decode loop. -/
structure ProtoDeser4StateOps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) where
  State : Type
  Inv : State → Nat → Prop
  LoopHeap : State → SepProp
  OptVecSlot : Fin 4 → State → BitVec 64 → Option (List (BitVec 8)) → SepProp
  VecSlot : Fin 4 → State → BitVec 64 → List (BitVec 8) → SepProp
  capEq : Fin 4 → State → Nat → Prop

@[expose] def deserSubDecodeVarintSliceSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (ops : ProtoDeser4StateOps m)
    (subStack errPhysOut errSlotsOut : Nat) (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (s : ops.State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0 = sretPtr ∧ rb.x1 = curPtr ∧ rb.x2 = BitVec.ofNat 64 cur.length ∧
      (∃ hne : cur ≠ [], 11 ≤ cur.length ∨ (cur.getLast hne).getLsbD 7 = false) ∧
      cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length < 2 ^ 32 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      ops.Inv s cur.length⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo dataPtr dq bs ∗ ops.LoopHeap s
  post := fun _ _ =>
    match decodeVarint cur with
    | some (val, cur') =>
      ptsToU64 sretPtr .full 0#64 ∗
      ptsToU64 (sretPtr + 8#64) .full val ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (cur.length - cur'.length)) ∗
      ptsTo dataPtr dq bs ∗ ops.LoopHeap s
    | none =>
      ∃ₛ boxPtr : BitVec 64, ∃ₛ pad8 : List (BitVec 8), ∃ₛ pa sa : Nat,
        ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa⌝ ∗
        ptsToU64 sretPtr .full 1#64 ∗
        ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
        ptsTo (sretPtr + 16#64) .full pad8 ∗
        ProstDecodeErr0Own m.Block boxPtr ∗
        ptsTo dataPtr dq bs ∗ m.Heap pa sa

#derive_abi_frames deserSubDecodeVarintSliceSpec

@[expose] def deserSubDecodeVarintSlowSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (ops : ProtoDeser4StateOps m)
    (subStack errPhysOut errSlotsOut : Nat) (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (s : ops.State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0 = bufPtrPtr ∧ 1 ≤ cur.length ∧ cur.length ≤ bs.length ∧
      cur = bs.drop (bs.length - cur.length) ∧
      bs.length < 2 ^ 32 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      ops.Inv s cur.length⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ ops.LoopHeap s
  post := fun _ rb' =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    match decodeVarint cur with
    | some (val, cur') =>
      ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val ∧
        cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ ops.LoopHeap s
    | none =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 1#64 ∧ rb'.x1 ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 cur.length))
          (cur.length - min 10 cur.length) ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErr0Own m.Block rb'.x1 ∗ m.Heap pa sa

#derive_abi_frames deserSubDecodeVarintSlowSpec

@[expose] def deserSubSkipFieldSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (ops : ProtoDeser4StateOps m)
    (subStack errPhysOut errSlotsOut : Nat) (wt : WireType) (tag : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs rest : List (BitVec 8)) (curLen : Nat) (s : ops.State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      rb.x2 = bufPtrPtr ∧ rb.x3.truncate 32 = BitVec.ofNat 32 recursionLimit ∧
      tag < 2 ^ 29 ∧ rest.length < curLen ∧ rest.length ≤ bs.length ∧
      rest = bs.drop (bs.length - rest.length) ∧
      bs.length < 2 ^ 32 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      ops.Inv s curLen⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr rest ∗
    ptsTo dataPtr dq bs ∗ ops.LoopHeap s
  post := fun _ rb' =>
    match skipField (2 * rest.length + 2) recursionLimit tag wt rest with
    | some nextBs =>
      ⌜rb'.x0 = 0#64 ∧ nextBs.length ≤ bs.length ∧
        nextBs = bs.drop (bs.length - nextBs.length)⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
      ptsTo dataPtr dq bs ∗ ops.LoopHeap s
    | none =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x0 ∗ m.Heap pa sa

#derive_abi_frames deserSubSkipFieldSpec

@[expose] def deserSubInt32MergeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (ops : ProtoDeser4StateOps m)
    (subStack errPhysOut errSlotsOut : Nat) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldVal : BitVec 32) (bs rest : List (BitVec 8)) (curLen : Nat) (s : ops.State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = valPtr ∧ rb.x2 = bufPtrPtr ∧
      valPtr.toNat + 4 ≤ 2 ^ 64 ∧ rest.length < curLen ∧ rest.length ≤ bs.length ∧
      rest = bs.drop (bs.length - rest.length) ∧
      bs.length < 2 ^ 32 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      ops.Inv s curLen⌝ ∗
    ptsToU32 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr rest ∗
    ptsTo dataPtr dq bs ∗ ops.LoopHeap s
  post := fun _ rb' =>
    match mergeUint32 wt rest with
    | some (v, nextBs) =>
      ⌜rb'.x0 = 0#64 ∧ nextBs.length ≤ bs.length ∧
        nextBs = bs.drop (bs.length - nextBs.length)⌝ ∗
      ptsToU32 valPtr .full v ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
      ptsTo dataPtr dq bs ∗ ops.LoopHeap s
    | none =>
      ∃ₛ pa sa : Nat,
        ⌜mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
          errPhysOut ≤ pa - mallocPhysCost 128 ∧ errSlotsOut ≤ sa - mallocSlotsCost 128⌝ ∗
        ptsToU32 valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErr0Own m.Block rb'.x0 ∗ m.Heap pa sa

#derive_abi_frames deserSubInt32MergeSpec

@[expose] def deserSubBytesMergeVecSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (ops : ProtoDeser4StateOps m)
    (bsLen subStack errPhysOut errSlotsOut : Nat) (idx : Fin 4) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldBs bs rest : List (BitVec 8)) (curLen : Nat) (s : ops.State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      rest.length < curLen ∧ rest.length ≤ bs.length ∧
      rest = bs.drop (bs.length - rest.length) ∧
      bs.length ≤ bsLen ∧ bsLen < 2 ^ 32 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      ops.Inv s curLen⌝ ∗
    ops.VecSlot idx s vecPtr oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr rest ∗
    ptsTo dataPtr dq bs ∗ ops.LoopHeap s
  post := fun _ rb' =>
    match mergeBytes wt rest with
    | some (valBs, nextBs) =>
      ∃ₛ s' : ops.State,
        ⌜rb'.x0 = 0#64 ∧ ops.Inv s' nextBs.length ∧
          (∀ j : Fin 4, j ≠ idx → ∀ sl o, ops.OptVecSlot j s sl o = ops.OptVecSlot j s' sl o) ∧
          nextBs.length ≤ bs.length ∧ nextBs = bs.drop (bs.length - nextBs.length)⌝ ∗
        ops.VecSlot idx s' vecPtr valBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
        ptsTo dataPtr dq bs ∗ ops.LoopHeap s'
    | none =>
      ∃ₛ pa' sa' : Nat,
        ⌜mallocPhysCost 128 ≤ pa' ∧ mallocSlotsCost 128 ≤ sa' ∧
          errPhysOut ≤ pa' - mallocPhysCost 128 ∧ errSlotsOut ≤ sa' - mallocSlotsCost 128⌝ ∗
        RustVecU8Own m.Block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErr0Own m.Block rb'.x0 ∗ m.Heap pa' sa'

#derive_abi_frames deserSubBytesMergeVecSpec

/-- Unified interface for 4-`Vec<u8>` protobuf deserialization loops (`P035` and `P028`). -/
structure ProtoDeser4LoopIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (bsLen subStack okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat) where
  ops : ProtoDeser4StateOps m
  inv_shrink : ∀ {s rem1 rem2}, ops.Inv s rem1 → rem2 ≤ rem1 → ops.Inv s rem2
  optVecSlot_to_own : ∀ idx s slot opt,
    ops.OptVecSlot idx s slot opt ⊢ OptVecU8Own m.Block slot .full opt
  vecSlot_to_opt_some : ∀ idx s slot bs,
    ops.VecSlot idx s slot bs ⊢ ops.OptVecSlot idx s slot (some bs)
  optVecSlot_none_unpack : ∀ idx s slot,
    ops.OptVecSlot idx s slot none ⊢
      ∃ₛ t1 : List (BitVec 8), ∃ₛ t2 : List (BitVec 8),
        ⌜ops.capEq idx s 0 ∧ slot.toNat + 24 ≤ 2 ^ 64 ∧ t1.length = 8 ∧ t2.length = 8⌝ ∗
        ptsToU64 slot .full vecNoneNicheWord ∗
        ptsTo (slot + 8#64) .full t1 ∗
        ptsTo (slot + 16#64) .full t2
  vecSlot_zero_init : ∀ idx s slot,
    ops.capEq idx s 0 → slot.toNat + 24 ≤ 2 ^ 64 →
    (ptsTo slot .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (slot + 16#64) .full (leBytes64 0#64)) ⊢
      ops.VecSlot idx s slot []
  optVecSlot_some_unpack : ∀ idx s slot bs,
    ops.OptVecSlot idx s slot (some bs) ⊢
      ∃ₛ cap : Nat,
        ⌜cap < 2 ^ 63 ∧ ops.capEq idx s cap⌝ ∗
        ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗
        VecTailOwn m.Block slot cap bs
  vecSlot_repack : ∀ idx s slot cap bs,
    ops.capEq idx s cap →
    (ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗ VecTailOwn m.Block slot cap bs) ⊢
      ops.VecSlot idx s slot bs
  exit_ok : ∀ {s}, ops.Inv s 0 →
    ops.LoopHeap s ⊢ ∃ₛ pa sa : Nat, ⌜okPhysOut ≤ pa ∧ okSlotsOut ≤ sa⌝ ∗ m.Heap pa sa
  exit_err_from : ∀ {s rem}, 1 ≤ rem → ops.Inv s rem →
    ops.LoopHeap s ⊢
      ∃ₛ pa sa : Nat,
        ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa ∧
          errPhysOut ≤ pa - mallocPhysCost 72 ∧ errSlotsOut ≤ sa - mallocSlotsCost 72⌝ ∗
        m.Heap pa sa
  decode_varint_slice_ok : ∀ sretPtr dataPtr dq bs cur s,
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (deserSubDecodeVarintSliceSpec ops subStack errPhysOut errSlotsOut sretPtr dataPtr dq bs cur s)
  decode_varint_slow_ok : ∀ bufPtrPtr slicePtr dataPtr dq bs cur s,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (deserSubDecodeVarintSlowSpec ops subStack errPhysOut errSlotsOut bufPtrPtr slicePtr dataPtr dq bs cur s)
  skip_field_ok : ∀ wt tag bufPtrPtr slicePtr dataPtr dq bs rest curLen s,
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (deserSubSkipFieldSpec ops subStack errPhysOut errSlotsOut wt tag bufPtrPtr slicePtr dataPtr dq bs rest curLen s)
  int32_merge_ok : ∀ wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest curLen s,
    AbiCallOk onExit (pl.atomAddr prostInt32MergeAtom.id) ctx
      (deserSubInt32MergeSpec ops subStack errPhysOut errSlotsOut wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest curLen s)
  bytes_merge_vec_ok : ∀ idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen s,
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (deserSubBytesMergeVecSpec ops bsLen subStack errPhysOut errSlotsOut idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen s)

/-- `Prop`-valued law bundle for `ProtoDeser4LoopIface`, keeping proof terms unexposed while
exposing `ops` across module boundaries. -/
structure ProtoDeser4LoopLaws {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : ProtoDeser4StateOps m)
    (bsLen subStack okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat) : Prop where
  inv_shrink : ∀ {s rem1 rem2}, ops.Inv s rem1 → rem2 ≤ rem1 → ops.Inv s rem2
  optVecSlot_to_own : ∀ idx s slot opt,
    ops.OptVecSlot idx s slot opt ⊢ OptVecU8Own m.Block slot .full opt
  vecSlot_to_opt_some : ∀ idx s slot bs,
    ops.VecSlot idx s slot bs ⊢ ops.OptVecSlot idx s slot (some bs)
  optVecSlot_none_unpack : ∀ idx s slot,
    ops.OptVecSlot idx s slot none ⊢
      ∃ₛ t1 : List (BitVec 8), ∃ₛ t2 : List (BitVec 8),
        ⌜ops.capEq idx s 0 ∧ slot.toNat + 24 ≤ 2 ^ 64 ∧ t1.length = 8 ∧ t2.length = 8⌝ ∗
        ptsToU64 slot .full vecNoneNicheWord ∗
        ptsTo (slot + 8#64) .full t1 ∗
        ptsTo (slot + 16#64) .full t2
  vecSlot_zero_init : ∀ idx s slot,
    ops.capEq idx s 0 → slot.toNat + 24 ≤ 2 ^ 64 →
    (ptsTo slot .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (slot + 16#64) .full (leBytes64 0#64)) ⊢
      ops.VecSlot idx s slot []
  optVecSlot_some_unpack : ∀ idx s slot bs,
    ops.OptVecSlot idx s slot (some bs) ⊢
      ∃ₛ cap : Nat,
        ⌜cap < 2 ^ 63 ∧ ops.capEq idx s cap⌝ ∗
        ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗
        VecTailOwn m.Block slot cap bs
  vecSlot_repack : ∀ idx s slot cap bs,
    ops.capEq idx s cap →
    (ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗ VecTailOwn m.Block slot cap bs) ⊢
      ops.VecSlot idx s slot bs
  exit_ok : ∀ {s}, ops.Inv s 0 →
    ops.LoopHeap s ⊢ ∃ₛ pa sa : Nat, ⌜okPhysOut ≤ pa ∧ okSlotsOut ≤ sa⌝ ∗ m.Heap pa sa
  exit_err_from : ∀ {s rem}, 1 ≤ rem → ops.Inv s rem →
    ops.LoopHeap s ⊢
      ∃ₛ pa sa : Nat,
        ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa ∧
          errPhysOut ≤ pa - mallocPhysCost 72 ∧ errSlotsOut ≤ sa - mallocSlotsCost 72⌝ ∗
        m.Heap pa sa
  decode_varint_slice_ok : ∀ sretPtr dataPtr dq bs cur s,
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (deserSubDecodeVarintSliceSpec ops subStack errPhysOut errSlotsOut sretPtr dataPtr dq bs cur s)
  decode_varint_slow_ok : ∀ bufPtrPtr slicePtr dataPtr dq bs cur s,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (deserSubDecodeVarintSlowSpec ops subStack errPhysOut errSlotsOut bufPtrPtr slicePtr dataPtr dq bs cur s)
  skip_field_ok : ∀ wt tag bufPtrPtr slicePtr dataPtr dq bs rest curLen s,
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (deserSubSkipFieldSpec ops subStack errPhysOut errSlotsOut wt tag bufPtrPtr slicePtr dataPtr dq bs rest curLen s)
  int32_merge_ok : ∀ wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest curLen s,
    AbiCallOk onExit (pl.atomAddr prostInt32MergeAtom.id) ctx
      (deserSubInt32MergeSpec ops subStack errPhysOut errSlotsOut wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest curLen s)
  bytes_merge_vec_ok : ∀ idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen s,
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (deserSubBytesMergeVecSpec ops bsLen subStack errPhysOut errSlotsOut idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen s)

@[expose] def ProtoDeser4LoopLaws.toIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {ops : ProtoDeser4StateOps m} {bsLen subStack okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat}
    (h : ProtoDeser4LoopLaws ctx m ops bsLen subStack okPhysOut okSlotsOut errPhysOut errSlotsOut) :
    ProtoDeser4LoopIface ctx m bsLen subStack okPhysOut okSlotsOut errPhysOut errSlotsOut where
  ops := ops
  inv_shrink := h.inv_shrink
  optVecSlot_to_own := h.optVecSlot_to_own
  vecSlot_to_opt_some := h.vecSlot_to_opt_some
  optVecSlot_none_unpack := h.optVecSlot_none_unpack
  vecSlot_zero_init := h.vecSlot_zero_init
  optVecSlot_some_unpack := h.optVecSlot_some_unpack
  vecSlot_repack := h.vecSlot_repack
  exit_ok := h.exit_ok
  exit_err_from := h.exit_err_from
  decode_varint_slice_ok := h.decode_varint_slice_ok
  decode_varint_slow_ok := h.decode_varint_slow_ok
  skip_field_ok := h.skip_field_ok
  int32_merge_ok := h.int32_merge_ok
  bytes_merge_vec_ok := h.bytes_merge_vec_ok

/-! ## 3. Shared `Reaches` Extraction Combinators over `ProtoDeser4LoopIface` -/

private theorem reaches_exists_left {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (body : α → SepProp) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ sepExists body ∗ F)
    (hk : ∀ x, Reaches onExit pc (body x ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left hk

private theorem reaches_pure_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (Q : Prop) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ⌜Q⌝ ∗ F)
    (hk : Q → Reaches onExit pc F post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hextract (Reaches.pure_left hk)

theorem reaches_optVecSlot_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack okP okS errP errS)
    {pc : BitVec 64} {P F : SepProp} (idx : Fin 4) (s : L.ops.State) (slot : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hextract : P ⊢ L.ops.OptVecSlot idx s slot none ∗ F)
    (hk : ∀ t1 t2 : List (BitVec 8), L.ops.capEq idx s 0 → slot.toNat + 24 ≤ 2 ^ 64 →
      t1.length = 8 → t2.length = 8 →
      Reaches onExit pc (ptsToU64 slot .full vecNoneNicheWord ∗
        ptsTo (slot + 8#64) .full t1 ∗ ptsTo (slot + 16#64) .full t2 ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hextract (sepConj_mono_left F (L.optVecSlot_none_unpack idx s slot))) ?_
  refine reaches_exists_left (fun t1 => ∃ₛ t2,
    ⌜L.ops.capEq idx s 0 ∧ slot.toNat + 24 ≤ 2 ^ 64 ∧ t1.length = 8 ∧ t2.length = 8⌝ ∗
    ptsToU64 slot .full vecNoneNicheWord ∗
    ptsTo (slot + 8#64) .full t1 ∗ ptsTo (slot + 16#64) .full t2)
    (by sep_frame; exact Entails.rfl) fun t1 => ?_
  refine reaches_exists_left (fun t2 =>
    ⌜L.ops.capEq idx s 0 ∧ slot.toNat + 24 ≤ 2 ^ 64 ∧ t1.length = 8 ∧ t2.length = 8⌝ ∗
    ptsToU64 slot .full vecNoneNicheWord ∗
    ptsTo (slot + 8#64) .full t1 ∗ ptsTo (slot + 16#64) .full t2)
    (by sep_frame; exact Entails.rfl) fun t2 => ?_
  exact reaches_pure_left
    (L.ops.capEq idx s 0 ∧ slot.toNat + 24 ≤ 2 ^ 64 ∧ t1.length = 8 ∧ t2.length = 8)
    (by sep_frame; exact Entails.rfl) fun ⟨hc0, hb, h1, h2⟩ =>
      Reaches.mono_pre (by sep_frame) (hk t1 t2 hc0 hb h1 h2)

theorem reaches_optVecSlot_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack okP okS errP errS)
    {pc : BitVec 64} {P F : SepProp} (idx : Fin 4) (s : L.ops.State) (slot : BitVec 64)
    (bs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ L.ops.OptVecSlot idx s slot (some bs) ∗ F)
    (hk : ∀ cap : Nat, cap < 2 ^ 63 → L.ops.capEq idx s cap →
      Reaches onExit pc (ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗
        VecTailOwn m.Block slot cap bs ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hextract (sepConj_mono_left F (L.optVecSlot_some_unpack idx s slot bs))) ?_
  refine reaches_exists_left (fun cap =>
    ⌜cap < 2 ^ 63 ∧ L.ops.capEq idx s cap⌝ ∗
    ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗ VecTailOwn m.Block slot cap bs)
    (by sep_frame; exact Entails.rfl) fun cap => ?_
  exact reaches_pure_left (cap < 2 ^ 63 ∧ L.ops.capEq idx s cap)
    (by sep_frame; exact Entails.rfl) fun ⟨h63, hceq⟩ =>
      Reaches.mono_pre (by sep_frame) (hk cap h63 hceq)

theorem reaches_deser_exit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack okP okS errP errS)
    {pc : BitVec 64} {P F : SepProp} {s : L.ops.State} (hinv : L.ops.Inv s 0)
    {post : BitVec 64 → SepProp}
    (hextract : P ⊢ L.ops.LoopHeap s ∗ F)
    (hk : ∀ pa sa : Nat, okP ≤ pa → okS ≤ sa →
      Reaches onExit pc (m.Heap pa sa ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hextract (sepConj_mono_left F (L.exit_ok hinv))) ?_
  refine reaches_exists_left (fun pa : Nat => ∃ₛ sa : Nat, ⌜okP ≤ pa ∧ okS ≤ sa⌝ ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl) fun pa => ?_
  refine reaches_exists_left (fun sa : Nat => ⌜okP ≤ pa ∧ okS ≤ sa⌝ ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl) fun sa => ?_
  exact reaches_pure_left (okP ≤ pa ∧ okS ≤ sa) (by sep_frame; exact Entails.rfl)
    fun ⟨hp, hs⟩ => Reaches.mono_pre (by sep_frame) (hk pa sa hp hs)

theorem reaches_deser_exit_err_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack okP okS errP errS)
    {pc : BitVec 64} {P F : SepProp} {s : L.ops.State} {rem : Nat}
    (h1 : 1 ≤ rem) (hinv : L.ops.Inv s rem) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ L.ops.LoopHeap s ∗ F)
    (hk : ∀ pa sa : Nat, mallocPhysCost 72 ≤ pa → mallocSlotsCost 72 ≤ sa →
      errP ≤ pa - mallocPhysCost 72 → errS ≤ sa - mallocSlotsCost 72 →
      Reaches onExit pc (m.Heap pa sa ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hextract (sepConj_mono_left F (L.exit_err_from h1 hinv))) ?_
  refine reaches_exists_left (fun pa : Nat => ∃ₛ sa : Nat,
    ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa ∧
      errP ≤ pa - mallocPhysCost 72 ∧ errS ≤ sa - mallocSlotsCost 72⌝ ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl) fun pa => ?_
  refine reaches_exists_left (fun sa : Nat =>
    ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa ∧
      errP ≤ pa - mallocPhysCost 72 ∧ errS ≤ sa - mallocSlotsCost 72⌝ ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl) fun sa => ?_
  exact reaches_pure_left
    (mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa ∧
      errP ≤ pa - mallocPhysCost 72 ∧ errS ≤ sa - mallocSlotsCost 72)
    (by sep_frame; exact Entails.rfl)
    fun ⟨hp72, hs72, hp, hs⟩ => Reaches.mono_pre (by sep_frame) (hk pa sa hp72 hs72 hp hs)

theorem reaches_deser_bytes_merge_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack okP okS errP errS)
    {pc : BitVec 64} {P F : SepProp} (idx : Fin 4) (s : L.ops.State)
    (r0 slot bufPtrPtr slicePtr protoPtr : BitVec 64) (dq : Dfrac)
    (valBs protoBs nextBs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hextract : P ⊢
      (∃ₛ s' : L.ops.State,
        ⌜r0 = 0#64 ∧ L.ops.Inv s' nextBs.length ∧
          (∀ j : Fin 4, j ≠ idx → ∀ sl o, L.ops.OptVecSlot j s sl o = L.ops.OptVecSlot j s' sl o) ∧
          nextBs.length ≤ protoBs.length ∧ nextBs = protoBs.drop (protoBs.length - nextBs.length)⌝ ∗
        L.ops.VecSlot idx s' slot valBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
        ptsTo protoPtr dq protoBs ∗ L.ops.LoopHeap s') ∗ F)
    (hk : ∀ s' : L.ops.State, r0 = 0#64 → L.ops.Inv s' nextBs.length →
      (∀ j : Fin 4, j ≠ idx → ∀ sl o, L.ops.OptVecSlot j s sl o = L.ops.OptVecSlot j s' sl o) →
      nextBs.length ≤ protoBs.length → nextBs = protoBs.drop (protoBs.length - nextBs.length) →
      Reaches onExit pc
        (L.ops.VecSlot idx s' slot valBs ∗
         ProstBufCursorOwn bufPtrPtr slicePtr
           (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
         ptsTo protoPtr dq protoBs ∗ L.ops.LoopHeap s' ∗ F) post) :
    Reaches onExit pc P post := by
  refine reaches_exists_left (fun s' : L.ops.State =>
    ⌜r0 = 0#64 ∧ L.ops.Inv s' nextBs.length ∧
      (∀ j : Fin 4, j ≠ idx → ∀ sl o, L.ops.OptVecSlot j s sl o = L.ops.OptVecSlot j s' sl o) ∧
      nextBs.length ≤ protoBs.length ∧ nextBs = protoBs.drop (protoBs.length - nextBs.length)⌝ ∗
    L.ops.VecSlot idx s' slot valBs ∗
    ProstBufCursorOwn bufPtrPtr slicePtr
      (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
    ptsTo protoPtr dq protoBs ∗ L.ops.LoopHeap s') hextract fun s' => ?_
  exact reaches_pure_left
    (r0 = 0#64 ∧ L.ops.Inv s' nextBs.length ∧
      (∀ j : Fin 4, j ≠ idx → ∀ sl o, L.ops.OptVecSlot j s sl o = L.ops.OptVecSlot j s' sl o) ∧
      nextBs.length ≤ protoBs.length ∧ nextBs = protoBs.drop (protoBs.length - nextBs.length))
    (by sep_frame; exact Entails.rfl)
    fun ⟨hr0, hinv', hoth, hl, hd⟩ =>
      Reaches.mono_pre (by sep_frame) (hk s' hr0 hinv' hoth hl hd)

theorem reaches_deser_bytes_merge_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {pc : BitVec 64} {P F : SepProp}
    (r0 slot bufPtrPtr slicePtr protoPtr : BitVec 64) (dq : Dfrac)
    (errP errS : Nat) (oldBs protoBs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hextract : P ⊢
      (∃ₛ pa' : Nat, ∃ₛ sa' : Nat,
        ⌜mallocPhysCost 128 ≤ pa' ∧ mallocSlotsCost 128 ≤ sa' ∧
          errP ≤ pa' - mallocPhysCost 128 ∧ errS ≤ sa' - mallocSlotsCost 128⌝ ∗
        RustVecU8Own m.Block slot .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo protoPtr dq protoBs ∗ ProstDecodeErr0Own m.Block r0 ∗ m.Heap pa' sa') ∗ F)
    (hk : ∀ pa' sa' : Nat, mallocPhysCost 128 ≤ pa' → mallocSlotsCost 128 ≤ sa' →
      errP ≤ pa' - mallocPhysCost 128 → errS ≤ sa' - mallocSlotsCost 128 → r0 ≠ 0#64 →
      Reaches onExit pc
        (ProstDecodeErr0Own m.Block r0 ∗ RustVecU8Own m.Block slot .full oldBs ∗
         ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
         ptsTo protoPtr dq protoBs ∗ m.Heap pa' sa' ∗ F) post) :
    Reaches onExit pc P post := by
  refine reaches_exists_left (fun pa' : Nat => ∃ₛ sa' : Nat,
    ⌜mallocPhysCost 128 ≤ pa' ∧ mallocSlotsCost 128 ≤ sa' ∧
      errP ≤ pa' - mallocPhysCost 128 ∧ errS ≤ sa' - mallocSlotsCost 128⌝ ∗
    RustVecU8Own m.Block slot .full oldBs ∗
    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
    ptsTo protoPtr dq protoBs ∗ ProstDecodeErr0Own m.Block r0 ∗ m.Heap pa' sa') hextract fun pa' => ?_
  refine reaches_exists_left (fun sa' : Nat =>
    ⌜mallocPhysCost 128 ≤ pa' ∧ mallocSlotsCost 128 ≤ sa' ∧
      errP ≤ pa' - mallocPhysCost 128 ∧ errS ≤ sa' - mallocSlotsCost 128⌝ ∗
    RustVecU8Own m.Block slot .full oldBs ∗
    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
    ptsTo protoPtr dq protoBs ∗ ProstDecodeErr0Own m.Block r0 ∗ m.Heap pa' sa')
    (by sep_frame; exact Entails.rfl) fun sa' => ?_
  refine reaches_pure_left
    (mallocPhysCost 128 ≤ pa' ∧ mallocSlotsCost 128 ≤ sa' ∧
      errP ≤ pa' - mallocPhysCost 128 ∧ errS ≤ sa' - mallocSlotsCost 128)
    (by sep_frame; exact Entails.rfl) fun ⟨hp128, hs128, hp, hs⟩ => ?_
  refine Reaches.mono_pre
    (Entails.trans (by sep_frame; exact Entails.rfl)
      (sepConj_mono_left _ (prostDecodeErr0Own_peek_nz m.Block r0))) ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left fun hnz =>
    Reaches.mono_pre (by sep_frame) (hk pa' sa' hp128 hs128 hp hs hnz)

/-! ## 4. Standard Worst-Case Constructor (`ProtoDeser4LoopIface.ofStandard`) -/

private theorem std_subStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    80 + 32 + m.mallocStackNeed ≤ smSubStackNeed m ∧
    96 + m.mallocStackNeed ≤ smSubStackNeed m ∧
    192 + m.mallocStackNeed ≤ smSubStackNeed m ∧
    224 + prostBytesMergeSubStack m ≤ smSubStackNeed m ∧
    96 * (recursionLimit + 1) + 192 + m.mallocStackNeed ≤ smSubStackNeed m := by
  unfold smSubStackNeed prostBytesMergeSubStack recursionLimit
  have hm1 : Nat.max (32 + m.mallocStackNeed) (64 + m.reallocStackNeed) ≤
      64 + m.mallocStackNeed + m.reallocStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max m.reallocStackNeed m.freeStackNeed ≤
      m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm3 : Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed) ≤
      m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm4 : Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤
      64 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, hm3.trans (by omega)⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem std_step_budget_bounds (bsLen : Nat) :
    mallocPhysCost 72 + mallocPhysCost 128 ≤ smStepPhys bsLen ∧
    mallocSlotsCost 72 + mallocSlotsCost 128 ≤ smStepSlots := by
  unfold smStepPhys smStepSlots; exact ⟨by omega, by omega⟩

private theorem abi_conseq_framed {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {rb : MachineRegs} {cap : Nat}
    {Pre' : SepProp} {Post' : MachineRegs → SepProp} (pref : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hle : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hpre : Pre' ⊢ spec.pre rb ∗ pref)
    (hpost : ∀ rb', spec.post rb rb' ∗ pref ⊢ Post' rb') :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ Pre')
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ Post' rb') :=
  Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb')))))
    (AbiCallOk.frame pref hok rb cap hsp hle)

@[expose] def standardDeser4Ops {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bsLen physOut slotsOut : Nat) : ProtoDeser4StateOps m where
  State := Nat × Nat
  Inv := fun s rem => rem * smStepPhys bsLen + physOut ≤ s.1 ∧ rem * smStepSlots + slotsOut ≤ s.2
  LoopHeap := fun s => m.Heap s.1 s.2
  OptVecSlot := fun _ _ slot opt => OptVecU8Own m.Block slot .full opt
  VecSlot := fun _ _ slot bs => RustVecU8Own m.Block slot .full bs
  capEq := fun _ _ _ => True

/-- Standard worst-case laws for `ProtoDeser4LoopIface.ofStandard` (in `Prop`). -/
theorem ProtoDeser4LoopIface.ofStandard_laws {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (bsLen subStack physOut slotsOut : Nat)
    (hsub : smSubStackNeed m ≤ subStack)
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (hslow : DecodeVarintSlowOk ctx m) :
    ProtoDeser4LoopLaws ctx m (standardDeser4Ops m bsLen physOut slotsOut)
      bsLen subStack physOut slotsOut physOut slotsOut := {
  inv_shrink := by
    intro s rem1 rem2 ⟨hpa, hsa⟩ hle
    have h1 : rem2 * smStepPhys bsLen ≤ rem1 * smStepPhys bsLen := Nat.mul_le_mul_right _ hle
    have h2 : rem2 * smStepSlots ≤ rem1 * smStepSlots := Nat.mul_le_mul_right _ hle
    exact ⟨by omega, by omega⟩
  optVecSlot_to_own := fun _ _ _ _ => Entails.rfl
  vecSlot_to_opt_some := fun _ _ _ _ => Entails.rfl
  optVecSlot_none_unpack := fun _ _ slot => by
    refine Entails.trans (optVecU8_none_unpack_aux m.Block slot) ?_
    refine sepExists_mono fun t1 => sepExists_mono fun t2 => ?_
    exact pure_sepConj_elim_left fun ⟨hb, h1, h2⟩ =>
      pure_sepConj_intro_left ⟨trivial, hb, h1, h2⟩ Entails.rfl
  vecSlot_zero_init := fun _ _ _ _ hb => rustVecU8_zero_init_aux m.Block hb
  optVecSlot_some_unpack := fun _ _ slot bs => rustVecU8_unpack_aux m.Block slot bs
  vecSlot_repack := fun _ _ slot cap bs _ => rustVecU8_repack_aux m.Block slot cap bs
  exit_ok := by
    intro s ⟨hpa, hsa⟩
    dsimp only [standardDeser4Ops] at hpa hsa ⊢
    let body : Nat → Nat → SepProp := fun pa sa => ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗ m.Heap pa sa
    refine Entails.trans ?_
      (Entails.trans (sepExists_intro (body s.1) s.2) (sepExists_intro (fun p => sepExists (body p)) s.1))
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
  exit_err_from := by
    intro s rem h1 ⟨hpa, hsa⟩
    have hsbud := std_step_budget_bounds bsLen
    have hmp : 1 * smStepPhys bsLen ≤ rem * smStepPhys bsLen := Nat.mul_le_mul_right _ h1
    have hms : 1 * smStepSlots ≤ rem * smStepSlots := Nat.mul_le_mul_right _ h1
    dsimp only [standardDeser4Ops] at hpa hsa ⊢
    let body : Nat → Nat → SepProp := fun pa sa =>
      ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa ∧
        physOut ≤ pa - mallocPhysCost 72 ∧ slotsOut ≤ sa - mallocSlotsCost 72⌝ ∗ m.Heap pa sa
    refine Entails.trans ?_
      (Entails.trans (sepExists_intro (body s.1) s.2) (sepExists_intro (fun p => sepExists (body p)) s.1))
    exact pure_sepConj_intro_left ⟨by omega, by omega, by omega, by omega⟩ Entails.rfl
  decode_varint_slice_ok := fun sretPtr dataPtr dq bs cur s => by
    have hstk := Nat.le_trans (std_subStack_bounds m).1 hsub
    have hsbud := std_step_budget_bounds bsLen
    intro rb cap hsp hle
    dsimp only [deserSubDecodeVarintSliceSpec, standardDeser4Ops] at hle ⊢
    refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hcond, hcur_le, hdrop, hbs32, hsret, hbnd, hpa, hsa⟩ => ?_
    have h1 : 1 ≤ cur.length := by rcases hcond with ⟨hne, _⟩; exact List.length_pos_of_ne_nil hne
    have hm1 : 1 * smStepPhys bsLen ≤ cur.length * smStepPhys bsLen := Nat.mul_le_mul_right _ h1
    have hm2 : 1 * smStepSlots ≤ cur.length * smStepSlots := Nat.mul_le_mul_right _ h1
    refine Reaches.conseq ?_ (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
      (sm_sub_decode_varint_slice_ok hprost sretPtr dataPtr dq bs cur s.1 s.2 rb cap hsp (Nat.le_trans hstk hle))
    · dsimp only [smSubDecodeVarintSliceSpec]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hcond, hcur_le, hdrop, hbs32, hsret, hbnd,
          by omega, by omega⟩ Entails.rfl)))
    · dsimp only [smSubDecodeVarintSliceSpec]
      cases decodeVarint cur with
      | some p => rcases p with ⟨_, _⟩; exact Entails.rfl
      | none =>
        refine sepExists_mono fun boxPtr => sepExists_mono fun pad8 => ?_
        refine pure_sepConj_elim_left fun ⟨hpad, hnz⟩ => ?_
        let body : Nat → Nat → SepProp := fun pa sa =>
          ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
          ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
          ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own m.Block boxPtr ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa
        refine Entails.trans ?_
          (Entails.trans (sepExists_intro (body (s.1 - mallocPhysCost 72)) (s.2 - mallocSlotsCost 72))
            (sepExists_intro (fun p => sepExists (body p)) (s.1 - mallocPhysCost 72)))
        exact pure_sepConj_intro_left ⟨hpad, hnz, by omega, by omega⟩ Entails.rfl
  decode_varint_slow_ok := fun bufPtrPtr slicePtr dataPtr dq bs cur s => by
    have hstk := Nat.le_trans (std_subStack_bounds m).2.1 hsub
    have hsbud := std_step_budget_bounds bsLen
    intro rb cap hsp hle
    dsimp only [deserSubDecodeVarintSlowSpec, standardDeser4Ops] at hle ⊢
    refine reaches_pre_pure fun ⟨hx0, h1, hcur_le, hdrop, hbs32, hbnd, hpa, hsa⟩ => ?_
    have hm1 : 1 * smStepPhys bsLen ≤ cur.length * smStepPhys bsLen := Nat.mul_le_mul_right _ h1
    have hm2 : 1 * smStepSlots ≤ cur.length * smStepSlots := Nat.mul_le_mul_right _ h1
    refine Reaches.conseq ?_ (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
      (sm_sub_decode_varint_slow_ok hslow bufPtrPtr slicePtr dataPtr dq bs cur s.1 s.2 rb cap hsp
        (Nat.le_trans hstk hle))
    · dsimp only [smSubDecodeVarintSlowSpec]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hcur_le, hdrop, hbs32, hbnd, by omega, by omega⟩ Entails.rfl)))
    · dsimp only [smSubDecodeVarintSlowSpec]
      cases decodeVarint cur with
      | some p => rcases p with ⟨_, _⟩; exact Entails.rfl
      | none =>
        refine pure_sepConj_elim_left fun ⟨hr0, hnz⟩ => ?_
        let body : Nat → Nat → SepProp := fun pa sa =>
          ⌜rb'.x0 = 1#64 ∧ rb'.x1 ≠ 0#64 ∧ physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          SliceRefOwn slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - cur.length) + BitVec.ofNat 64 (min 10 cur.length))
            (cur.length - min 10 cur.length) ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x1 ∗ m.Heap pa sa
        refine Entails.trans ?_
          (Entails.trans (sepExists_intro (body (s.1 - mallocPhysCost 72)) (s.2 - mallocSlotsCost 72))
            (sepExists_intro (fun p => sepExists (body p)) (s.1 - mallocPhysCost 72)))
        exact pure_sepConj_intro_left ⟨hr0, hnz, by omega, by omega⟩ Entails.rfl
  skip_field_ok := fun wt tag bufPtrPtr slicePtr dataPtr dq bs rest curLen s => by
    have hstk := Nat.le_trans (std_subStack_bounds m).2.2.2.2 hsub
    have hsbud := std_step_budget_bounds bsLen
    intro rb cap hsp hle
    dsimp only [deserSubSkipFieldSpec, standardDeser4Ops] at hle ⊢
    refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hx3, htag29, hlt, hrest_le, hdrop, hbs32, hbnd, hpa, hsa⟩ => ?_
    have h1 : 1 ≤ curLen := by omega
    have hm1 : 1 * smStepPhys bsLen ≤ curLen * smStepPhys bsLen := Nat.mul_le_mul_right _ h1
    have hm2 : 1 * smStepSlots ≤ curLen * smStepSlots := Nat.mul_le_mul_right _ h1
    refine Reaches.conseq ?_ (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
      (sm_sub_skip_field_ok hprost wt tag bufPtrPtr slicePtr dataPtr dq bs rest s.1 s.2 rb cap hsp
        (Nat.le_trans hstk hle))
    · dsimp only [smSubSkipFieldSpec]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, htag29, hrest_le, hdrop, hbs32, hbnd,
          by omega, by omega⟩ Entails.rfl)))
    · dsimp only [smSubSkipFieldSpec]
      cases skipField (2 * rest.length + 2) recursionLimit tag wt rest with
      | some _ => exact Entails.rfl
      | none =>
        refine pure_sepConj_elim_left fun hnz => ?_
        let body : Nat → Nat → SepProp := fun pa sa =>
          ⌜rb'.x0 ≠ 0#64 ∧ physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x0 ∗ m.Heap pa sa
        refine Entails.trans ?_
          (Entails.trans (sepExists_intro (body (s.1 - mallocPhysCost 72)) (s.2 - mallocSlotsCost 72))
            (sepExists_intro (fun p => sepExists (body p)) (s.1 - mallocPhysCost 72)))
        exact pure_sepConj_intro_left ⟨hnz, by omega, by omega⟩ Entails.rfl
  int32_merge_ok := fun wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest curLen s => by
    have hstk := Nat.le_trans (std_subStack_bounds m).2.2.1 hsub
    have hsbud := std_step_budget_bounds bsLen
    intro rb cap hsp hle
    dsimp only [deserSubInt32MergeSpec, standardDeser4Ops] at hle ⊢
    refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hval4, hlt, hrest_le, hdrop, hbs32, hbnd, hpa, hsa⟩ => ?_
    have h1 : 1 ≤ curLen := by omega
    have hm1 : 1 * smStepPhys bsLen ≤ curLen * smStepPhys bsLen := Nat.mul_le_mul_right _ h1
    have hm2 : 1 * smStepSlots ≤ curLen * smStepSlots := Nat.mul_le_mul_right _ h1
    refine Reaches.conseq ?_ (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
      (sm_sub_int32_merge_ok hprost wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest s.1 s.2
        rb cap hsp (Nat.le_trans hstk hle))
    · dsimp only [smSubInt32MergeSpec]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hval4, hrest_le, hdrop, hbs32, hbnd,
          by omega, by omega⟩ Entails.rfl)))
    · dsimp only [smSubInt32MergeSpec]
      cases mergeUint32 wt rest with
      | some p => rcases p with ⟨_, _⟩; exact Entails.rfl
      | none =>
        let body : Nat → Nat → SepProp := fun pa sa =>
          ⌜mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
            physOut ≤ pa - mallocPhysCost 128 ∧ slotsOut ≤ sa - mallocSlotsCost 128⌝ ∗
          ptsToU32 valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErr0Own m.Block rb'.x0 ∗ m.Heap pa sa
        refine Entails.trans ?_
          (Entails.trans (sepExists_intro (body (s.1 - mallocPhysCost 72)) (s.2 - mallocSlotsCost 72))
            (sepExists_intro (fun p => sepExists (body p)) (s.1 - mallocPhysCost 72)))
        exact pure_sepConj_intro_left ⟨by omega, by omega, by omega, by omega⟩ Entails.rfl
  bytes_merge_vec_ok := fun idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen s => by
    have hstk := Nat.le_trans (std_subStack_bounds m).2.2.2.1 hsub
    intro rb cap hsp hle
    dsimp only [deserSubBytesMergeVecSpec, standardDeser4Ops] at hle ⊢
    refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hlt, hrest_le, hdrop, hbs_le, hbs32, hbnd, hpa, hsa⟩ => ?_
    have h1 : 1 ≤ curLen := by omega
    have hm1 : 1 * smStepPhys bsLen ≤ curLen * smStepPhys bsLen := Nat.mul_le_mul_right _ h1
    have hm2 : 1 * smStepSlots ≤ curLen * smStepSlots := Nat.mul_le_mul_right _ h1
    refine Reaches.conseq ?_ (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
      (sm_sub_bytes_merge_vec_ok hprost wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest
        bsLen s.1 s.2 rb cap hsp (Nat.le_trans hstk hle))
    · dsimp only [smSubBytesMergeVecSpec]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hrest_le, hdrop, hbs_le, hbs32, hbnd,
          by omega, by omega⟩ Entails.rfl)))
    · dsimp only [smSubBytesMergeVecSpec]
      cases hm : mergeBytes wt rest with
      | some p =>
        rcases p with ⟨valBs, nextBs⟩; dsimp only
        have hnb_lt : nextBs.length < curLen :=
          Nat.lt_of_le_of_lt (mergeBytes_some_suffix hm).2.1 hlt
        refine sepExists_elim fun pa' => sepExists_elim fun sa' => ?_
        refine pure_sepConj_elim_left fun ⟨hr0, hpa', hsa', hnb_le, hnb_drop⟩ => ?_
        have hpa_nb : nextBs.length * smStepPhys bsLen + physOut ≤ pa' := by
          have hm1' : (nextBs.length + 1) * smStepPhys bsLen ≤ curLen * smStepPhys bsLen :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm1'; omega
        have hsa_nb : nextBs.length * smStepSlots + slotsOut ≤ sa' := by
          have hm1' : (nextBs.length + 1) * smStepSlots ≤ curLen * smStepSlots :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm1'; omega
        let body : Nat × Nat → SepProp := fun s' =>
          ⌜rb'.x0 = 0#64 ∧
            (nextBs.length * smStepPhys bsLen + physOut ≤ s'.1 ∧
              nextBs.length * smStepSlots + slotsOut ≤ s'.2) ∧
            (∀ j : Fin 4, j ≠ idx → ∀ sl o,
              OptVecU8Own m.Block sl .full o = OptVecU8Own m.Block sl .full o) ∧
            nextBs.length ≤ bs.length ∧ nextBs = bs.drop (bs.length - nextBs.length)⌝ ∗
          RustVecU8Own m.Block vecPtr .full valBs ∗
          ProstBufCursorOwn bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
          ptsTo dataPtr dq bs ∗ m.Heap s'.1 s'.2
        refine Entails.trans ?_ (sepExists_intro body (pa', sa'))
        exact pure_sepConj_intro_left ⟨hr0, ⟨hpa_nb, hsa_nb⟩, fun _ _ _ _ => rfl, hnb_le, hnb_drop⟩
          Entails.rfl
      | none =>
        refine sepExists_mono fun pa' => sepExists_mono fun sa' => ?_
        refine pure_sepConj_elim_left fun ⟨hp128, hs128, hpa', hsa'⟩ => ?_
        exact pure_sepConj_intro_left ⟨hp128, hs128, by omega, by omega⟩ Entails.rfl
}

/-- Standard worst-case `ProtoDeser4LoopIface` on an arbitrary `MallocngIface`. -/
@[expose] def ProtoDeser4LoopIface.ofStandard {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (bsLen subStack physOut slotsOut : Nat)
    (hsub : smSubStackNeed m ≤ subStack)
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (hslow : DecodeVarintSlowOk ctx m) :
    ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut :=
  (ProtoDeser4LoopIface.ofStandard_laws m bsLen subStack physOut slotsOut hsub hprost hslow).toIface

/-! ## 5. Pooled `Deser4State` Constructor (`ProtoDeser4LoopIface.ofDeser4`) -/

@[expose] def deser4CapAt (s : Deser4State) : Fin 4 → Nat
  | ⟨0, _⟩ => s.c1
  | ⟨1, _⟩ => s.c2
  | ⟨2, _⟩ => s.c3
  | ⟨3, _⟩ => s.c4

@[expose] def deser4StepAt (s : Deser4State) : Fin 4 → Nat → Deser4State
  | ⟨0, _⟩, len => s.step1 len
  | ⟨1, _⟩, len => s.step2 len
  | ⟨2, _⟩, len => s.step3 len
  | ⟨3, _⟩, len => s.step4 len

private theorem deser4CapAt_stepAt_self (s : Deser4State) (idx : Fin 4) (len : Nat) :
    deser4CapAt (deser4StepAt s idx len) idx =
      PoolAlloc4e.bmNewCap (deser4CapAt s idx) len := by
  fin_cases idx <;> rfl

private theorem deser4CapAt_stepAt_ne (s : Deser4State) (idx j : Fin 4) (hne : j ≠ idx) (len : Nat) :
    deser4CapAt (deser4StepAt s idx len) j = deser4CapAt s j := by
  fin_cases idx <;> fin_cases j <;> first | exact absurd rfl hne | rfl

private theorem deser4StepAt_heap (s : Deser4State) (idx : Fin 4) (len : Nat)
    (γ : GName) (pl : LinkPlacement) (paFloor saFloor : Nat) :
    (deser4StepAt s idx len).Heap γ pl paFloor saFloor =
      PoolAlloc4c1.DeserPoolHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
        (PoolAlloc4e.bmRemW s.remW (deser4CapAt s idx) len)
        (PoolAlloc4e.bmRemCnt s.remCnt (deser4CapAt s idx) len)
        (PoolAlloc4e.bmRemSlack s.remSlack (deser4CapAt s idx) len)
        (PoolAlloc4e.bmLiveMp s.liveMp (deser4CapAt s idx) len)
        (PoolAlloc4e.bmRemMp s.remMp (deser4CapAt s idx) len)
        (PoolAlloc4e.bmLiveMc s.liveMc (deser4CapAt s idx) len)
        (PoolAlloc4e.bmRemMc s.remMc (deser4CapAt s idx) len) 0 0 := by
  fin_cases idx <;> rfl

private theorem deser4StepAt_ok {s : Deser4State} (idx : Fin 4)
    {remBytes len nextLen paFloor saFloor : Nat}
    (hs : s.Inv remBytes) (hadd : len + nextLen + 1 ≤ remBytes)
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor) :
    PoolAlloc4e.BytesMergeDeserBudgetOk (deser4CapAt s idx) len paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc ∧
    (deser4StepAt s idx len).Inv nextLen := by
  fin_cases idx
  · exact s.step1_ok hs hadd hpa hsa
  · exact s.step2_ok hs hadd hpa hsa
  · exact s.step3_ok hs hadd hpa hsa
  · exact s.step4_ok hs hadd hpa hsa

@[expose] def deser4Ops {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (paFloor saFloor : Nat) :
    ProtoDeser4StateOps (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) where
  State := Deser4State
  Inv := Deser4State.Inv
  LoopHeap := fun s => s.Heap γ pl paFloor saFloor
  OptVecSlot := fun idx s slot opt => OptVecU8CapOwn (MallocngBlock γ) slot .full (deser4CapAt s idx) opt
  VecSlot := fun idx s slot bs => RustVecU8CapOwn (MallocngBlock γ) slot .full (deser4CapAt s idx) bs
  capEq := fun idx s cap => cap = deser4CapAt s idx

/-- Pooled `Deser4State` laws for `ProtoDeser4LoopIface.ofDeser4` (in `Prop`). -/
theorem ProtoDeser4LoopIface.ofDeser4_laws {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (bsLen subStack paFloor saFloor okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat)
    (hbs_cap : bsLen ≤ FILE_CAP)
    (hsub : 21760 ≤ subStack)
    (hpa_floor : 1085440 ≤ paFloor) (hsa_floor : 64 ≤ saFloor)
    (hpa_ok : okPhysOut ≤ paFloor + 2139236) (hsa_ok : okSlotsOut ≤ saFloor + 4)
    (hpa_err : errPhysOut + mallocPhysCost 72 + mallocPhysCost 128 ≤ paFloor)
    (hsa_err : errSlotsOut + 64 ≤ saFloor)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none) :
    ProtoDeser4LoopLaws ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
      (deser4Ops hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ paFloor saFloor)
      bsLen subStack okPhysOut okSlotsOut errPhysOut errSlotsOut := {
  inv_shrink := fun hs hle => Deser4State.inv_shrink hs hle
  optVecSlot_to_own := fun _ _ _ _ => optVecU8CapOwn_to_own
  vecSlot_to_opt_some := fun _ _ _ _ => Entails.rfl
  optVecSlot_none_unpack := fun idx s slot => by
    dsimp only [deser4Ops, OptVecU8CapOwn]
    refine pure_sepConj_elim_left fun hc0 => ?_
    refine Entails.trans (optVecU8_none_unpack_aux (MallocngBlock γ) slot) ?_
    refine sepExists_mono fun t1 => sepExists_mono fun t2 => ?_
    exact pure_sepConj_elim_left fun ⟨hb, h1, h2⟩ =>
      pure_sepConj_intro_left ⟨hc0.symm, hb, h1, h2⟩ Entails.rfl
  vecSlot_zero_init := fun idx s slot hc0 hb => by
    dsimp only [deser4Ops] at hc0 ⊢
    rw [← hc0]
    exact rustVecU8Cap_zero_init_aux (MallocngBlock γ) hb
  optVecSlot_some_unpack := fun idx s slot bs =>
    rustVecU8Cap_unpack_aux (MallocngBlock γ) slot (deser4CapAt s idx) bs
  vecSlot_repack := fun idx s slot cap bs hc => by
    dsimp only [deser4Ops] at hc ⊢
    rw [← hc]
    exact rustVecU8Cap_repack_aux (MallocngBlock γ) slot cap bs
  exit_ok := by
    intro s hs
    have ⟨hmp, hmc⟩ := s.exit_bounds hs
    dsimp only [deser4Ops]
    refine Entails.trans (s.exit_heap γ pl paFloor saFloor) ?_
    let body : Nat → Nat → SepProp := fun pa sa =>
      ⌜okPhysOut ≤ pa ∧ okSlotsOut ≤ sa⌝ ∗ MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa
    refine Entails.trans ?_
      (Entails.trans (sepExists_intro (body (paFloor + s.remMp + s.remSlack)) (saFloor + 2 * s.remMc))
        (sepExists_intro (fun p => sepExists (body p)) (paFloor + s.remMp + s.remSlack)))
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
  exit_err_from := by
    intro s _ _ _
    have hs72 := mallocSlotsCost_le_32 72
    dsimp only [deser4Ops]
    refine Entails.trans (s.exit_heap γ pl paFloor saFloor) ?_
    let body : Nat → Nat → SepProp := fun pa sa =>
      ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa ∧
        errPhysOut ≤ pa - mallocPhysCost 72 ∧ errSlotsOut ≤ sa - mallocSlotsCost 72⌝ ∗
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa
    refine Entails.trans ?_
      (Entails.trans (sepExists_intro (body (paFloor + s.remMp + s.remSlack)) (saFloor + 2 * s.remMc))
        (sepExists_intro (fun p => sepExists (body p)) (paFloor + s.remMp + s.remSlack)))
    exact pure_sepConj_intro_left ⟨by omega, by omega, by omega, by omega⟩ Entails.rfl
  decode_varint_slice_ok := fun sretPtr dataPtr dq bs cur s => by
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
    have hstk : 80 + 32 + 4880 ≤ subStack := by omega
    intro rb cap hsp hle
    dsimp only [deserSubDecodeVarintSliceSpec, deser4Ops] at hle ⊢
    refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hcond, hcur_le, hdrop, hbs32, hsret, hbnd, _⟩ => ?_
    have hbs64 : bs.length < 2 ^ 64 := Nat.lt_trans hbs32 (by decide)
    have hcur64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs64
    have hcur_bd := sub_ptr_bound hbs64 hbnd hcur_le
    have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
    have hok := decode_varint_slice_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ s.gid0 120 3800192 2090 paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
      sretPtr curPtr dq cur hpa_floor hsa_floor
      hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
    have hms72 := mallocSlotsCost_le_32 72
    refine abi_conseq_framed pref hsp (Nat.le_trans hstk hle) hok ?_ (fun _ => ?_)
    · dsimp only [decodeVarintSliceSpec, Deser4State.Heap, pref]
      rw [hsplit, ← deserGuardHeap_ok]
      have hp : (ptsToUninit sretPtr 24 ∗
          (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗ ptsTo curPtr dq cur) ∗
          PoolAlloc4f.DeserGuardHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
            s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc (mallocPhysCost 72) 64) =
          ((ptsToUninit sretPtr 24 ∗ ptsTo curPtr dq cur ∗
            PoolAlloc4f.DeserGuardHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
              s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc (mallocPhysCost 72) 64) ∗
           ptsTo dataPtr dq (bs.take (bs.length - cur.length))) := by sep_perm
      rw [hp]
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨hx0, hx1, hx2, hcond, hcur64, hsret, hcur_bd, Nat.le_refl _, by omega⟩ Entails.rfl)
    · dsimp only [decodeVarintSliceSpec, Deser4State.Heap, pref]
      cases decodeVarint cur with
      | some p =>
        rcases p with ⟨_, _⟩; dsimp only [curPtr]
        rw [deserGuardHeap_ok, hsplit]; sep_frame
      | none =>
        rw [deserGuardHeap_err]
        rw [sepExists_sepConj_left]; refine sepExists_mono fun boxPtr => ?_
        rw [sepExists_sepConj_left]; refine sepExists_mono fun pad8 => ?_
        simp only [sepConj_assoc, sepExists_sepConj_right, sepExists_sepConj_left]
        refine sepExists_mono fun paOut => sepExists_mono fun saOut => ?_
        refine pure_sepConj_elim_left fun hpad => ?_
        have hp : (ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
            ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own (MallocngBlock γ) boxPtr ∗
            ptsTo curPtr dq cur ∗
            ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
            MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut ∗
            ptsTo dataPtr dq (bs.take (bs.length - cur.length))) =
            (⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
             ProstDecodeErr0Own (MallocngBlock γ) boxPtr ∗ ptsToU64 sretPtr .full 1#64 ∗
             ptsToU64 (sretPtr + 8#64) .full boxPtr ∗ ptsTo (sretPtr + 16#64) .full pad8 ∗
             (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗ ptsTo curPtr dq cur) ∗
             MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut) := by sep_perm
        rw [hp, ← hsplit]
        refine pure_sepConj_elim_left fun ⟨hpaO, hsaO⟩ => ?_
        refine Entails.trans (sepConj_mono_left _ (prostDecodeErr0Own_peek_nz (MallocngBlock γ) boxPtr)) ?_
        simp only [sepConj_assoc]
        exact pure_sepConj_elim_left fun hnz =>
          pure_sepConj_intro_left ⟨hpad, hnz, by omega, by omega⟩
            (by dsimp only [mkMallocngIfaceGib2]; sep_frame)
  decode_varint_slow_ok := fun bufPtrPtr slicePtr dataPtr dq bs cur s => by
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
    have hstk : 96 + 4880 ≤ subStack := by omega
    intro rb cap hsp hle
    dsimp only [deserSubDecodeVarintSlowSpec, deser4Ops] at hle ⊢
    refine reaches_pre_pure fun ⟨hx0, _, hcur_le, hdrop, hbs32, hbnd, _⟩ => ?_
    unfold ProstBufCursorOwn; simp only [sepConj_assoc]
    refine reaches_pre_pure fun ⟨hbp8, hsl16, hcur_bd⟩ => ?_
    have hbs64 : bs.length < 2 ^ 64 := Nat.lt_trans hbs32 (by decide)
    have hcur64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs64
    have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
    have hok := decode_varint_slow_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ s.gid0 120 3800192 2090 paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
      bufPtrPtr slicePtr curPtr .full dq cur hpa_floor hsa_floor
      hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
    refine abi_conseq_framed pref hsp (Nat.le_trans hstk hle) hok ?_ (fun rb' => ?_)
    · unfold decodeVarintSlowCallSpec SliceRefOwn; dsimp only [Deser4State.Heap, pref]; rw [hsplit]
      have hp : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
          (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗ ptsTo curPtr dq cur) ∗
          PoolAlloc4c1.DeserPoolHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
            s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc 0 0) =
          ((ptsToU64 bufPtrPtr .full slicePtr ∗
            (ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ∗
            ptsTo curPtr dq cur ∗
            PoolAlloc4c1.DeserPoolHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
              s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc 0 0) ∗
           ptsTo dataPtr dq (bs.take (bs.length - cur.length))) := by sep_perm
      rw [hp]
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hx0, hcur64, hcur_bd⟩ Entails.rfl)
    · unfold decodeVarintSlowCallSpec DecodeVarintSlowPost; dsimp only [Deser4State.Heap, pref]
      cases hvs : varintSlow cur with
      | some p =>
        rcases p with ⟨val, k⟩
        obtain ⟨_, hkl, hd⟩ := (varintSlow_some_iff cur val k).mp hvs
        rw [hd]; dsimp only [SliceRefOwn]
        let cur' := cur.drop k
        obtain ⟨hc'_le, hc'_drop⟩ := suffix_of_drop_k hkl (rfl : cur' = cur.drop k)
        obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hcur_le hdrop hc'_le hc'_drop
        have hk_eq : k = cur.length - cur'.length := by dsimp [cur']; rw [List.length_drop]; omega
        have hptr_eq : curPtr + BitVec.ofNat 64 k = dataPtr + BitVec.ofNat 64 (bs.length - cur'.length) := by
          dsimp only [curPtr]; rw [hk_eq]; exact cursor_chain_ptr dataPtr hbs64 hcur_le hc'_le
        have hlen_eq : cur.length - k = cur'.length := by dsimp [cur']; rw [List.length_drop]
        have hbd' := sub_ptr_bound hbs64 hbnd hbs'_le
        dsimp only [cur'] at hk_eq hptr_eq hlen_eq hbs'_le hbs'_drop hbd'
        rw [hptr_eq, hlen_eq]; simp only [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
        have hp0 : (ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (cur.drop k).length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (cur.drop k).length) ∗
            ptsTo curPtr dq cur ∗
            PoolAlloc4c1.DeserPoolHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
              s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc 0 0 ∗
            ptsTo dataPtr dq (bs.take (bs.length - cur.length))) =
            (ptsToU64 bufPtrPtr .full slicePtr ∗
             ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (cur.drop k).length)) ∗
             ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (cur.drop k).length) ∗
             (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗ ptsTo curPtr dq cur) ∗
             PoolAlloc4c1.DeserPoolHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
               s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc 0 0) := by sep_perm
        rw [hp0, ← hsplit]
        exact pure_sepConj_intro_left ⟨hr0, hr1, hbs'_le, hbs'_drop⟩
          (pure_sepConj_intro_left ⟨hbp8, hsl16, hbd'⟩ (by sep_frame))
      | none =>
        rw [decodeVarint_none_of_varintSlow_none hvs]; dsimp only
        simp only [sepConj_assoc, sepExists_sepConj_right, sepExists_sepConj_left]
        refine sepExists_elim fun padBs => ?_
        refine sepExists_mono fun paOut => sepExists_mono fun saOut => ?_
        have hp1 : (ptsToU64 bufPtrPtr .full slicePtr ∗
            SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 cur.length)) (cur.length - min 10 cur.length) ∗
            ptsTo curPtr dq cur ∗ ⌜rb'.x0 = 1#64 ∧ padBs.length = 40⌝ ∗
            ProstDecodeErrorInnerOwn (MallocngBlock γ) rb'.x1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗
            ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
            MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut ∗
            ptsTo dataPtr dq (bs.take (bs.length - cur.length))) =
            (⌜rb'.x0 = 1#64 ∧ padBs.length = 40⌝ ∗
             ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
             ProstDecodeErrorInnerOwn (MallocngBlock γ) rb'.x1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗
             ptsToU64 bufPtrPtr .full slicePtr ∗
             SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 cur.length)) (cur.length - min 10 cur.length) ∗
             (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗ ptsTo curPtr dq cur) ∗
             MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut) := by sep_perm
        rw [hp1, ← hsplit]
        refine pure_sepConj_elim_left fun ⟨hr0, hpad⟩ => pure_sepConj_elim_left fun ⟨hpaO, hsaO⟩ => ?_
        have hkind := prostKindNonOwning_of_word (k := 1) padBs hpad (by decide) rfl
        have herr_nz : ProstDecodeErrorInnerOwn (MallocngBlock γ) rb'.x1
            (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ⊢
            ⌜rb'.x1 ≠ 0#64⌝ ∗ ProstDecodeErr0Own (MallocngBlock γ) rb'.x1 :=
          Entails.trans
            (Entails.trans (pure_sepConj_intro_left hkind Entails.rfl)
              (sepExists_intro (fun kb => ⌜ProstKindNonOwning kb⌝ ∗
                ProstDecodeErrorInnerOwn (MallocngBlock γ) rb'.x1 kb 0 []) _))
            (prostDecodeErr0Own_peek_nz (MallocngBlock γ) rb'.x1)
        refine Entails.trans (sepConj_mono_left _ herr_nz) ?_
        simp only [sepConj_assoc]
        exact pure_sepConj_elim_left fun hnz =>
          pure_sepConj_intro_left ⟨hr0, hnz, by omega, by omega⟩
            (by dsimp only [curPtr, mkMallocngIfaceGib2]; sep_frame)
  skip_field_ok := fun wt tag bufPtrPtr slicePtr dataPtr dq bs rest _ s => by
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    let pref := ptsTo dataPtr dq (bs.take (bs.length - rest.length))
    have hstk : 96 * (recursionLimit + 1) + 192 + 4880 ≤ subStack := by
      unfold recursionLimit; omega
    intro rb cap hsp hle
    dsimp only [deserSubSkipFieldSpec, deser4Ops] at hle ⊢
    refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hx3, htag29, _, hrest_le, hdrop, hbs32, hbnd, _⟩ => ?_
    have hbs64 : bs.length < 2 ^ 64 := Nat.lt_trans hbs32 (by decide)
    have hrest64 : rest.length < 2 ^ 64 := Nat.lt_of_le_of_lt hrest_le hbs64
    have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hrest_le hdrop
    have htag32 : tag < 2 ^ 32 := Nat.lt_trans htag29 (by decide)
    have htag_tn : (BitVec.ofNat 32 tag).toNat = tag := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag32]
    have hrl32 : recursionLimit < 2 ^ 32 := by unfold recursionLimit; decide
    have hms72 := mallocSlotsCost_le_32 72
    have hok := prost_skip_field_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ s.gid0 120 3800192 2090 paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
      wt (BitVec.ofNat 32 tag) recursionLimit bufPtrPtr slicePtr curPtr dq rest
      hpa_floor hsa_floor
      hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
    refine abi_conseq_framed pref hsp (Nat.le_trans hstk hle) hok ?_ (fun rb' => ?_)
    · dsimp only [prostSkipFieldSpec, Deser4State.Heap, pref]
      rw [hsplit, ← deserGuardHeap_ok]
      have hp : (ProstBufCursorOwn bufPtrPtr slicePtr curPtr rest ∗
          (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ ptsTo curPtr dq rest) ∗
          PoolAlloc4f.DeserGuardHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
            s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc (mallocPhysCost 72) 64) =
          ((ProstBufCursorOwn bufPtrPtr slicePtr curPtr rest ∗ ptsTo curPtr dq rest ∗
            PoolAlloc4f.DeserGuardHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
              s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc (mallocPhysCost 72) 64) ∗
           ptsTo dataPtr dq (bs.take (bs.length - rest.length))) := by sep_perm
      rw [hp]
      have hs72_64 : mallocSlotsCost 72 ≤ 64 := Nat.le_trans hms72 (by decide)
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨hx0, hx1, hx2, hx3, hrl32, hrest64, Nat.le_refl _, hs72_64⟩ Entails.rfl)
    · unfold prostSkipFieldSpec; dsimp only [Deser4State.Heap, pref]; rw [htag_tn]
      cases hm : skipField (2 * rest.length + 2) recursionLimit tag wt rest with
      | some nextBs =>
        simp only [sepConj_assoc]
        obtain ⟨hnb_le, hnb_drop⟩ := skipField_some_suffix _ _ _ _ _ _ hm
        obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hrest_le hdrop hnb_le hnb_drop
        rw [show curPtr + BitVec.ofNat 64 (rest.length - nextBs.length) =
              dataPtr + BitVec.ofNat 64 (bs.length - nextBs.length) from
            cursor_chain_ptr dataPtr hbs64 hrest_le hnb_le, deserGuardHeap_ok]
        refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left ⟨hr0, hbs'_le, hbs'_drop⟩ ?_
        rw [hsplit]; dsimp only [curPtr]; sep_frame
      | none =>
        rw [deserGuardHeap_err]
        simp only [sepConj_assoc, sepExists_sepConj_right, sepExists_sepConj_left]
        refine sepExists_mono fun paOut => sepExists_mono fun saOut => ?_
        have hp1 : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo curPtr dq rest ∗ ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
            ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
            MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut ∗
            ptsTo dataPtr dq (bs.take (bs.length - rest.length))) =
            (⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
             ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
             ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
             (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ ptsTo curPtr dq rest) ∗
             MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut) := by sep_perm
        rw [hp1, ← hsplit]
        refine pure_sepConj_elim_left fun ⟨hpaO, hsaO⟩ => ?_
        refine Entails.trans (sepConj_mono_left _ (prostDecodeErr0Own_peek_nz (MallocngBlock γ) rb'.x0)) ?_
        simp only [sepConj_assoc]
        exact pure_sepConj_elim_left fun hnz =>
          pure_sepConj_intro_left ⟨hnz, by omega, by omega⟩
            (by dsimp only [mkMallocngIfaceGib2]; sep_frame)
  int32_merge_ok := fun wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest _ s => by
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    let pref := ptsTo dataPtr dq (bs.take (bs.length - rest.length))
    have hstk : 192 + 4880 ≤ subStack := by omega
    have hms72 := mallocSlotsCost_le_32 72
    have hms128 := mallocSlotsCost_le_32 128
    intro rb cap hsp hle
    dsimp only [deserSubInt32MergeSpec, deser4Ops] at hle ⊢
    refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hval4, _, hrest_le, hdrop, hbs32, hbnd, _⟩ => ?_
    have hbs64 : bs.length < 2 ^ 64 := Nat.lt_trans hbs32 (by decide)
    have hrest64 : rest.length < 2 ^ 64 := Nat.lt_of_le_of_lt hrest_le hbs64
    have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hrest_le hdrop
    have hok := prost_int32_merge_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ s.gid0 120 3800192 2090 paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
      wt valPtr bufPtrPtr slicePtr curPtr dq oldVal rest
      hpa_floor hsa_floor
      hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
    refine abi_conseq_framed pref hsp (Nat.le_trans hstk hle) hok ?_ (fun rb' => ?_)
    · dsimp only [prostInt32MergeSpec, Deser4State.Heap, pref]
      rw [hsplit, ← deserGuardHeap_ok]
      have hp : (ptsToU32 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr rest ∗
          (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ ptsTo curPtr dq rest) ∗
          PoolAlloc4f.DeserGuardHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
            s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc (mallocPhysCost 72) 64) =
          ((ptsToU32 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr rest ∗
            ptsTo curPtr dq rest ∗
            PoolAlloc4f.DeserGuardHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
              s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc (mallocPhysCost 72) 64) ∗
           ptsTo dataPtr dq (bs.take (bs.length - rest.length))) := by sep_perm
      rw [hp]
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨hx0, hx1, hx2, hval4, hrest64, Nat.le_refl _, by omega⟩ Entails.rfl)
    · rw [← mergeVarintField_eq_mergeUint32 wt rest]
      unfold prostInt32MergeSpec; dsimp only [Deser4State.Heap, pref]
      cases hm : mergeVarintField wt rest with
      | some p =>
        rcases p with ⟨val, nextBs⟩; simp only [Option.map, sepConj_assoc]
        have hwt_v : wt = .varint := by
          unfold mergeVarintField at hm; by_cases h : wt == .varint
          · exact beq_iff_eq.mp h
          · simp [h] at hm
        subst hwt_v; unfold mergeVarintField at hm; simp only [beq_self_eq_true, ite_true] at hm
        obtain ⟨k, _, hkl, hc'⟩ := decodeVarintAux_suffix rest 0 0 val nextBs hm
        obtain ⟨hc'_le, hc'_drop⟩ := suffix_of_drop_k hkl hc'
        obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hrest_le hdrop hc'_le hc'_drop
        rw [show curPtr + BitVec.ofNat 64 (rest.length - nextBs.length) =
              dataPtr + BitVec.ofNat 64 (bs.length - nextBs.length) from
            cursor_chain_ptr dataPtr hbs64 hrest_le hc'_le, deserGuardHeap_ok]
        refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left ⟨hr0, hbs'_le, hbs'_drop⟩ ?_
        rw [hsplit]; dsimp only [curPtr, BitVec.truncate]; sep_frame
      | none =>
        simp only [Option.map]
        rw [deserGuardHeap_err]
        simp only [sepConj_assoc, sepExists_sepConj_right, sepExists_sepConj_left]
        refine sepExists_mono fun paOut => sepExists_mono fun saOut => ?_
        have hp1 : (ptsToU32 valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToUninit slicePtr 16 ∗ ptsTo curPtr dq rest ∗ ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
            ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
            MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut ∗
            ptsTo dataPtr dq (bs.take (bs.length - rest.length))) =
            (⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
             ptsToU32 valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
             ptsToUninit slicePtr 16 ∗
             (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ ptsTo curPtr dq rest) ∗
             ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
             MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut) := by sep_perm
        rw [hp1, ← hsplit]
        refine pure_sepConj_elim_left fun ⟨hpaO, hsaO⟩ =>
          pure_sepConj_intro_left ⟨by omega, by omega, by omega, by omega⟩
            (by dsimp only [mkMallocngIfaceGib2]; sep_frame)
  bytes_merge_vec_ok := fun idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen s => by
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
    let pref := ptsTo dataPtr dq (bs.take (bs.length - rest.length))
    have hstk : 224 + prostBytesMergeDeserSubStack ≤ subStack := by
      unfold prostBytesMergeDeserSubStack; omega
    have hms128 := mallocSlotsCost_le_32 128
    have hfc : FILE_CAP = 2097152 := rfl
    intro rb cap hsp hle
    dsimp only [deserSubBytesMergeVecSpec, deser4Ops] at hle ⊢
    refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hlt, hrest_le, hdrop, hbs_le, hbs32, hbnd, hs_inv⟩ => ?_
    have hbs64 : bs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hbs_le (Nat.lt_trans hbs32 (by decide))
    have hrest_cap : rest.length ≤ 2097152 := by omega
    have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hrest_le hdrop
    have hok := prost_bytes_merge_vec_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ wt vecPtr bufPtrPtr slicePtr curPtr dq oldBs rest
      (deser4CapAt s idx) s.gid0 120 3800192 2090 paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
      hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
    have hbud_all : ∀ valBs nextBs, mergeBytes wt rest = some (valBs, nextBs) →
        PoolAlloc4e.BytesMergeDeserBudgetOk (deser4CapAt s idx) valBs.length paFloor saFloor
          s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc := by
      intro valBs nextBs hm
      have hadd := mergeBytes_some_len_add hm
      exact (deser4StepAt_ok (len := valBs.length) (nextLen := nextBs.length) idx hs_inv (by omega) hpa_floor hsa_floor).1
    refine abi_conseq_framed pref hsp (Nat.le_trans hstk hle) hok ?_ (fun rb' => ?_)
    · dsimp only [prostBytesMergeVecDeserSpec, Deser4State.Heap, pref]; rw [hsplit]
      have hp : (RustVecU8CapOwn (MallocngBlock γ) vecPtr .full (deser4CapAt s idx) oldBs ∗
          ProstBufCursorOwn bufPtrPtr slicePtr curPtr rest ∗
          (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ ptsTo curPtr dq rest) ∗
          PoolAlloc4c1.DeserPoolHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
            s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc 0 0) =
          ((RustVecU8CapOwn (MallocngBlock γ) vecPtr .full (deser4CapAt s idx) oldBs ∗
            ProstBufCursorOwn bufPtrPtr slicePtr curPtr rest ∗ ptsTo curPtr dq rest ∗
            PoolAlloc4c1.DeserPoolHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
              s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc 0 0) ∗
           ptsTo dataPtr dq (bs.take (bs.length - rest.length))) := by sep_perm
      rw [hp]
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨hx0, hx1, hx2, hrest_cap, hpa_floor, hsa_floor, hbud_all⟩ Entails.rfl)
    · unfold prostBytesMergeVecDeserSpec; dsimp only [pref]
      cases hm : mergeBytes wt rest with
      | some p =>
        rcases p with ⟨valBs, nextBs⟩; dsimp only
        have hadd := mergeBytes_some_len_add hm
        have hs'_inv : (deser4StepAt s idx valBs.length).Inv nextBs.length :=
          (deser4StepAt_ok idx hs_inv (by omega) hpa_floor hsa_floor).2
        obtain ⟨_, hnb_le, hnb_drop⟩ := mergeBytes_some_suffix hm
        obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hrest_le hdrop hnb_le hnb_drop
        rw [show curPtr + BitVec.ofNat 64 (rest.length - nextBs.length) =
              dataPtr + BitVec.ofNat 64 (bs.length - nextBs.length) from
            cursor_chain_ptr dataPtr hbs64 hrest_le hnb_le]
        simp only [sepConj_assoc]
        refine pure_sepConj_elim_left fun hr0 => ?_
        let s' := deser4StepAt s idx valBs.length
        let body : Deser4State → SepProp := fun st =>
          ⌜rb'.x0 = 0#64 ∧ st.Inv nextBs.length ∧
            (∀ j : Fin 4, j ≠ idx → ∀ sl o,
              OptVecU8CapOwn (MallocngBlock γ) sl .full (deser4CapAt s j) o =
              OptVecU8CapOwn (MallocngBlock γ) sl .full (deser4CapAt st j) o) ∧
            nextBs.length ≤ bs.length ∧ nextBs = bs.drop (bs.length - nextBs.length)⌝ ∗
          RustVecU8CapOwn (MallocngBlock γ) vecPtr .full (deser4CapAt st idx) valBs ∗
          ProstBufCursorOwn bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
          ptsTo dataPtr dq bs ∗ st.Heap γ pl paFloor saFloor
        refine Entails.trans ?_ (sepExists_intro body s')
        dsimp only [body]
        have hoth : ∀ j : Fin 4, j ≠ idx → ∀ sl o,
            OptVecU8CapOwn (MallocngBlock γ) sl .full (deser4CapAt s j) o =
            OptVecU8CapOwn (MallocngBlock γ) sl .full (deser4CapAt s' j) o := by
          intro j hne sl o
          rw [deser4CapAt_stepAt_ne s idx j hne valBs.length]
        refine pure_sepConj_intro_left ⟨hr0, hs'_inv, hoth, hbs'_le, hbs'_drop⟩ ?_
        rw [deser4CapAt_stepAt_self s idx valBs.length,
            deser4StepAt_heap s idx valBs.length γ pl paFloor saFloor, hsplit]
        dsimp only [curPtr]; sep_frame
      | none =>
        simp only [sepConj_assoc, sepExists_sepConj_left]
        refine sepExists_mono fun paOut => sepExists_mono fun saOut => ?_
        have hp1 : (⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
            RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo curPtr dq rest ∗ ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
            MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut ∗
            ptsTo dataPtr dq (bs.take (bs.length - rest.length))) =
            (⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
             RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
             ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
             (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗ ptsTo curPtr dq rest) ∗
             ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
             MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut) := by sep_perm
        rw [hp1, ← hsplit]
        refine pure_sepConj_elim_left fun ⟨hpaO, hsaO⟩ =>
          pure_sepConj_intro_left ⟨by omega, by omega, by omega, by omega⟩
            (by dsimp only [mkMallocngIfaceGib2]; sep_frame)
}

/-- Pooled `Deser4State` `ProtoDeser4LoopIface` on `mkMallocngIfaceGib2` under `FILE_CAP`. -/
@[expose] def ProtoDeser4LoopIface.ofDeser4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (bsLen subStack paFloor saFloor okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat)
    (hbs_cap : bsLen ≤ FILE_CAP)
    (hsub : 21760 ≤ subStack)
    (hpa_floor : 1085440 ≤ paFloor) (hsa_floor : 64 ≤ saFloor)
    (hpa_ok : okPhysOut ≤ paFloor + 2139236) (hsa_ok : okSlotsOut ≤ saFloor + 4)
    (hpa_err : errPhysOut + mallocPhysCost 72 + mallocPhysCost 128 ≤ paFloor)
    (hsa_err : errSlotsOut + 64 ≤ saFloor)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none) :
    ProtoDeser4LoopIface ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
      bsLen subStack okPhysOut okSlotsOut errPhysOut errSlotsOut :=
  (ProtoDeser4LoopIface.ofDeser4_laws hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    bsLen subStack paFloor saFloor okPhysOut okSlotsOut errPhysOut errSlotsOut
    hbs_cap hsub hpa_floor hsa_floor hpa_ok hsa_ok hpa_err hsa_err
    hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen).toIface

#derive_code_word_tree LibsignalBinary.Generated.Protocol.rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

end LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs

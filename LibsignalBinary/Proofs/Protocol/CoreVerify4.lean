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
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.VDecV2Base
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoIdentityKeyPairTryFromDecomp
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CoreVerify4a

/-!
# `P002` `IdentityKeyPair::try_from` Unified VDec V2 Verification (`Protocol.CoreVerify4`)

Proves the backend-parametric `0-sorry` VDec V2 theorem `identity_key_pair_try_from_gen_atom_ok`
over `GeneratedLean.VDec.ProtoIdentityKeyPairTryFromDecomp` (shared by both worst-case
`MallocngIface` here and `.gib2` pooled `Deser2State` in `Protocol.PoolAlloc4f4`) and exports
all `identity_key_pair_try_from_*` contracts in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails SepPersistent SepProp
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  bupd_intro bupd_mono bupd_frame_r
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ABI.V2 (
  AtomVeneersLoaded CallSig CallSpec FnSpecAt atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk_ofAbiSpec
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (IdentityKey PrivateKey PublicKey SignalProtocolError)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes recursionLimit skipField)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure decodeFieldsLoop skipUnknown)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolPlacementCore maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt IdentityKeyPairAt PrivateKeyAt PublicKeyAt
  ProstDecodeErrorBoxOwn ProstDecodeErrorInnerOwn ProstKindNonOwning ProstStackEntry
  RustVecU8Own SignalProtocolErrorOwn speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  DecodeVarintSlowPost MaxLogOffCtx ProtocolExtSpqr ProtocolExtWire SliceRefOwn
  decodeVarintSlowCallSpec invalidVarintKindWord
  prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn publicKeyDeserializeSpec public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  drop_glue_decode_error_box_atom_ok dropGlueDecodeErrorBoxSpec freeBlockNoRefundSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own ProtocolProstPrimitives
  bytesMergeStepPhys decodeVarintSliceAtom decodeVarintSliceSpec
  prostBytesMergeVecAtom prostBytesMergeVecSpec prostSkipFieldAtom prostSkipFieldSpec
  prostDecodeErr0Own_peek_nz
)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (
  DecodeVarintSlowOk decodeVarintSlowOk_of_spqr
)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  bv64_ofNat_sub cursor_advance_bound cursor_chain_ptr
  decodeFieldsLoop_fuel_irrel decodeVarintAux_suffix decodeVarint_cons_bit7_false
  decodeVarint_none_of_varintSlow_none drop_chain
  mergeBytes_some_suffix prostBytesMergeStepPhys_le prostCost72_bounds
  prostDecodeErr0Own_to_box4 prostDecodeErrInner_to_box4 prostDecodeSubStack
  prostDecodeSubStack_bounds prostKindNonOwning_of_word prostLoopPhys prostLoopSlots
  prostLoop_le_budget prostPush0_facts ptsTo_split_at_drop ptsTo_split_last_at_m1
  signExtend32_ze64_bit31 signExtend64_bit63 skipField_some_suffix suffix_of_drop_k varintSlow_some_iff
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (
  IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS IDKP_TRY_FROM_STACK
  IdentityKeyPairResultOwn identityKeyPairTryFromAtom
  identityKeyPairTryFromFixedSpec identityKeyPairTryFromSpec identityKeyPairTryFromSym
  dealloc_no_refund_in_runtime_ctx deserializePrivateKey idkp_spe_copy_pack ofNat64_eq_zero_iff
  tryFromIdentityKeyPair
)
open LibsignalBinary.Proofs.Protocol.CoreVerify4a (
  wt_ofNat64_trunc8 tag_ze64_trunc32 idkp_err_of_decode_none
)
open LibsignalBinary.Proofs.Protocol.VDecV2Base (
  g0 g1 g2 g3 g4 g5 gs2 v2Cfg v2CheckCall
  ptsTo_forget_u64 ptsTo_forget_bytes ptsTo_forget_cursor ptsToU64_zero_split ptsToU64_one_split
)
open GeneratedLean.VDec.ProtoIdentityKeyPairTryFromDecomp (
  protoIdentityKeyPairTryFromMachCFG protoIdentityKeyPairTryFromHints
  protoIdentityKeyPairTryFromIR protoIdentityKeyPairTryFrom_decompiled
)
open VDec.Lift (FrameLayout)
open VDec.IR (AllocaId Val)
open VDec.V2 (wpBlock liftFn_abiCallOk_decompiled_withMaxCalleeStack)

attribute [local irreducible]
  prostDecodeSubStack bytesMergeStepPhys decodeFieldsLoop skipField
  RustVecU8Own IdentityKeyPairResultOwn ProstDecodeErr0Own
  ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn

/-! ## 1. Loop Backend Interface (Unifies Worst-Case & `.gib2` Pooled Decode Loops) -/

@[expose] def idkpErrHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physMin slotsMin : Nat) : SepProp :=
  ∃ₛ pa sa : Nat, ⌜physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗ m.Heap pa sa

@[expose] def idkpErrPushHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physMin slotsMin : Nat) : SepProp :=
  ∃ₛ pa sa : Nat,
    ⌜2200000 ≤ pa ∧ 36 ≤ sa ∧ physMin ≤ pa - 2200000 ∧ slotsMin ≤ sa - 36⌝ ∗ m.Heap pa sa

@[expose] def idkpVarintSliceSpec (block : BitVec 64 → Nat → SepProp)
    (heapOk heapErr : SepProp) (sretPtr dataPtr : BitVec 64)
    (dq : Dfrac) (cur : List (BitVec 8)) (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dataPtr ∧ rb.x2 = BitVec.ofNat 64 cur.length ∧
      (∃ hne : cur ≠ [], 11 ≤ cur.length ∨ (cur.getLast hne).getLsbD 7 = false) ∧
      cur.length ≤ FILE_CAP ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      dataPtr.toNat + cur.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo dataPtr dq cur ∗ heapOk
  post := fun _ _ =>
    ptsTo dataPtr dq cur ∗
    match decodeVarint cur with
    | some (val, rest) =>
      ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full val ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (cur.length - rest.length)) ∗ heapOk
    | none =>
      ∃ₛ (errPtr : BitVec 64) (pad8 : List (BitVec 8)),
        ⌜pad8.length = 8⌝ ∗
        ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full errPtr ∗
        ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own block errPtr ∗ heapErr

@[expose] def idkpSkipFieldSpec (block : BitVec 64 → Nat → SepProp)
    (heapOk heapErr : SepProp) (wt : WireType) (tag : BitVec 32)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (rest : List (BitVec 8)) (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1.truncate 32 = tag ∧
      rb.x2 = bufPtrPtr ∧ rb.x3 = BitVec.ofNat 64 recursionLimit ∧
      rest.length ≤ FILE_CAP⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr rest ∗ ptsTo dataPtr dq rest ∗ heapOk
  post := fun _ rb' =>
    ptsTo dataPtr dq rest ∗
    match skipField (2 * rest.length + 2) recursionLimit tag.toNat wt rest with
    | some nextBs =>
      ⌜rb'.x0 = 0#64⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗ heapOk
    | none =>
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ProstDecodeErr0Own block rb'.x0 ∗ heapErr

@[expose] def idkpBytesMergeSpec {S : Type} (Inv : S → Nat → Prop)
    (VecF VecO : S → BitVec 64 → List (BitVec 8) → SepProp) (Heap : S → SepProp)
    (block : BitVec 64 → Nat → SepProp) (heapErrPush : SepProp) (s : S)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs rest : List (BitVec 8)) (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      rest.length ≤ FILE_CAP⌝ ∗
    VecF s vecPtr oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr rest ∗
    ptsTo dataPtr dq rest ∗ Heap s
  post := fun _ rb' =>
    match mergeBytes wt rest with
    | some (valBs, nextBs) =>
      ∃ₛ s' : S,
        ⌜rb'.x0 = 0#64 ∧ Inv s' nextBs.length ∧ VecO s' = VecO s⌝ ∗
        VecF s' vecPtr valBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
        ptsTo dataPtr dq rest ∗ Heap s'
    | none =>
      RustVecU8Own block vecPtr .full oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq rest ∗ ProstDecodeErr0Own block rb'.x0 ∗ heapErrPush

structure IdkpLoopBackend {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physMin slotsMin subStack : Nat) where
  S : Type
  IsInit : S → Prop
  Inv : S → Nat → Prop
  Vec1 : S → BitVec 64 → List (BitVec 8) → SepProp
  Vec2 : S → BitVec 64 → List (BitVec 8) → SepProp
  Heap : S → SepProp
  enter : m.Heap physAvail slotsAvail ⊢ ∃ₛ s : S, ⌜Inv s bs.length ∧ IsInit s⌝ ∗ Heap s
  init_vec1 : ∀ {s p}, IsInit s → p.toNat + 24 ≤ 2 ^ 64 →
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
    Vec1 s p []
  init_vec2 : ∀ {s p}, IsInit s → p.toNat + 24 ≤ 2 ^ 64 →
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
    Vec2 s p []
  vec1_to_own : ∀ s p v, Vec1 s p v ⊢ RustVecU8Own m.Block p .full v
  vec2_to_own : ∀ s p v, Vec2 s p v ⊢ RustVecU8Own m.Block p .full v
  inv_shrink : ∀ {s r1 r2}, Inv s r1 → r2 ≤ r1 → Inv s r2
  exit_ok : ∀ s rem, Inv s rem → Heap s ⊢ idkpErrHeap m physMin slotsMin
  exit_from : ∀ s rem, Inv s rem → 1 ≤ rem → Heap s ⊢ idkpErrPushHeap m physMin slotsMin
  varint_slice_ok : ∀ s cur sretPtr dataPtr, Inv s cur.length → 1 ≤ cur.length →
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (idkpVarintSliceSpec m.Block (Heap s) (idkpErrHeap m physMin slotsMin)
        sretPtr dataPtr dqSlice cur subStack)
  varint_slow_ok : ∀ s cur outerPtr sliceCellPtr dataPtr, Inv s cur.length → 1 ≤ cur.length →
    AbiCallOk onExit (pl.symAddr Placement.decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec subStack outerPtr sliceCellPtr dataPtr .full dqSlice cur
        (Heap s) (fun kb bp => ProstDecodeErrorInnerOwn m.Block bp kb 0 [] ∗
          idkpErrHeap m physMin slotsMin))
  skip_field_ok : ∀ s curLen wt tag bufPtrPtr slicePtr dataPtr rest,
    Inv s curLen → rest.length + 1 ≤ curLen →
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (idkpSkipFieldSpec m.Block (Heap s) (idkpErrHeap m physMin slotsMin)
        wt tag bufPtrPtr slicePtr dataPtr dqSlice rest subStack)
  bytes_merge_1_ok : ∀ s curLen wt vecPtr bufPtrPtr slicePtr dataPtr oldBs rest,
    Inv s curLen → rest.length + 1 ≤ curLen →
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (idkpBytesMergeSpec Inv Vec1 Vec2 Heap m.Block (idkpErrPushHeap m physMin slotsMin)
        s wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest subStack)
  bytes_merge_2_ok : ∀ s curLen wt vecPtr bufPtrPtr slicePtr dataPtr oldBs rest,
    Inv s curLen → rest.length + 1 ≤ curLen →
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (idkpBytesMergeSpec Inv Vec2 Vec1 Heap m.Block (idkpErrPushHeap m physMin slotsMin)
        s wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest subStack)

/-! ## 2. Pure & Spatial Helpers -/

private def VecBufOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8)) : SepProp :=
  ptsTo ptr .full v ∗
  (if cap = 0 then emp else ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block ptr cap)

private theorem vecBufOwn_split (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8)) :
    VecBufOwn block ptr cap v =
      (ptsTo ptr .full v ∗
       (if cap = 0 then emp else ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block ptr cap)) := rfl

private theorem vecBufOwn_add_empty (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (P : SepProp) : P ⊢ P ∗ VecBufOwn block ptr 0 [] := by
  dsimp only [VecBufOwn]; simp only [↓reduceIte, ptsTo_nil]; sep_perm

private theorem vecBufOwn_of_rustVec (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8)) (hle : v.length ≤ cap) :
    (if cap = 0 then emp else ptsTo ptr .full v ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block ptr cap else emp)) ⊢
    VecBufOwn block ptr cap v := by
  dsimp only [VecBufOwn]
  by_cases hc : cap = 0
  · subst hc; have hv : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hv; simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; exact Entails.rfl

private theorem vecBufOwn_clear (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    VecBufOwn block ptr cap v ⊢
      |==> (if cap = 0 then emp else ptsToUninit ptr cap ∗ block ptr cap) := by
  dsimp only [VecBufOwn]
  by_cases hc : cap = 0
  · subst hc; have hv : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hv; simp only [↓reduceIte, ptsTo_nil]; exact Entails.trans (by sep_perm) (bupd_intro _)
  · simp only [hc, ↓reduceIte]
    have hm : (ptsToUninit ptr v.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
        ptsToUninit ptr cap := by
      have hu := ptsToUninit_add (addr := ptr) (m := v.length) (n := cap - v.length) (by omega)
      rw [show v.length + (cap - v.length) = cap by omega] at hu; exact Entails.of_eq hu.symm
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr v))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    exact Entails.trans (by sep_perm) (sepConj_mono_left (block ptr cap) hm)

private theorem pubKeyDeser_exhaustive (bs : List (BitVec 8)) :
    PublicKey.deserialize bs = .error .noKeyTypeIdentifier ∨
    (∃ t, PublicKey.deserialize bs = .error (.badKeyType t)) ∨
    (∃ n, PublicKey.deserialize bs = .error (.badKeyLength n)) ∨
    (∃ pk, PublicKey.deserialize bs = .ok pk) := by
  unfold PublicKey.deserialize
  cases bs with
  | nil => exact Or.inl rfl
  | cons t rest =>
    dsimp only
    by_cases ht : t ≠ CryptoGames.LibsignalSession.djbType
    · simp [ht]
    · simp only [ht, ↓reduceIte]; by_cases h32 : 32 ≤ rest.length <;> simp [h32]

private theorem clampScalar_toList_split (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    (CryptoGames.Ratchet.clampScalar ⟨bs, h32⟩).toList =
      [bs[0]'(by omega) &&& 0xf8#8] ++ (bs.drop 1).take 30 ++ [(bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8] := by
  apply List.ext_getElem
  · simp [h32]
  · intro i hi1 _
    have hi32 : i < 32 := by simpa using hi1
    simp only [CryptoGames.Ratchet.clampScalar, List.Vector.set, List.Vector.get]
    rcases i with _ | i'
    · simp [List.getElem_set_ne, List.getElem_set_self]
    · by_cases h31 : i' = 30
      · subst h31; simp [List.getElem_set_self, h32]
      · have hlt : i' < 30 := by omega
        simp [List.getElem_set_ne (by omega : 31 ≠ i' + 1),
          List.getElem_set_ne (by omega : 0 ≠ i' + 1), hlt, h32]

private theorem drop_take_split (bs : List (BitVec 8)) (a b : Nat) :
    (bs.drop a).take b ++ bs.drop (a + b) = bs.drop a := by
  rw [← List.drop_drop, List.take_append_drop]

private theorem drop_singleton_split (bs : List (BitVec 8)) (k : Nat) (hk : k < bs.length) :
    [bs[k]] ++ bs.drop (k + 1) = bs.drop k := by
  have h1 := List.take_append_drop 1 (bs.drop k)
  rw [List.drop_drop, List.take_one_drop_eq_of_lt_length hk] at h1
  exact h1

private theorem ptsTo_split32_pk (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU8 (p + 8#64) .full (bs[8]'(by omega)) ∗
       ptsToU32 (p + 9#64) .full (word32OfBytesLE bs 9) ∗ ptsToU16 (p + 13#64) .full (word16OfBytesLE bs 13) ∗
       ptsToU64 (p + 15#64) .full (word64OfBytesLE bs 15) ∗ ptsToU64 (p + 23#64) .full (word64OfBytesLE bs 23) ∗
       ptsToU8 (p + 31#64) .full (bs[31]'(by omega))) := by
  unfold ptsToU64 ptsToU32 ptsToU16 ptsToU8
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  have hcat : bs = (bs.drop 0).take 8 ++ ([bs[8]'(by omega)] ++ ((bs.drop 9).take 4 ++
      ((bs.drop 13).take 2 ++ ((bs.drop 15).take 8 ++ ((bs.drop 23).take 8 ++ [bs[31]'(by omega)]))))) := by
    have h31 : [bs[31]'(by omega)] = bs.drop 31 := by
      have h := drop_singleton_split bs 31 (by omega)
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at h; exact h
    rw [h31, drop_take_split, drop_take_split, drop_take_split, drop_take_split,
      drop_singleton_split bs 8 (by omega), drop_take_split]; rfl
  conv_lhs => rw [hcat]
  repeat rw [ptsTo_append (by simp [h32])]
  simp [h32, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_split32_priv (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs[0]'(by omega)) ∗ ptsToU32 (p + 1#64) .full (word32OfBytesLE bs 1) ∗
       ptsToU32 (p + 5#64) .full (word32OfBytesLE bs 5) ∗ ptsToU32 (p + 9#64) .full (word32OfBytesLE bs 9) ∗
       ptsToU16 (p + 13#64) .full (word16OfBytesLE bs 13) ∗ ptsToU128 (p + 15#64) .full (word128OfBytesLE bs 15) ∗
       ptsToU8 (p + 31#64) .full (bs[31]'(by omega))) := by
  unfold ptsToU128 ptsToU32 ptsToU16 ptsToU8
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), AtomSep.Pure.leBytes16_word16OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  have hcat : bs = [bs[0]'(by omega)] ++ ((bs.drop 1).take 4 ++ ((bs.drop 5).take 4 ++
      ((bs.drop 9).take 4 ++ ((bs.drop 13).take 2 ++ ((bs.drop 15).take 16 ++ [bs[31]'(by omega)]))))) := by
    have h31 : [bs[31]'(by omega)] = bs.drop 31 := by
      have h := drop_singleton_split bs 31 (by omega)
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at h; exact h
    rw [h31, drop_take_split, drop_take_split, drop_take_split, drop_take_split, drop_take_split,
      drop_singleton_split bs 0 (by omega)]; rfl
  conv_lhs => rw [hcat]
  repeat rw [ptsTo_append (by simp [h32])]
  simp [h32, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_join32_clamped (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    (ptsToU8 p .full (bs[0]'(by omega) &&& 0xf8#8) ∗ ptsToU32 (p + 1#64) .full (word32OfBytesLE bs 1) ∗
     ptsToU32 (p + 5#64) .full (word32OfBytesLE bs 5) ∗ ptsToU32 (p + 9#64) .full (word32OfBytesLE bs 9) ∗
     ptsToU16 (p + 13#64) .full (word16OfBytesLE bs 13) ∗ ptsToU128 (p + 15#64) .full (word128OfBytesLE bs 15) ∗
     ptsToU8 (p + 31#64) .full ((bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8)) =
    ptsTo p .full (CryptoGames.Ratchet.clampScalar ⟨bs, h32⟩).toList := by
  rw [clampScalar_toList_split bs h32]; unfold ptsToU128 ptsToU32 ptsToU16 ptsToU8
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), AtomSep.Pure.leBytes16_word16OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  have hmid : (bs.drop 1).take 30 = (bs.drop 1).take 4 ++ ((bs.drop 5).take 4 ++
      ((bs.drop 9).take 4 ++ ((bs.drop 13).take 2 ++ (bs.drop 15).take 16))) := by
    have h15 : (bs.drop 15).take 16 ++ bs.drop 31 = bs.drop 15 := drop_take_split bs 15 16
    have h1 : (bs.drop 1).take 30 ++ bs.drop 31 = bs.drop 1 := drop_take_split bs 1 30
    have h2 : ((bs.drop 1).take 4 ++ ((bs.drop 5).take 4 ++ ((bs.drop 9).take 4 ++
        ((bs.drop 13).take 2 ++ (bs.drop 15).take 16)))) ++ bs.drop 31 = bs.drop 1 := by
      simp only [List.append_assoc, h15]
      rw [drop_take_split bs 13 2, drop_take_split bs 9 4, drop_take_split bs 5 4, drop_take_split bs 1 4]
    exact List.append_cancel_right (h1.trans h2.symm)
  rw [hmid, List.append_assoc]; repeat rw [ptsTo_append (by simp [h32])]
  simp [h32, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsToU64_join {p q : BitVec 64} {v : BitVec 64} (bs : List (BitVec 8))
    (hp : p + 8#64 = q) (hb : 8 + bs.length ≤ 2 ^ 64) :
    (ptsToU64 p .full v ∗ ptsTo q .full bs) = ptsTo p .full (leBytes64 v ++ bs) := by
  unfold ptsToU64; rw [← hp, ptsTo_append (by simp; omega), AtomSep.Pure.leBytes64_length]

private theorem idkp_mergeField_le :
    ∀ (st st' : IdentityKeyPairStructure) (tag : Nat) (wt : WireType) (b next : List (BitVec 8)),
      IdentityKeyPairStructure.mergeField st tag wt b = some (st', next) → next.length ≤ b.length := by
  intro st st' tag wt b next hm
  unfold IdentityKeyPairStructure.mergeField skipUnknown at hm
  split at hm
  · cases h : mergeBytes wt b with
    | none => simp [h] at hm
    | some p => simp [h] at hm; rcases hm with ⟨_, rfl⟩; have := mergeBytes_some_suffix h; omega
  · cases h : mergeBytes wt b with
    | none => simp [h] at hm
    | some p => simp [h] at hm; rcases hm with ⟨_, rfl⟩; have := mergeBytes_some_suffix h; omega
  · cases h : skipField (2 * b.length + 2) recursionLimit tag wt b with
    | none => simp [h] at hm
    | some r => simp [h] at hm; rcases hm with ⟨_, rfl⟩; exact (skipField_some_suffix _ _ _ _ _ _ h).1

private theorem idkp_decodeFieldsLoop_step {curBs rest nextBs : List (BitVec 8)}
    {st st' : IdentityKeyPairStructure} {tag : Nat} {wt : WireType}
    (hne : 1 ≤ curBs.length)
    (hdk : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = some ((tag, wt), rest))
    (hmf : IdentityKeyPairStructure.mergeField st tag wt rest = some (st', nextBs))
    (hnext_lt : nextBs.length < curBs.length) :
    decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs := by
  cases curBs with
  | nil => simp at hne
  | cons _ tl =>
    simp only [List.length_cons, decodeFieldsLoop, hdk, hmf]
    exact decodeFieldsLoop_fuel_irrel IdentityKeyPairStructure.mergeField idkp_mergeField_le
      tl.length nextBs.length nextBs st' (by simp at hnext_lt; omega) (Nat.le_refl _)

private theorem clamp_lo_trunc (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 0xf8#32) = b &&& 0xf8#8 := by revert b; decide

private theorem clamp_hi_bfm (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (evalBitfield RegWidth.W32 BitfieldOp.BFM (BitVec.zeroExtend 64 64#32)
        (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) 0 5))) = (b &&& 0x7f#8) ||| 0x40#8 := by
  revert b; decide

private theorem uninit_split_2 (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
  ptsToUninit_add h

private theorem uninit72_split_spe (p : BitVec 64) :
    ptsToUninit p 72 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 8 ∗
       ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 32 ∗ ptsToUninit (p + 56#64) 16) := by
  rw [ptsToUninit_add (m := 1) (n := 71) (by decide), ptsToUninit_add (m := 7) (n := 64) (by decide),
      ptsToUninit_add (m := 8) (n := 56) (by decide), ptsToUninit_add (m := 8) (n := 48) (by decide),
      ptsToUninit_add (m := 32) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit72_split_spe_pair (p : BitVec 64) :
    ptsToUninit p 72 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 8 ∗
       ptsToUninit (p + 8#64 + 8#64) 8 ∗ ptsToUninit (p + 24#64) 32 ∗ ptsToUninit (p + 56#64) 16) := by
  rw [uninit72_split_spe p, show p + 8#64 + 8#64 = p + 16#64 by bv_omega]

private theorem uninit72_split_ok (p : BitVec 64) :
    ptsToUninit p 72 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 8 ∗ ptsToUninit (p + 9#64) 1 ∗
       ptsToUninit (p + 10#64) 4 ∗ ptsToUninit (p + 14#64) 2 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 1 ∗ ptsToUninit (p + 33#64) 1 ∗
       ptsToUninit (p + 34#64) 4 ∗ ptsToUninit (p + 38#64) 4 ∗ ptsToUninit (p + 42#64) 4 ∗
       ptsToUninit (p + 46#64) 2 ∗ ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 1 ∗
       ptsToUninit (p + 65#64) 7) := by
  rw [ptsToUninit_add (m := 1) (n := 71) (by decide), ptsToUninit_add (m := 8) (n := 63) (by decide),
      ptsToUninit_add (m := 1) (n := 62) (by decide), ptsToUninit_add (m := 4) (n := 58) (by decide),
      ptsToUninit_add (m := 2) (n := 56) (by decide), ptsToUninit_add (m := 8) (n := 48) (by decide),
      ptsToUninit_add (m := 8) (n := 40) (by decide), ptsToUninit_add (m := 1) (n := 39) (by decide),
      ptsToUninit_add (m := 1) (n := 38) (by decide), ptsToUninit_add (m := 4) (n := 34) (by decide),
      ptsToUninit_add (m := 4) (n := 30) (by decide), ptsToUninit_add (m := 4) (n := 26) (by decide),
      ptsToUninit_add (m := 2) (n := 24) (by decide), ptsToUninit_add (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := p + 64#64) (m := 1) (n := 7) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit128_split_entry (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8 ∗
       ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗ ptsToUninit (p + 48#64) 8 ∗
       ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗ ptsToUninit (p + 72#64) 8 ∗
       ptsToUninit (p + 80#64) 48) := by
  rw [ptsToUninit_add (m := 16) (n := 112) (by decide), ptsToUninit_add (m := 8) (n := 104) (by decide),
      ptsToUninit_add (m := 8) (n := 96) (by decide), ptsToUninit_add (m := 8) (n := 88) (by decide),
      ptsToUninit_add (m := 8) (n := 80) (by decide), ptsToUninit_add (m := 8) (n := 72) (by decide),
      ptsToUninit_add (m := 8) (n := 64) (by decide), ptsToUninit_add (m := 8) (n := 56) (by decide),
      ptsToUninit_add (m := 8) (n := 48) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit128_split_val (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 80 ∗ ptsToUninit (p + 80#64) 40 ∗ ptsToUninit (p + 120#64) 8) := by
  rw [ptsToUninit_add (m := 80) (n := 48) (by decide), ptsToUninit_add (m := 40) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit80_split_priv (p : BitVec 64) :
    ptsToUninit p 80 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 4 ∗
       ptsToUninit (p + 12#64) 2 ∗ ptsToUninit (p + 14#64) 66) := by
  rw [ptsToUninit_add (m := 1) (n := 79) (by decide), ptsToUninit_add (m := 7) (n := 72) (by decide),
      ptsToUninit_add (m := 4) (n := 68) (by decide), ptsToUninit_add (m := 2) (n := 66) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit48_split_8_8_32 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by
  rw [ptsToUninit_add (m := 8) (n := 40) (by decide), ptsToUninit_add (m := 8) (n := 32) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToU64_forget_both (p : BitVec 64) (a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) ⊢ |==> ptsToUninit p 16 := by
  iStart as [ha hb]
  iMod (ptsTo_forget_u64 p a) with [ha] as ua
  iMod (ptsTo_forget_u64 (p + 8#64) b) with [hb] as ub
  iModIntro; iDestruct (Entails.of_eq (uninit_split_2 p 8 8 (by decide)).symm) with [ua ub] as u
  iExact u

private theorem rustVec_hdr_forget (p c ptr l : BitVec 64) :
    (ptsToU64 p .full c ∗ ptsToU64 (p + 8#64) .full ptr ∗ ptsToU64 (p + 16#64) .full l) ⊢
      |==> ptsToUninit p 24 := by
  iStart as [hc [hp hl]]
  iMod (ptsToU64_forget_both p c ptr) with [hc hp] as u16
  iMod (ptsTo_forget_u64 (p + 16#64) l) with [hl] as u8
  iModIntro; iDestruct (Entails.of_eq (uninit_split_2 p 16 8 (by decide)).symm) with [u16 u8] as u
  iExact u

/-! ## 3. Shared VDec V2 Context & Modular Block Lemmas (`B0..B57`) -/

private structure IdkpCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  m : MallocngIface onExit pl
  sretPtr : BitVec 64
  slicePtr : BitVec 64
  dqSlice : Dfrac
  bs : List (BitVec 8)
  physAvail : Nat
  slotsAvail : Nat
  physMin : Nat
  slotsMin : Nat
  subStack : Nat
  ab : AllocaId → BitVec 64
  hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64
  hab1 : (ab 1).toNat + 8 ≤ 2 ^ 64
  hsret_bd : sretPtr.toNat + 72 ≤ 2 ^ 64
  hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64
  hbs_cap : bs.length ≤ FILE_CAP
  hst : prostDecodeSubStack m ≤ subStack
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hcore : ctx ⊢ ProtocolCoreCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hlog : ctx ⊢ MaxLogOffCtx pl
  hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0
  hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64
  hwire : ProtocolExtWire onExit pl ctx m
  B : IdkpLoopBackend ctx m dqSlice bs physAvail slotsAvail physMin slotsMin subStack

private abbrev idkpTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : IdkpCtx onExit pl ctx) : List Val → SepProp :=
  fun _ =>
    ∃ₛ pa sa : Nat, ⌜c.physMin ≤ pa ∧ c.slotsMin ≤ sa⌝ ∗
      IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa

private abbrev idkpPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : IdkpCtx onExit pl ctx) : List Val → SepProp :=
  fun rv => idkpTailPost c rv ∗ (ptsToUninit (c.ab 0) 128 ∗ ptsToUninit (c.ab 1) 8 ∗ emp)

private abbrev IdkpCtx.wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : IdkpCtx onExit pl ctx)
    (blk : Nat) (args : List Val) : SepProp :=
  wpBlock onExit
    (v2Cfg pl protoIdentityKeyPairTryFromMachCFG protoIdentityKeyPairTryFromHints c.subStack)
    protoIdentityKeyPairTryFromIR c.ab (idkpPost c) blk args (idkpTailPost c)

local macro "wp_steps_norm" : tactic => `(tactic| (
  wp_steps
  repeat (
    (first
      | rw [show BitVec.ofNat 64 (128 + 18446744073709551568) = 80#64 from rfl]
      | rw [show BitVec.ofNat 64 (128 + 18446744073709551569) = 81#64 from rfl]
      | rw [show BitVec.ofNat 64 (128 + 18446744073709551576) = 88#64 from rfl]
      | rw [show BitVec.ofNat 64 (128 + 18446744073709551577) = 89#64 from rfl]
      | rw [show BitVec.ofNat 64 (128 + 18446744073709551578) = 90#64 from rfl]
      | rw [show BitVec.ofNat 64 (128 + 18446744073709551582) = 94#64 from rfl]
      | rw [show BitVec.ofNat 64 (128 + 18446744073709551584) = 96#64 from rfl]
      | rw [show BitVec.ofNat 64 (128 + 18446744073709551600) = 112#64 from rfl])
    wp_steps)))

local macro "wp_pair_at" addr:term : tactic => `(tactic| (
  generalize hpair_addr_tmp : $addr = p_pair_tmp
  wp_steps
  subst hpair_addr_tmp))

private theorem uninit128_join_nk (p : BitVec 64) :
    (ptsToUninit p 80 ∗ ptsToUninit (p + 80#64) 1 ∗ ptsToUninit (p + 80#64 + 1#64) 7 ∗
     ptsToUninit (p + 88#64) 1 ∗ ptsToUninit (p + 89#64) 1 ∗ ptsToUninit (p + 90#64) 6 ∗
     ptsToUninit (p + 80#64 + 16#64) 24 ∗ ptsToUninit (p + 120#64) 8) = ptsToUninit p 128 := by
  symm
  rw [ptsToUninit_add (m := 80) (n := 48) (by decide), ptsToUninit_add (m := 1) (n := 47) (by decide),
      ptsToUninit_add (m := 7) (n := 40) (by decide), ptsToUninit_add (m := 1) (n := 39) (by decide),
      ptsToUninit_add (m := 1) (n := 38) (by decide), ptsToUninit_add (m := 6) (n := 32) (by decide),
      ptsToUninit_add (m := 24) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit128_join_bt (p : BitVec 64) :
    (ptsToUninit p 80 ∗ ptsToUninit (p + 80#64) 1 ∗ ptsToUninit (p + 80#64 + 1#64) 7 ∗
     ptsToUninit (p + 88#64) 1 ∗ ptsToUninit (p + 89#64) 1 ∗
     ptsToUninit (p + 80#64 + 10#64) 30 ∗ ptsToUninit (p + 120#64) 8) = ptsToUninit p 128 := by
  symm
  rw [ptsToUninit_add (m := 80) (n := 48) (by decide), ptsToUninit_add (m := 1) (n := 47) (by decide),
      ptsToUninit_add (m := 7) (n := 40) (by decide), ptsToUninit_add (m := 1) (n := 39) (by decide),
      ptsToUninit_add (m := 1) (n := 38) (by decide), ptsToUninit_add (m := 30) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit128_join_bl (p : BitVec 64) :
    (ptsToUninit p 80 ∗ ptsToUninit (p + 80#64) 1 ∗ ptsToUninit (p + 80#64 + 1#64) 7 ∗
     ptsToUninit (p + 88#64) 1 ∗ ptsToUninit (p + 89#64) 1 ∗ ptsToUninit (p + 90#64) 6 ∗
     ptsToUninit (p + 80#64 + 16#64) 8 ∗ ptsToUninit (p + 80#64 + 24#64) 16 ∗
     ptsToUninit (p + 120#64) 8) = ptsToUninit p 128 := by
  symm
  rw [ptsToUninit_add (m := 80) (n := 48) (by decide), ptsToUninit_add (m := 1) (n := 47) (by decide),
      ptsToUninit_add (m := 7) (n := 40) (by decide), ptsToUninit_add (m := 1) (n := 39) (by decide),
      ptsToUninit_add (m := 1) (n := 38) (by decide), ptsToUninit_add (m := 6) (n := 32) (by decide),
      ptsToUninit_add (m := 8) (n := 24) (by decide), ptsToUninit_add (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit128_join_ok (p : BitVec 64) :
    (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 4 ∗
     ptsToUninit (p + 12#64) 2 ∗ ptsToUninit (p + 14#64) 66 ∗
     ptsToUninit (p + 80#64) 1 ∗ ptsToUninit (p + 80#64 + 1#64) 32 ∗
     ptsToUninit (p + 80#64 + 33#64) 7 ∗ ptsToUninit (p + 120#64) 8) = ptsToUninit p 128 := by
  symm
  rw [ptsToUninit_add (m := 1) (n := 127) (by decide), ptsToUninit_add (m := 7) (n := 120) (by decide),
      ptsToUninit_add (m := 4) (n := 116) (by decide), ptsToUninit_add (m := 2) (n := 114) (by decide),
      ptsToUninit_add (m := 66) (n := 48) (by decide), ptsToUninit_add (m := 1) (n := 47) (by decide),
      ptsToUninit_add (m := 32) (n := 15) (by decide), ptsToUninit_add (m := 7) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

section Blocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

set_option hygiene false in
local macro "v2_call_idkp" sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max
    " stack " hst:tactic : tactic => `(tactic|
  v2_call_abi protoIdentityKeyPairTryFromMachCFG protoIdentityKeyPairTryFromHints c.subStack
    $sym $aLocs $rLocs $abi $hok stack $hst)

private theorem b53_ret (c : IdkpCtx onExit pl ctx) (pa sa : Nat) (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 128 ∗ ptsToUninit (c.ab 1) 8 ∗
      IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢ c.wp 53 [] := by
  iStart as [#hctx [ha0 [ha1 [hres [hsl hheap]]]]]
  wp_ret_raw
  dsimp only [idkpPost, idkpTailPost]
  iSplitR [ha0 ha1]
  · iExists pa; iExists sa; iSplitL []; · iPureIntro; exact ⟨hpa, hsa⟩
    iFrame!
  · iFrame!

private theorem b51_free (c : IdkpCtx onExit pl ctx) (privPtr : BitVec 64) (privCap pa sa : Nat)
    (hc63 : privCap < 2 ^ 63) (hne : privPtr ≠ 0#64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 128 ∗ ptsToUninit (c.ab 1) 8 ∗
      (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ c.m.Block privPtr privCap) ∗
      IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 51 [.i64 (BitVec.ofNat 64 privCap), .i64 privPtr] := by
  iStart as [#hctx [ha0 [ha1 [hpriv [hres [hsl hheap]]]]]]
  wp_steps
  by_cases hc : privCap = 0
  · subst hc; simp only [↓reduceIte]; wp_branch hb
    · iApply (b53_ret c pa sa hpa hsa); iFrame!
    · exfalso; simp at hb
  · simp only [hc, ↓reduceIte]; wp_branch hb
    · exfalso; exact hc ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hb))
    · wp_steps
      have hsb := prostDecodeSubStack_bounds c.m
      v2_call_idkp 1 g3 g0 (freeBlockNoRefundSpec c.m.Heap c.m.Block privPtr privCap pa sa c.m.freeStackNeed)
        (dealloc_no_refund_in_runtime_ctx c.m privPtr privCap pa sa c.hpl c.hrt c.hm)
        stack (have := c.hst; dsimp [freeBlockNoRefundSpec]; omega)
      iDestruct hpriv as [hu hblk]
      iSplitR [ha0 ha1 hres hsl]
      · dsimp only [freeBlockNoRefundSpec]; iSplitL []; · iPureIntro; exact ⟨rfl, hne⟩
        iFrame!
      iIntros hheap; dsimp only [freeBlockNoRefundSpec]; wp_jump; iApply (b53_ret c pa sa hpa hsa); iFrame!

private theorem b50_free (c : IdkpCtx onExit pl ctx) (pubPtr privPtr : BitVec 64) (pubCap privCap pa sa : Nat)
    (hpPub : pubPtr ≠ 0#64)
    (hcPriv : privCap < 2 ^ 63) (hpPriv : privPtr ≠ 0#64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 128 ∗ ptsToUninit (c.ab 1) 8 ∗
      ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap ∗
      (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ c.m.Block privPtr privCap) ∗
      IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 50 [.i64 pubPtr, .i64 (BitVec.ofNat 64 pubCap), .i64 (BitVec.ofNat 64 privCap), .i64 privPtr] := by
  iStart as [#hctx [ha0 [ha1 [hpu [hpb [hpriv [hres [hsl hheap]]]]]]]]
  wp_steps
  have hsb := prostDecodeSubStack_bounds c.m
  v2_call_idkp 1 g3 g0 (freeBlockNoRefundSpec c.m.Heap c.m.Block pubPtr pubCap pa sa c.m.freeStackNeed)
    (dealloc_no_refund_in_runtime_ctx c.m pubPtr pubCap pa sa c.hpl c.hrt c.hm)
    stack (have := c.hst; dsimp [freeBlockNoRefundSpec]; omega)
  iSplitR [ha0 ha1 hpriv hres hsl]
  · dsimp only [freeBlockNoRefundSpec]; iSplitL []; · iPureIntro; exact ⟨rfl, hpPub⟩
    iFrame!
  iIntros hheap; dsimp only [freeBlockNoRefundSpec]; wp_jump; iApply (b51_free c privPtr privCap pa sa hcPriv hpPriv hpa hsa); iFrame!

private theorem b49_spe (c : IdkpCtx onExit pl ctx) (tag : Nat) (err : SignalProtocolError) (w2 pubPtr privPtr : BitVec 64)
    (pubCap privCap pa sa : Nat) (herr : tryFromIdentityKeyPair c.bs = .error err)
    (htag : DefsLayout.isSpeCopyTag tag = true) (hne23 : tag ≠ 23)
    (hm_err : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → DefsLayout.SpeMatchesModel rv err)
    (hcPub : pubCap < 2 ^ 63) (hpPub : pubPtr ≠ 0#64)
    (hcPriv : privCap < 2 ^ 63) (hpPriv : privPtr ≠ 0#64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 128 ∗ ptsToUninit (c.ab 1) 8 ∗ ptsToUninit c.sretPtr 72 ∗
      (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap) ∗
      (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ c.m.Block privPtr privCap) ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 49 [.i64 c.sretPtr, .i64 (speTagBaseWord + BitVec.ofNat 64 tag), .i64 w2,
        .i64 (BitVec.ofNat 64 pubCap), .i64 (BitVec.ofNat 64 privCap), .i64 pubPtr, .i64 privPtr] := by
  iStart as [#hctx [ha0 [ha1 [hsret [hpub [hpriv [hsl hheap]]]]]]]
  iDestruct (Entails.of_eq (uninit72_split_spe_pair c.sretPtr)) with [hsret] as [h0 [hp7 [hw0 [hw1 [hm32 ht16]]]]]
  iMaterialize hp7 as ⟨%pad7, %hpad7, hp7⟩
  iMaterialize hm32 as ⟨%mid32, %hmid32, hm32⟩
  iMaterialize ht16 as ⟨%tail16, %htail16, ht16⟩
  wp_steps
  rw [show c.sretPtr + BitVec.ofNat 64 (8 + 8) = c.sretPtr + 8#64 + 8#64 by bv_omega]
  wp_pair_at (c.sretPtr + 8#64)
  have h16 : (ptsTo (c.sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) ∗
      ptsTo (c.sretPtr + 8#64 + 8#64) .full (leBytes64 w2)) =
      ptsTo (c.sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w2) :=
    ptsToU64_join (leBytes64 w2) rfl (by simp)
  iDestruct (Entails.of_eq h16) with [hw0 hw1] as hw16
  have hpack := idkp_spe_copy_pack (block := c.m.Block) c.sretPtr w2 tag err pad7 mid32 tail16
    c.hsret_bd hpad7 hmid32 htail16 htag hne23 hm_err
  rw [show BitVec.truncate 8 (1#32 : BitVec 32) = 1#8 from rfl]
  iDestruct (hpack) with [h0 hp7 hw16 hm32 ht16] as hres
  rw [← herr]
  by_cases hcb : pubCap = 0
  · subst hcb; simp only [↓reduceIte]; wp_branch hb
    · iApply (b51_free c privPtr privCap pa sa hcPriv hpPriv hpa hsa); iFrame!
    · exfalso; simp at hb
  · simp only [hcb, ↓reduceIte]; wp_branch hb
    · exfalso; exact hcb ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hb))
    · iDestruct hpub as [hpu hpb]
      iApply (b50_free c pubPtr privPtr pubCap privCap pa sa hpPub hcPriv hpPriv hpa hsa); iFrame!

private theorem b41_err (c : IdkpCtx onExit pl ctx) (errPtr : BitVec 64) (pa sa : Nat)
    (hnone : IdentityKeyPairStructure.decode c.bs = none)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 128 ∗ ptsToUninit (c.ab 1) 8 ∗ ptsToUninit c.sretPtr 72 ∗
      ProstDecodeErrorBoxOwn c.m.Block 4 errPtr ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 41 [.i64 errPtr, .i64 (speTagBaseWord + 9#64), .i64 c.sretPtr] := by
  iStart as [#hctx [ha0 [ha1 [hsret [hbox [hsl hheap]]]]]]
  wp_steps
  have hsb := prostDecodeSubStack_bounds c.m
  v2_call_idkp 5 g1 g0 (dropGlueDecodeErrorBoxSpec c.m.Heap c.m.Block errPtr 4 pa sa c.m.freeStackNeed)
    (drop_glue_decode_error_box_atom_ok c.m errPtr 4 pa sa c.hpl c.halloc c.hrt c.hm)
    stack (have := c.hst; dsimp [dropGlueDecodeErrorBoxSpec]; omega)
  iSplitR [ha0 ha1 hsret hsl]
  · dsimp only [dropGlueDecodeErrorBoxSpec]; iSplitL []; · iPureIntro; exact rfl
    iFrame!
  iIntros hheap
  dsimp only [dropGlueDecodeErrorBoxSpec]
  iDestruct (Entails.of_eq (uninit72_split_spe c.sretPtr)) with [hsret] as [h0 [hp7 [hw0 [hw2 [hm32 ht16]]]]]
  iMaterialize hp7 as ⟨%pad7, %hpad7, hp7⟩
  iMaterialize hw2 as ⟨%w2bs, %hw2bs, hw2⟩
  iMaterialize hm32 as ⟨%mid32, %hmid32, hm32⟩
  iMaterialize ht16 as ⟨%tail16, %htail16, ht16⟩
  wp_steps; wp_jump
  rw [show (speTagBaseWord + 9#64) - 7#64 = speTagBaseWord + 2#64 from rfl,
      show BitVec.truncate 8 (1#32 : BitVec 32) = 1#8 from rfl]
  have hw2_rt : w2bs = leBytes64 (word64OfBytesLE w2bs 0) := by
    simpa [List.take_of_length_le (Nat.le_of_eq hw2bs)] using
      (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := w2bs) (off := 0) (by omega)).symm
  have h16 : (ptsToU64 (c.sretPtr + 8#64) .full (speTagBaseWord + 2#64) ∗
      ptsTo (c.sretPtr + 16#64) .full w2bs) =
      ptsTo (c.sretPtr + 8#64) .full
        (leBytes64 (speTagBaseWord + 2#64) ++ leBytes64 (word64OfBytesLE w2bs 0)) := by
    rw [← hw2_rt]; exact ptsToU64_join w2bs (by bv_omega) (by omega)
  iDestruct (Entails.of_eq h16) with [hw0 hw2] as hw16
  have hpack := idkp_spe_copy_pack (block := c.m.Block) c.sretPtr (word64OfBytesLE w2bs 0) 2
    .invalidProtobufEncoding pad7 mid32 tail16 c.hsret_bd hpad7 hmid32 htail16
    (by decide) (by decide) (fun _ h => h)
  iDestruct (hpack) with [h0 hp7 hw16 hm32 ht16] as hres
  rw [← idkp_err_of_decode_none hnone]
  iApply (b53_ret c pa sa hpa hsa); iFrame!

private theorem b37_err (c : IdkpCtx onExit pl ctx) (errPtr : BitVec 64) (st : IdentityKeyPairStructure) (pa sa : Nat)
    (hnone : IdentityKeyPairStructure.decode c.bs = none)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 32 ∗
      RustVecU8Own c.m.Block (c.ab 0 + 32#64) .full st.publicKey ∗
      RustVecU8Own c.m.Block (c.ab 0 + 56#64) .full st.privateKey ∗
      ptsToUninit (c.ab 0 + 80#64) 48 ∗ ptsToUninit (c.ab 1) 8 ∗ ptsToUninit c.sretPtr 72 ∗
      ProstDecodeErrorBoxOwn c.m.Block 4 errPtr ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 37 [.i64 errPtr, .i64 (speTagBaseWord + 9#64), .i64 c.sretPtr] := by
  iStart as [#hctx [hu32 [hv1 [hv2 [hu48 [ha1 [hsret [hbox [hsl hheap]]]]]]]]]
  unfold RustVecU8Own
  iDestruct hv1 as ⟨%pubCap, %pubPtr, %hp1p, hc1, hp1, hl1, hb1⟩
  obtain ⟨_, hlePub, hcPub63, hpPubNe, hbdPub⟩ := hp1p
  iDestruct hv2 as ⟨%privCap, %privPtr, %hp2p, hc2, hp2, hl2, hb2⟩
  obtain ⟨_, hlePriv, hcPriv63, hpPrivNe, hbdPriv⟩ := hp2p
  iDestruct (vecBufOwn_of_rustVec c.m.Block pubPtr pubCap st.publicKey hlePub) with [hb1] as hb1
  iDestruct (vecBufOwn_of_rustVec c.m.Block privPtr privCap st.privateKey hlePriv) with [hb2] as hb2
  iMod (vecBufOwn_clear c.m.Block pubPtr pubCap st.publicKey hlePub hbdPub) with [hb1] as hb1
  iMod (vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv) with [hb2] as hb2
  dsimp only [ptsToU64]
  wp_steps
  rw [show c.ab 0 + BitVec.ofNat 64 (56 + 8) = c.ab 0 + 56#64 + 8#64 by bv_omega]
  wp_pair_at (c.ab 0 + 56#64)
  rw [show c.ab 0 + BitVec.ofNat 64 (56 + 16) = c.ab 0 + 56#64 + 16#64 by bv_omega]
  iMod (rustVec_hdr_forget (c.ab 0 + 56#64) (BitVec.ofNat 64 privCap) privPtr
    (BitVec.ofNat 64 st.privateKey.length)) with [hc2 hp2 hl2] as hu_v2
  have hpack_a0 : (ptsToUninit (c.ab 0) 32 ∗
      ptsTo (c.ab 0 + 32#64) .full (leBytes64 (BitVec.ofNat 64 pubCap)) ∗
      ptsTo (c.ab 0 + 32#64 + 8#64) .full (leBytes64 pubPtr) ∗
      ptsTo (c.ab 0 + 32#64 + 16#64) .full (leBytes64 (BitVec.ofNat 64 st.publicKey.length)) ∗
      ptsToUninit (c.ab 0 + 56#64) 24 ∗ ptsToUninit (c.ab 0 + 80#64) 48) ⊢
      |==> ptsToUninit (c.ab 0) 128 := by
    iStart as [hu32 [hc1 [hp1 [hl1 [hu_v2 hu48]]]]]
    iMod (rustVec_hdr_forget (c.ab 0 + 32#64) (BitVec.ofNat 64 pubCap) pubPtr
      (BitVec.ofNat 64 st.publicKey.length)) with [hc1 hp1 hl1] as hu_v1
    have h24_24 : (ptsToUninit (c.ab 0 + 32#64) 24 ∗ ptsToUninit (c.ab 0 + 56#64) 24) =
        ptsToUninit (c.ab 0 + 32#64) 48 := by
      rw [← show (c.ab 0 + 32#64) + 24#64 = c.ab 0 + 56#64 by bv_omega]
      exact (uninit_split_2 (c.ab 0 + 32#64) 24 24 (by decide)).symm
    iDestruct (Entails.of_eq h24_24) with [hu_v1 hu_v2] as hu_v12
    iDestruct (Entails.of_eq (uninit_split_2 (c.ab 0) 32 48 (by decide)).symm) with [hu32 hu_v12] as hu80
    iDestruct (Entails.of_eq (uninit_split_2 (c.ab 0) 80 48 (by decide)).symm) with [hu80 hu48] as ha0
    iModIntro; iExact ha0
  have hb39 : (□ ctx ∗ ptsToUninit (c.ab 0) 128 ∗ ptsToUninit (c.ab 1) 8 ∗ ptsToUninit c.sretPtr 72 ∗
      (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ c.m.Block privPtr privCap) ∗
      ProstDecodeErrorBoxOwn c.m.Block 4 errPtr ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 39 [.i64 (BitVec.ofNat 64 privCap), .i64 errPtr, .i64 (speTagBaseWord + 9#64),
        .i64 c.sretPtr, .i64 privPtr] := by
    iStart as [#hctx [ha0 [ha1 [hsret [hb2 [hbox [hsl hheap]]]]]]]
    wp_steps
    by_cases hcp : privCap = 0
    · subst hcp; simp only [↓reduceIte]; wp_branch hb
      · iApply (b41_err c errPtr pa sa hnone hpa hsa); iFrame!
      · exfalso; simp at hb
    · simp only [hcp, ↓reduceIte]; wp_branch hb
      · exfalso; exact hcp ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hb))
      · wp_steps
        have hsb := prostDecodeSubStack_bounds c.m
        v2_call_idkp 1 g3 g0 (freeBlockNoRefundSpec c.m.Heap c.m.Block privPtr privCap pa sa c.m.freeStackNeed)
          (dealloc_no_refund_in_runtime_ctx c.m privPtr privCap pa sa c.hpl c.hrt c.hm)
          stack (have := c.hst; dsimp [freeBlockNoRefundSpec]; omega)
        iDestruct hb2 as [hu hblk]
        iSplitR [ha0 ha1 hsret hbox hsl]
        · dsimp only [freeBlockNoRefundSpec]; iSplitL []; · iPureIntro; exact ⟨rfl, hpPrivNe⟩
          iFrame!
        iIntros hheap; dsimp only [freeBlockNoRefundSpec]; wp_jump; iApply (b41_err c errPtr pa sa hnone hpa hsa); iFrame!
  by_cases hcb : pubCap = 0
  · subst hcb; simp only [↓reduceIte]; wp_branch hb
    · rw [show c.ab 0 + BitVec.ofNat 64 (32 + 8) = c.ab 0 + 32#64 + 8#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (32 + 16) = c.ab 0 + 32#64 + 16#64 by bv_omega]
      iMod (hpack_a0) with [hu32 hc1 hp1 hl1 hu_v2 hu48] as ha0
      iApply (hb39); iFrame!
    · exfalso; simp at hb
  · simp only [hcb, ↓reduceIte]; wp_branch hb
    · exfalso; exact hcb ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hb))
    · rw [show c.ab 0 + BitVec.ofNat 64 (32 + 8) = c.ab 0 + 40#64 by bv_omega]
      wp_steps
      rw [show c.ab 0 + 40#64 = c.ab 0 + 32#64 + 8#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (32 + 16) = c.ab 0 + 32#64 + 16#64 by bv_omega]
      iMod (hpack_a0) with [hu32 hc1 hp1 hl1 hu_v2 hu48] as ha0
      have hsb := prostDecodeSubStack_bounds c.m
      v2_call_idkp 1 g3 g0 (freeBlockNoRefundSpec c.m.Heap c.m.Block pubPtr pubCap pa sa c.m.freeStackNeed)
        (dealloc_no_refund_in_runtime_ctx c.m pubPtr pubCap pa sa c.hpl c.hrt c.hm)
        stack (have := c.hst; dsimp [freeBlockNoRefundSpec]; omega)
      iDestruct hb1 as [hu hblk]
      iSplitR [ha0 ha1 hsret hb2 hbox hsl]
      · dsimp only [freeBlockNoRefundSpec]; iSplitL []; · iPureIntro; exact ⟨rfl, hpPubNe⟩
        iFrame!
      iIntros hheap; dsimp only [freeBlockNoRefundSpec]; wp_jump; iApply (hb39); iFrame!

private theorem b35_from (c : IdkpCtx onExit pl ctx) (k : Nat) (pad40 : List (BitVec 8)) (st : IdentityKeyPairStructure)
    (pa sa : Nat) (hnone : IdentityKeyPairStructure.decode c.bs = none)
    (hk11 : k < 11) (hpad40 : pad40.length = 40)
    (hpaF : 2200000 ≤ pa) (hsaF : 36 ≤ sa)
    (hpaM : c.physMin ≤ pa - 2200000) (hsaM : c.slotsMin ≤ sa - 36) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 32 ∗
      RustVecU8Own c.m.Block (c.ab 0 + 32#64) .full st.publicKey ∗
      RustVecU8Own c.m.Block (c.ab 0 + 56#64) .full st.privateKey ∗
      ptsToUninit (c.ab 0 + 80#64) 8 ∗ ptsTo (c.ab 0 + 88#64) .full pad40 ∗
      ptsToUninit (c.ab 1) 8 ∗ ptsToUninit c.sretPtr 72 ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 35 [.i64 (speTagBaseWord + BitVec.ofNat 64 k), .i64 (speTagBaseWord + 9#64), .i64 c.sretPtr] := by
  have hc72 := prostCost72_bounds
  let kindBs := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k) ++ pad40
  have hkl : kindBs.length = 48 := by simp [kindBs, hpad40]
  have hkno : ProstKindNonOwning kindBs := prostKindNonOwning_of_word pad40 hpad40 hk11 rfl
  iStart as [#hctx [hu32 [hv1 [hv2 [hu80 [hp40 [ha1 [hsret [hsl hheap]]]]]]]]]
  rw [show c.ab 0 + 80#64 = c.ab 0 + BitVec.ofInt 64 128 + 0xffffffffffffffd0#64 by bv_omega]
  wp_steps
  rw [show BitVec.ofNat 64 (128 + 18446744073709551568) = 80#64 from rfl]
  iDestruct (Entails.of_eq (ptsToU64_join pad40 (by bv_omega : (c.ab 0 + 80#64) + 8#64 = c.ab 0 + 88#64) (by omega)))
    with [hu80 hp40] as hkb
  have hsb := prostDecodeSubStack_bounds c.m
  v2_call_idkp 3 g1 g1 (prostDecodeErrorFromCallSpec c.m.Heap c.m.Block (c.ab 0 + 80#64) .full kindBs pa sa (32 + c.m.mallocStackNeed))
    (c.hwire.prost_err_from_ok (c.ab 0 + 80#64) .full kindBs pa sa)
    stack (have := c.hst; dsimp [prostDecodeErrorFromCallSpec]; omega)
  iSplitR [hu32 hv1 hv2 ha1 hsret hsl]
  · dsimp only [prostDecodeErrorFromCallSpec]; iSplitL []
    · iPureIntro; exact ⟨by bv_omega, by have := c.hab0; bv_omega, hkl, by omega, by omega⟩
    iFrame!
  iIntros %errPtr hpost
  dsimp only [prostDecodeErrorFromCallSpec]
  iDestruct hpost as [hkb [hinn hheap]]
  wp_jump; wp_steps; wp_jump
  iDestruct (prostDecodeErrInner_to_box4 c.m.Block errPtr (c := 0) [] hkno (by decide)) with [hinn] as hbox
  iMod (ptsTo_forget_bytes (c.ab 0 + 80#64) kindBs 48 hkl) with [hkb] as hu48
  iApply (b37_err c errPtr st (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) hnone (by omega) (by omega))
  iFrame!

private theorem b57_push (c : IdkpCtx onExit pl ctx) (errPtr msgPtr fieldPtr fieldLen : BitVec 64)
    (st : IdentityKeyPairStructure) (pa sa : Nat)
    (hnone : IdentityKeyPairStructure.decode c.bs = none)
    (hpaP : 2200000 ≤ pa) (hsaP : 36 ≤ sa)
    (hpaM : c.physMin ≤ pa - 2200000) (hsaM : c.slotsMin ≤ sa - 36) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 32 ∗
      RustVecU8Own c.m.Block (c.ab 0 + 32#64) .full st.publicKey ∗
      RustVecU8Own c.m.Block (c.ab 0 + 56#64) .full st.privateKey ∗
      ptsToU64 (c.ab 0 + 80#64) .full errPtr ∗ ptsToUninit (c.ab 0 + 88#64) 40 ∗
      ptsToUninit (c.ab 1) 8 ∗ ProstDecodeErr0Own c.m.Block errPtr ∗
      ptsToUninit c.sretPtr 72 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 57 [.i64 msgPtr, .i64 24#64, .i64 fieldPtr, .i64 fieldLen,
        .i64 (speTagBaseWord + 9#64), .i64 c.sretPtr] := by
  obtain ⟨hbud, hcap4, hpa_af, hsa_af⟩ := prostPush0_facts hpaP hsaP
  let entry : ProstStackEntry := ⟨msgPtr, 24#64, fieldPtr, fieldLen⟩
  iStart as [#hctx [hu32 [hv1 [hv2 [hptr [hu40 [ha1 [herr0 [hsret [hsl hheap]]]]]]]]]]
  unfold ProstDecodeErr0Own
  iDestruct herr0 as ⟨%kindBytes, %hkind, hinn⟩
  wp_steps
  have hsb := prostDecodeSubStack_bounds c.m
  v2_call_idkp 2 g5 g0
    (prostDecodeErrorPushCallSpec c.m.Heap c.m.Block (c.ab 0 + 80#64) .full errPtr kindBytes
      0 [] entry pa sa (176 + Nat.max c.m.mallocStackNeed c.m.reallocStackNeed))
    (c.hwire.prost_err_push_ok (c.ab 0 + 80#64) .full errPtr kindBytes 0 [] entry pa sa)
    stack (have := c.hst; dsimp [prostDecodeErrorPushCallSpec]; omega)
  iSplitR [hu32 hv1 hv2 hu40 ha1 hsret hsl]
  · dsimp only [prostDecodeErrorPushCallSpec]; iSplitL []; · iPureIntro; exact ⟨by bv_omega, rfl, rfl, rfl, rfl, hbud⟩
    iFrame!
  iIntros hpost
  dsimp only [prostDecodeErrorPushCallSpec]
  iDestruct hpost as [hptr [hinn hheap]]
  dsimp only [ptsToU64]
  rw [show c.ab 0 + 80#64 = c.ab 0 + BitVec.ofNat 64 (128 + 18446744073709551568) by bv_omega]
  wp_steps; wp_jump
  rw [show BitVec.ofNat 64 (128 + 18446744073709551568) = 80#64 from rfl]
  iMod (ptsTo_forget_u64 (c.ab 0 + 80#64) errPtr) with [hptr] as hu8
  have h8_40 : (ptsToUninit (c.ab 0 + 80#64) 8 ∗ ptsToUninit (c.ab 0 + 88#64) 40) =
      ptsToUninit (c.ab 0 + 80#64) 48 := by
    rw [← show (c.ab 0 + 80#64) + 8#64 = c.ab 0 + 88#64 by bv_omega]
    exact (uninit_split_2 (c.ab 0 + 80#64) 8 40 (by decide)).symm
  iDestruct (Entails.of_eq h8_40) with [hu8 hu40] as hu48
  iDestruct (prostDecodeErrInner_to_box4 c.m.Block errPtr [entry] hkind
    (by rw [hcap4] : prostPushCapAfter 0 0 ≤ 4)) with [hinn] as hbox
  iApply (b37_err c errPtr st (prostPushPhysAfter 0 0 pa) (prostPushSlotsAfter 0 0 sa) hnone (by omega) (by omega))
  iFrame!

private theorem b30_finish (c : IdkpCtx onExit pl ctx) (pubPtr privPtr : BitVec 64) (pubCap privCap pa sa : Nat)
    (st : IdentityKeyPairStructure) (pk : PublicKey) (clamped31 : BitVec 64) (pad7Out : List (BitVec 8))
    (hdec : IdentityKeyPairStructure.decode c.bs = some st)
    (hpk : PublicKey.deserialize st.publicKey = .ok pk)
    (hp32 : st.privateKey.length = 32)
    (hcl31 : BitVec.truncate 8 clamped31 = (st.privateKey[31]'(by omega) &&& 0x7f#8) ||| 0x40#8)
    (hpad7Out : pad7Out.length = 7)
    (hpPub : pubPtr ≠ 0#64) (hcPub : pubCap < 2 ^ 63)
    (hcPriv : privCap < 2 ^ 63) (hpPriv : privPtr ≠ 0#64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 128 ∗ ptsToUninit (c.ab 1) 8 ∗
      (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap) ∗
      (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ c.m.Block privPtr privCap) ∗
      ptsToUninit c.sretPtr 1 ∗ ptsTo (c.sretPtr + 1#64) .full pk.bytes.toList ∗
      ptsToU8 (c.sretPtr + 33#64) .full (st.privateKey[0]'(by omega) &&& 0xf8#8) ∗
      ptsToU32 (c.sretPtr + 34#64) .full (word32OfBytesLE st.privateKey 1) ∗
      ptsToU32 (c.sretPtr + 38#64) .full (word32OfBytesLE st.privateKey 5) ∗
      ptsToU32 (c.sretPtr + 42#64) .full (word32OfBytesLE st.privateKey 9) ∗
      ptsToU16 (c.sretPtr + 46#64) .full (word16OfBytesLE st.privateKey 13) ∗
      ptsToU128 (c.sretPtr + 48#64) .full (word128OfBytesLE st.privateKey 15) ∗
      ptsToUninit (c.sretPtr + 64#64) 1 ∗ ptsTo (c.sretPtr + 65#64) .full pad7Out ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 30 [.i64 c.sretPtr, .i64 clamped31, .i64 (BitVec.ofNat 64 pubCap),
        .i64 pubPtr, .i64 (BitVec.ofNat 64 privCap), .i64 privPtr] := by
  iStart as [#hctx [ha0 [ha1 [hpubCl [hprivCl [s0 [hpkOut [s33 [s34 [s38 [s42 [s46 [s48 [s64 [sp7 [hsl hheap]]]]]]]]]]]]]]]]
  wp_steps
  rw [hcl31, show BitVec.truncate 8 (0#32 : BitVec 32) = 0#8 from rfl]
  let skVec : List.Vector (BitVec 8) 32 := ⟨st.privateKey, hp32⟩
  have hok_eq : tryFromIdentityKeyPair c.bs = .ok (⟨pk⟩, ⟨CryptoGames.Ratchet.clampScalar skVec⟩) := by
    unfold tryFromIdentityKeyPair decodeIdentityKey deserializePrivateKey
    rw [hdec]; dsimp only; rw [hpk]; simp only [hp32, ↓reduceDIte]; rfl
  have hsk_join : (ptsToU8 (c.sretPtr + 33#64) .full (st.privateKey[0]'(by omega) &&& 0xf8#8) ∗
      ptsToU32 (c.sretPtr + 34#64) .full (word32OfBytesLE st.privateKey 1) ∗
      ptsToU32 (c.sretPtr + 38#64) .full (word32OfBytesLE st.privateKey 5) ∗
      ptsToU32 (c.sretPtr + 42#64) .full (word32OfBytesLE st.privateKey 9) ∗
      ptsToU16 (c.sretPtr + 46#64) .full (word16OfBytesLE st.privateKey 13) ∗
      ptsToU128 (c.sretPtr + 48#64) .full (word128OfBytesLE st.privateKey 15) ∗
      ptsToU8 (c.sretPtr + 64#64) .full ((st.privateKey[31]'(by omega) &&& 0x7f#8) ||| 0x40#8)) =
      ptsTo (c.sretPtr + 33#64) .full (CryptoGames.Ratchet.clampScalar skVec).toList := by
    rw [← ptsTo_join32_clamped (c.sretPtr + 33#64) st.privateKey hp32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  iDestruct (Entails.of_eq hsk_join) with [s33 s34 s38 s42 s46 s48 s64] as hskOut
  have hres_ok : (ptsToU8 c.sretPtr .full 0#8 ∗ ptsTo (c.sretPtr + 1#64) .full pk.bytes.toList ∗
      ptsTo (c.sretPtr + 33#64) .full (CryptoGames.Ratchet.clampScalar skVec).toList ∗
      ptsTo (c.sretPtr + 65#64) .full pad7Out) ⊢
      IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) := by
    rw [hok_eq]; unfold IdentityKeyPairResultOwn IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
    refine Entails.trans ?_ (sepExists_intro _ pad7Out)
    refine pure_sepConj_intro_left ⟨c.hsret_bd, hpad7Out⟩ ?_
    rw [show (c.sretPtr + 1#64) + 32#64 = c.sretPtr + 33#64 by bv_omega]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left (by have := c.hsret_bd; bv_omega)
        (AtomSep.sepConj_mono (pure_sepConj_intro_left (by have := c.hsret_bd; bv_omega) Entails.rfl)
          (pure_sepConj_intro_left (by have := c.hsret_bd; bv_omega) Entails.rfl)))))
    sep_perm
  iDestruct (hres_ok) with [s0 hpkOut hskOut sp7] as hres
  by_cases hcb : pubCap = 0
  · subst hcb; simp only [↓reduceIte]; wp_branch hbpub
    · exfalso; simp at hbpub
    · wp_jump; iApply (b51_free c privPtr privCap pa sa hcPriv hpPriv hpa hsa); iFrame!
  · simp only [hcb, ↓reduceIte]; wp_branch hbpub
    · iDestruct hpubCl as [hpu hpb]
      iApply (b50_free c pubPtr privPtr pubCap privCap pa sa hpPub hcPriv hpPriv hpa hsa); iFrame!
    · exfalso; exact hcb ((ofNat64_eq_zero_iff (by omega)).mp (by simpa [bne_iff_ne] using hbpub))

private theorem b29_clamp (c : IdkpCtx onExit pl ctx) (pubPtr privPtr : BitVec 64) (pubCap privCap pa sa : Nat)
    (st : IdentityKeyPairStructure) (pk : PublicKey)
    (hdec : IdentityKeyPairStructure.decode c.bs = some st)
    (hpk : PublicKey.deserialize st.publicKey = .ok pk)
    (hp32 : st.privateKey.length = 32)
    (hpPub : pubPtr ≠ 0#64) (hcPub : pubCap < 2 ^ 63)
    (hlePriv : st.privateKey.length ≤ privCap) (hcPriv : privCap < 2 ^ 63) (hpPriv : privPtr ≠ 0#64)
    (hbdPriv : privPtr.toNat + privCap ≤ 2 ^ 64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    let hpk32 : pk.bytes.toList.length = 32 := pk.bytes.toList_length
    (□ ctx ∗ ptsTo (c.ab 0) .full [pk.bytes.toList[31]'(by omega)] ∗
      ptsToUninit (c.ab 0 + 1#64) 7 ∗
      ptsTo (c.ab 0 + 8#64) .full (leBytes32 (word32OfBytesLE pk.bytes.toList 9)) ∗
      ptsTo (c.ab 0 + 12#64) .full (leBytes16 (word16OfBytesLE pk.bytes.toList 13)) ∗
      ptsToUninit (c.ab 0 + 14#64) 66 ∗ ptsToUninit (c.ab 0 + 80#64) 1 ∗
      ptsToUninit (c.ab 0 + 80#64 + 1#64) 32 ∗ ptsToUninit (c.ab 0 + 80#64 + 33#64) 7 ∗
      ptsToUninit (c.ab 0 + 120#64) 8 ∗ ptsToUninit (c.ab 1) 8 ∗
      (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap) ∗
      VecBufOwn c.m.Block privPtr privCap st.privateKey ∗
      ptsToUninit c.sretPtr 72 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 29 [.i64 (word64OfBytesLE pk.bytes.toList 23), .i64 c.sretPtr,
        .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (pk.bytes.toList[8]'(by omega)))),
        .i64 (word64OfBytesLE pk.bytes.toList 0), .i64 (word64OfBytesLE pk.bytes.toList 15),
        .i64 privPtr, .i64 (BitVec.ofNat 64 pubCap), .i64 pubPtr, .i64 (BitVec.ofNat 64 privCap)] := by
  intro hpk32
  have hexec : ∀ (R : SepProp) (pk0 pk15 pk23 : BitVec 64) (pk9 : BitVec 32) (pk13 : BitVec 16)
      (pk8 pk31 : BitVec 8) (pr0v pr31v : BitVec 8) (pr1v pr5v pr9v : BitVec 32)
      (pr13v : BitVec 16) (pr15v : BitVec 128),
      ((□ ctx ∗ R ∗ ptsTo (c.ab 0) .full [pk31] ∗
        ptsTo (c.ab 0 + 8#64) .full (leBytes32 pk9) ∗
        ptsTo (c.ab 0 + 12#64) .full (leBytes16 pk13) ∗
        ptsTo privPtr .full [pr0v] ∗ ptsTo (privPtr + 1#64) .full (leBytes32 pr1v) ∗
        ptsTo (privPtr + 5#64) .full (leBytes32 pr5v) ∗ ptsTo (privPtr + 9#64) .full (leBytes32 pr9v) ∗
        ptsTo (privPtr + 13#64) .full (leBytes16 pr13v) ∗ ptsTo (privPtr + 15#64) .full (leBytes128 pr15v) ∗
        ptsTo (privPtr + 31#64) .full [pr31v] ∗
        ptsTo (c.sretPtr + 1#64) .full (leBytes64 pk0) ∗ ptsTo (c.sretPtr + 9#64) .full [pk8] ∗
        ptsTo (c.sretPtr + 10#64) .full (leBytes32 pk9) ∗ ptsTo (c.sretPtr + 14#64) .full (leBytes16 pk13) ∗
        ptsTo (c.sretPtr + 16#64) .full (leBytes64 pk15) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 pk23) ∗
        ptsTo (c.sretPtr + 32#64) .full [pk31] ∗
        ptsTo (c.sretPtr + 33#64) .full [pr0v &&& 0xf8#8] ∗
        ptsTo (c.sretPtr + 34#64) .full (leBytes32 pr1v) ∗ ptsTo (c.sretPtr + 38#64) .full (leBytes32 pr5v) ∗
        ptsTo (c.sretPtr + 42#64) .full (leBytes32 pr9v) ∗ ptsTo (c.sretPtr + 46#64) .full (leBytes16 pr13v) ∗
        ptsTo (c.sretPtr + 48#64) .full (leBytes128 pr15v)) ⊢
        c.wp 30 [.i64 c.sretPtr,
          .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (evalBitfield RegWidth.W32 BitfieldOp.BFM (BitVec.zeroExtend 64 64#32)
              (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 pr31v)) 0 5))),
          .i64 (BitVec.ofNat 64 pubCap), .i64 pubPtr, .i64 (BitVec.ofNat 64 privCap), .i64 privPtr]) →
      (□ ctx ∗ R ∗ ptsTo (c.ab 0) .full [pk31] ∗
        ptsTo (c.ab 0 + 8#64) .full (leBytes32 pk9) ∗
        ptsTo (c.ab 0 + 12#64) .full (leBytes16 pk13) ∗
        ptsTo privPtr .full [pr0v] ∗ ptsTo (privPtr + 1#64) .full (leBytes32 pr1v) ∗
        ptsTo (privPtr + 5#64) .full (leBytes32 pr5v) ∗ ptsTo (privPtr + 9#64) .full (leBytes32 pr9v) ∗
        ptsTo (privPtr + 13#64) .full (leBytes16 pr13v) ∗ ptsTo (privPtr + 15#64) .full (leBytes128 pr15v) ∗
        ptsTo (privPtr + 31#64) .full [pr31v] ∗
        ptsToUninit (c.sretPtr + 1#64) 8 ∗ ptsToUninit (c.sretPtr + 9#64) 1 ∗
        ptsToUninit (c.sretPtr + 10#64) 4 ∗ ptsToUninit (c.sretPtr + 14#64) 2 ∗
        ptsToUninit (c.sretPtr + 16#64) 8 ∗ ptsToUninit (c.sretPtr + 24#64) 8 ∗
        ptsToUninit (c.sretPtr + 32#64) 1 ∗ ptsToUninit (c.sretPtr + 33#64) 1 ∗
        ptsToUninit (c.sretPtr + 34#64) 4 ∗ ptsToUninit (c.sretPtr + 38#64) 4 ∗
        ptsToUninit (c.sretPtr + 42#64) 4 ∗ ptsToUninit (c.sretPtr + 46#64) 2 ∗
        ptsToUninit (c.sretPtr + 48#64) 16) ⊢
        c.wp 29 [.i64 pk23, .i64 c.sretPtr, .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 pk8)),
          .i64 pk0, .i64 pk15, .i64 privPtr, .i64 (BitVec.ofNat 64 pubCap),
          .i64 pubPtr, .i64 (BitVec.ofNat 64 privCap)] := by
    intro R pk0 pk15 pk23 pk9 pk13 pk8 pk31 pr0v pr31v pr1v pr5v pr9v pr13v pr15v hk
    iStart as [#hctx [hR [h0s [h8s [h12s [pr0 [pr1 [pr5 [pr9 [pr13 [pr15 [pr31 [s1 [s9 [s10 [s14 [s16 [s24 [s32 [s33 [s34 [s38 [s42 [s46 s48]]]]]]]]]]]]]]]]]]]]]]]]
    wp_steps
    rw [show c.sretPtr + 24#64 = c.sretPtr + 16#64 + 8#64 by bv_omega]
    wp_pair_at (c.sretPtr + 16#64)
    wp_jump
    rw [show c.sretPtr + 16#64 + 8#64 = c.sretPtr + 24#64 by bv_omega]
    have ht8_64 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) = b := by revert b; decide
    have ht16_32 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 w) = w := by bv_omega
    simp only [ht8_64, ht16_32, clamp_lo_trunc]
    iApply (hk); iFrame!
  iStart as [#hctx [h0s [h1s [h8s [h12s [hu66 [u80 [u81 [u113 [hu8_top [ha1 [hpubCl [hpriv [hsret [hsl hheap]]]]]]]]]]]]]]]
  iDestruct (Entails.of_eq (vecBufOwn_split c.m.Block privPtr privCap st.privateKey))
    with [hpriv] as [hprivB hprivR]
  iDestruct (Entails.of_eq (ptsTo_split32_priv privPtr st.privateKey hp32))
    with [hprivB] as [pr0 [pr1 [pr5 [pr9 [pr13 [pr15 pr31]]]]]]
  iDestruct (Entails.of_eq (uninit72_split_ok c.sretPtr)) with [hsret] as
    [s0 [s1 [s9 [s10 [s14 [s16 [s24 [s32 [s33 [s34 [s38 [s42 [s46 [s48 [s64 sp7]]]]]]]]]]]]]]]
  iMaterialize sp7 as ⟨%pad7Out, %hpad7Out, sp7⟩
  dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64, ptsToU128]
  let Rframe : SepProp :=
    ptsToUninit (c.ab 0 + 1#64) 7 ∗ ptsToUninit (c.ab 0 + 14#64) 66 ∗
    ptsToUninit (c.ab 0 + 80#64) 1 ∗ ptsToUninit (c.ab 0 + 80#64 + 1#64) 32 ∗
    ptsToUninit (c.ab 0 + 80#64 + 33#64) 7 ∗ ptsToUninit (c.ab 0 + 120#64) 8 ∗
    ptsToUninit (c.ab 1) 8 ∗
    (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap) ∗
    (if privCap = 0 then emp else ptsToUninit (privPtr + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗ c.m.Block privPtr privCap) ∗
    ptsToUninit c.sretPtr 1 ∗ ptsToUninit (c.sretPtr + 64#64) 1 ∗
    ptsTo (c.sretPtr + 65#64) .full pad7Out ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa
  have hcont : (□ ctx ∗ Rframe ∗ ptsTo (c.ab 0) .full [pk.bytes.toList[31]'(by omega)] ∗
      ptsTo (c.ab 0 + 8#64) .full (leBytes32 (word32OfBytesLE pk.bytes.toList 9)) ∗
      ptsTo (c.ab 0 + 12#64) .full (leBytes16 (word16OfBytesLE pk.bytes.toList 13)) ∗
      ptsTo privPtr .full [st.privateKey[0]'(by omega)] ∗
      ptsTo (privPtr + 1#64) .full (leBytes32 (word32OfBytesLE st.privateKey 1)) ∗
      ptsTo (privPtr + 5#64) .full (leBytes32 (word32OfBytesLE st.privateKey 5)) ∗
      ptsTo (privPtr + 9#64) .full (leBytes32 (word32OfBytesLE st.privateKey 9)) ∗
      ptsTo (privPtr + 13#64) .full (leBytes16 (word16OfBytesLE st.privateKey 13)) ∗
      ptsTo (privPtr + 15#64) .full (leBytes128 (word128OfBytesLE st.privateKey 15)) ∗
      ptsTo (privPtr + 31#64) .full [st.privateKey[31]'(by omega)] ∗
      ptsTo (c.sretPtr + 1#64) .full (leBytes64 (word64OfBytesLE pk.bytes.toList 0)) ∗
      ptsTo (c.sretPtr + 9#64) .full [pk.bytes.toList[8]'(by omega)] ∗
      ptsTo (c.sretPtr + 10#64) .full (leBytes32 (word32OfBytesLE pk.bytes.toList 9)) ∗
      ptsTo (c.sretPtr + 14#64) .full (leBytes16 (word16OfBytesLE pk.bytes.toList 13)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 (word64OfBytesLE pk.bytes.toList 15)) ∗
      ptsTo (c.sretPtr + 24#64) .full (leBytes64 (word64OfBytesLE pk.bytes.toList 23)) ∗
      ptsTo (c.sretPtr + 32#64) .full [pk.bytes.toList[31]'(by omega)] ∗
      ptsTo (c.sretPtr + 33#64) .full [st.privateKey[0]'(by omega) &&& 0xf8#8] ∗
      ptsTo (c.sretPtr + 34#64) .full (leBytes32 (word32OfBytesLE st.privateKey 1)) ∗
      ptsTo (c.sretPtr + 38#64) .full (leBytes32 (word32OfBytesLE st.privateKey 5)) ∗
      ptsTo (c.sretPtr + 42#64) .full (leBytes32 (word32OfBytesLE st.privateKey 9)) ∗
      ptsTo (c.sretPtr + 46#64) .full (leBytes16 (word16OfBytesLE st.privateKey 13)) ∗
      ptsTo (c.sretPtr + 48#64) .full (leBytes128 (word128OfBytesLE st.privateKey 15))) ⊢
      c.wp 30 [.i64 c.sretPtr,
        .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32
          (evalBitfield RegWidth.W32 BitfieldOp.BFM (BitVec.zeroExtend 64 64#32)
            (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (st.privateKey[31]'(by omega)))) 0 5))),
        .i64 (BitVec.ofNat 64 pubCap), .i64 pubPtr, .i64 (BitVec.ofNat 64 privCap), .i64 privPtr] := by
    dsimp only [Rframe]
    iStart as [#hctx [[h1s [hu66 [u80 [u81 [u113 [hu8_top [ha1 [hpubCl [hprivR [s0 [s64 [sp7 [hsl hheap]]]]]]]]]]]]]
      [h0s [h8s [h12s [pr0 [pr1 [pr5 [pr9 [pr13 [pr15 [pr31 [s1 [s9 [s10 [s14 [s16 [s24 [s32 [s33 [s34 [s38 [s42 [s46 s48]]]]]]]]]]]]]]]]]]]]]]]]
    iDestruct (Entails.of_eq (ptsTo_split32_priv privPtr st.privateKey hp32).symm)
      with [pr0 pr1 pr5 pr9 pr13 pr15 pr31] as hprivB
    iDestruct (Entails.of_eq (vecBufOwn_split c.m.Block privPtr privCap st.privateKey).symm)
      with [hprivB hprivR] as hpriv
    iMod (vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv) with [hpriv] as hprivCl
    iMod (ptsTo_forget_bytes (c.ab 0) [_] 1 rfl) with [h0s] as us0
    iMod (ptsTo_forget_bytes (c.ab 0 + 8#64) _ 4 (AtomSep.Pure.leBytes32_length _)) with [h8s] as us8
    iMod (ptsTo_forget_bytes (c.ab 0 + 12#64) _ 2 (AtomSep.Pure.leBytes16_length _)) with [h12s] as us12
    iDestruct (Entails.of_eq (uninit128_join_ok (c.ab 0))) with
      [us0 h1s us8 us12 hu66 u80 u81 u113 hu8_top] as ha0
    have hpk_join : (ptsToU64 (c.sretPtr + 1#64) .full (word64OfBytesLE pk.bytes.toList 0) ∗
        ptsToU8 (c.sretPtr + 9#64) .full (pk.bytes.toList[8]'(by omega)) ∗
        ptsToU32 (c.sretPtr + 10#64) .full (word32OfBytesLE pk.bytes.toList 9) ∗
        ptsToU16 (c.sretPtr + 14#64) .full (word16OfBytesLE pk.bytes.toList 13) ∗
        ptsToU64 (c.sretPtr + 16#64) .full (word64OfBytesLE pk.bytes.toList 15) ∗
        ptsToU64 (c.sretPtr + 24#64) .full (word64OfBytesLE pk.bytes.toList 23) ∗
        ptsToU8 (c.sretPtr + 32#64) .full (pk.bytes.toList[31]'(by omega))) =
        ptsTo (c.sretPtr + 1#64) .full pk.bytes.toList := by
      rw [ptsTo_split32_pk (c.sretPtr + 1#64) pk.bytes.toList hpk32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    iDestruct (Entails.of_eq hpk_join) with [s1 s9 s10 s14 s16 s24 s32] as hpkOut
    iApply (b30_finish c pubPtr privPtr pubCap privCap pa sa st pk _ pad7Out hdec hpk hp32
      (clamp_hi_bfm _) hpad7Out hpPub hcPub hcPriv hpPriv hpa hsa); iFrame!
  iApply (hexec Rframe
    (word64OfBytesLE pk.bytes.toList 0) (word64OfBytesLE pk.bytes.toList 15) (word64OfBytesLE pk.bytes.toList 23)
    (word32OfBytesLE pk.bytes.toList 9) (word16OfBytesLE pk.bytes.toList 13)
    (pk.bytes.toList[8]'(by omega)) (pk.bytes.toList[31]'(by omega))
    (st.privateKey[0]'(by omega)) (st.privateKey[31]'(by omega))
    (word32OfBytesLE st.privateKey 1) (word32OfBytesLE st.privateKey 5) (word32OfBytesLE st.privateKey 9)
    (word16OfBytesLE st.privateKey 13) (word128OfBytesLE st.privateKey 15) hcont)
  dsimp only [Rframe]; iFrame!

private theorem b28_ok (c : IdkpCtx onExit pl ctx) (pubPtr privPtr : BitVec 64) (pubCap privCap pa sa : Nat)
    (st : IdentityKeyPairStructure) (pk : PublicKey) (pad7 : List (BitVec 8))
    (hdec : IdentityKeyPairStructure.decode c.bs = some st)
    (hpk : PublicKey.deserialize st.publicKey = .ok pk) (hpad7 : pad7.length = 7)
    (hcPub : pubCap < 2 ^ 63) (hpPub : pubPtr ≠ 0#64)
    (hlePriv : st.privateKey.length ≤ privCap) (hcPriv : privCap < 2 ^ 63) (hpPriv : privPtr ≠ 0#64)
    (hbdPriv : privPtr.toNat + privCap ≤ 2 ^ 64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 80 ∗ ptsTo (c.ab 0 + 80#64) .full [0#8] ∗
      ptsTo (c.ab 0 + 81#64) .full (leBytes64 (word64OfBytesLE pk.bytes.toList 0)) ∗
      ptsTo (c.ab 0 + 89#64) .full [pk.bytes.toList[8]'(by have := pk.bytes.toList_length; omega)] ∗
      ptsTo (c.ab 0 + 90#64) .full (leBytes32 (word32OfBytesLE pk.bytes.toList 9)) ∗
      ptsTo (c.ab 0 + 94#64) .full (leBytes16 (word16OfBytesLE pk.bytes.toList 13)) ∗
      ptsTo (c.ab 0 + 96#64) .full (leBytes64 (word64OfBytesLE pk.bytes.toList 15)) ∗
      ptsTo (c.ab 0 + BitVec.ofNat 64 (96 + 8)) .full (leBytes64 (word64OfBytesLE pk.bytes.toList 23)) ∗
      ptsTo (c.ab 0 + 112#64) .full [pk.bytes.toList[31]'(by have := pk.bytes.toList_length; omega)] ∗
      ptsTo (c.ab 0 + BitVec.ofNat 64 (80 + 33)) .full pad7 ∗
      ptsToUninit (c.ab 0 + 120#64) 8 ∗ ptsToUninit (c.ab 1) 8 ∗
      (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap) ∗
      VecBufOwn c.m.Block privPtr privCap st.privateKey ∗
      ptsToUninit c.sretPtr 72 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 28 [.i64 (BitVec.ofNat 64 st.privateKey.length), .i64 c.sretPtr, .i64 (speTagBaseWord + 9#64),
        .i64 (BitVec.ofNat 64 pubCap),
        .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (pk.bytes.toList[8]'(by have := pk.bytes.toList_length; omega)))),
        .i64 privPtr, .i64 (BitVec.ofNat 64 privCap), .i64 pubPtr] := by
  have hpk32 : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  iStart as [#hctx [hu80 [ht0 [pk0 [pk8 [pk9 [pk13 [pk15 [pk23 [pk31 [hp7 [hu8_top [ha1 [hpubCl [hpriv [hsret [hsl hheap]]]]]]]]]]]]]]]]]
  iDestruct (Entails.of_eq (uninit80_split_priv (c.ab 0))) with [hu80] as [h0s [h1s [h8s [h12s hu66]]]]
  wp_steps_norm
  rw [show c.ab 0 + BitVec.ofNat 64 (96 + 8) = c.ab 0 + 96#64 + 8#64 by bv_omega]
  wp_pair_at (c.ab 0 + 96#64)
  wp_steps_norm
  iMod (ptsTo_forget_bytes (c.ab 0 + 80#64) [0#8] 1 rfl) with [ht0] as u80
  rw [show c.ab 0 + BitVec.ofNat 64 (80 + 33) = c.ab 0 + 80#64 + 33#64 by bv_omega]
  iMod (ptsTo_forget_bytes (c.ab 0 + 80#64 + 33#64) pad7 7 hpad7) with [hp7] as u113
  rw [show c.ab 0 + 81#64 = c.ab 0 + 80#64 + 1#64 by bv_omega,
      show c.ab 0 + 89#64 = c.ab 0 + 80#64 + 1#64 + 8#64 by bv_omega,
      show c.ab 0 + 90#64 = c.ab 0 + 80#64 + 1#64 + 9#64 by bv_omega,
      show c.ab 0 + 94#64 = c.ab 0 + 80#64 + 1#64 + 13#64 by bv_omega,
      show c.ab 0 + BitVec.ofNat 64 (96 + 8) = c.ab 0 + 80#64 + 1#64 + 23#64 by bv_omega,
      show c.ab 0 + 96#64 = c.ab 0 + 80#64 + 1#64 + 15#64 by bv_omega,
      show c.ab 0 + 112#64 = c.ab 0 + 80#64 + 1#64 + 31#64 by bv_omega]
  have hpk_re : (ptsToU64 (c.ab 0 + 80#64 + 1#64) .full (word64OfBytesLE pk.bytes.toList 0) ∗
      ptsToU8 (c.ab 0 + 80#64 + 1#64 + 8#64) .full (pk.bytes.toList[8]'(by omega)) ∗
      ptsToU32 (c.ab 0 + 80#64 + 1#64 + 9#64) .full (word32OfBytesLE pk.bytes.toList 9) ∗
      ptsToU16 (c.ab 0 + 80#64 + 1#64 + 13#64) .full (word16OfBytesLE pk.bytes.toList 13) ∗
      ptsToU64 (c.ab 0 + 80#64 + 1#64 + 15#64) .full (word64OfBytesLE pk.bytes.toList 15) ∗
      ptsToU64 (c.ab 0 + 80#64 + 1#64 + 23#64) .full (word64OfBytesLE pk.bytes.toList 23) ∗
      ptsToU8 (c.ab 0 + 80#64 + 1#64 + 31#64) .full (pk.bytes.toList[31]'(by omega))) =
      ptsTo (c.ab 0 + 80#64 + 1#64) .full pk.bytes.toList :=
    (ptsTo_split32_pk (c.ab 0 + 80#64 + 1#64) pk.bytes.toList hpk32).symm
  iDestruct (Entails.of_eq hpk_re) with [pk0 pk8 pk9 pk13 pk15 pk23 pk31] as hpkB
  iMod (ptsTo_forget_bytes (c.ab 0 + 80#64 + 1#64) pk.bytes.toList 32 hpk32) with [hpkB] as u81
  by_cases hp32 : st.privateKey.length = 32
  · wp_branch hb32
    · exfalso; simp [hp32] at hb32
    · rw [show BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE pk.bytes.toList 13)) =
            word16OfBytesLE pk.bytes.toList 13 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (80 + 1) = c.ab 0 + 80#64 + 1#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (80 + 33) = c.ab 0 + 80#64 + 33#64 by bv_omega]
      iApply (b29_clamp c pubPtr privPtr pubCap privCap pa sa st pk hdec hpk hp32
        hpPub hcPub hlePriv hcPriv hpPriv hbdPriv hpa hsa); iFrame!
  · have hne32 : BitVec.ofNat 64 st.privateKey.length ≠ 32#64 := by
      intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hp32 ht
    wp_branch hb32
    · iMod (vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv) with [hpriv] as hprivCl
      iMod (ptsTo_forget_bytes (c.ab 0) [_] 1 rfl) with [h0s] as us0
      iMod (ptsTo_forget_bytes (c.ab 0 + 8#64) _ 4 (AtomSep.Pure.leBytes32_length _)) with [h8s] as us8
      iMod (ptsTo_forget_bytes (c.ab 0 + 12#64) _ 2 (AtomSep.Pure.leBytes16_length _)) with [h12s] as us12
      rw [show c.ab 0 + BitVec.ofNat 64 (80 + 1) = c.ab 0 + 80#64 + 1#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (80 + 33) = c.ab 0 + 80#64 + 33#64 by bv_omega]
      iDestruct (Entails.of_eq (uninit128_join_ok (c.ab 0))) with
        [us0 h1s us8 us12 hu66 u80 u81 u113 hu8_top] as ha0
      have herr : tryFromIdentityKeyPair c.bs = .error (.badKeyLength st.privateKey.length) := by
        unfold tryFromIdentityKeyPair decodeIdentityKey deserializePrivateKey
        rw [hdec]; dsimp only; rw [hpk]; simp [hp32]; rfl
      iApply (b49_spe c 9 (.badKeyLength st.privateKey.length) (BitVec.ofNat 64 st.privateKey.length)
        pubPtr privPtr pubCap privCap pa sa herr (by decide) (by decide) (fun _ h => h)
        hcPub hpPub hcPriv hpPriv hpa hsa); iFrame!
    · exfalso; simp [hne32] at hb32

private theorem b25_bad_len (c : IdkpCtx onExit pl ctx) (pubPtr privPtr : BitVec 64) (pubCap privCap pa sa n : Nat)
    (st : IdentityKeyPairStructure) (pad7 tail16 : List (BitVec 8))
    (hdec : IdentityKeyPairStructure.decode c.bs = some st)
    (hbl : PublicKey.deserialize st.publicKey = .error (.badKeyLength n))
    (hpad7 : pad7.length = 7) (htail16 : tail16.length = 16)
    (hcPub : pubCap < 2 ^ 63) (hpPub : pubPtr ≠ 0#64)
    (hlePriv : st.privateKey.length ≤ privCap) (hcPriv : privCap < 2 ^ 63) (hpPriv : privPtr ≠ 0#64)
    (hbdPriv : privPtr.toNat + privCap ≤ 2 ^ 64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 80 ∗ ptsTo (c.ab 0 + 80#64) .full [1#8] ∗
      ptsTo (c.ab 0 + BitVec.ofNat 64 (80 + 1)) .full pad7 ∗
      ptsTo (c.ab 0 + 88#64) .full [2#8] ∗ ptsTo (c.ab 0 + 89#64) .full [0#8] ∗
      ptsTo (c.ab 0 + 90#64) .full (List.replicate 6 0#8) ∗
      ptsTo (c.ab 0 + 96#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
      ptsTo (c.ab 0 + BitVec.ofNat 64 (80 + 24)) .full tail16 ∗
      ptsToUninit (c.ab 0 + 120#64) 8 ∗ ptsToUninit (c.ab 1) 8 ∗
      (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap) ∗
      VecBufOwn c.m.Block privPtr privCap st.privateKey ∗
      ptsToUninit c.sretPtr 72 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 25 [.i64 (speTagBaseWord + 9#64), .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 0#8)),
        .i64 c.sretPtr, .i64 (BitVec.ofNat 64 pubCap), .i64 (BitVec.ofNat 64 privCap),
        .i64 pubPtr, .i64 privPtr] := by
  iStart as [#hctx [hu80 [ht0 [hp7 [hb88 [hb89 [hb90 [hlenN [ht16 [hu8_top [ha1 [hpubCl [hpriv [hsret [hsl hheap]]]]]]]]]]]]]]]
  wp_steps_norm; wp_branch hb2
  · wp_steps_norm; wp_branch hb3; · exfalso; revert hb3; decide
    wp_steps_norm; wp_jump; wp_steps_norm; wp_jump
    iMod (vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv) with [hpriv] as hprivCl
    iMod (ptsTo_forget_bytes (c.ab 0 + 80#64) [1#8] 1 rfl) with [ht0] as u80
    rw [show c.ab 0 + BitVec.ofNat 64 (80 + 1) = c.ab 0 + 80#64 + 1#64 by bv_omega,
        show c.ab 0 + 96#64 = c.ab 0 + 80#64 + 16#64 by bv_omega,
        show c.ab 0 + BitVec.ofNat 64 (80 + 24) = c.ab 0 + 80#64 + 24#64 by bv_omega]
    iMod (ptsTo_forget_bytes (c.ab 0 + 80#64 + 1#64) pad7 7 hpad7) with [hp7] as u81
    iMod (ptsTo_forget_bytes (c.ab 0 + 88#64) [2#8] 1 rfl) with [hb88] as u88
    iMod (ptsTo_forget_bytes (c.ab 0 + 89#64) [0#8] 1 rfl) with [hb89] as u89
    iMod (ptsTo_forget_bytes (c.ab 0 + 90#64) (List.replicate 6 0#8) 6 rfl) with [hb90] as u90
    iMod (ptsTo_forget_u64 (c.ab 0 + 80#64 + 16#64) (BitVec.ofNat 64 n)) with [hlenN] as u96
    iMod (ptsTo_forget_bytes (c.ab 0 + 80#64 + 24#64) tail16 16 htail16) with [ht16] as u104
    iDestruct (Entails.of_eq (uninit128_join_bl (c.ab 0))) with
      [hu80 u80 u81 u88 u89 u90 u96 u104 hu8_top] as ha0
    have herr : tryFromIdentityKeyPair c.bs = .error (.badKeyLength n) := by
      unfold tryFromIdentityKeyPair decodeIdentityKey; rw [hdec]; dsimp only; rw [hbl]; rfl
    rw [show (BitVec.ofNat 64 n &&& 0xffffffffffffff00#64) ||| (BitVec.ofNat 64 n &&& 0xff#64) =
        BitVec.ofNat 64 n by
      rw [← BitVec.and_or_distrib_left,
          show (0xffffffffffffff00#64 : BitVec 64) ||| 0xff#64 = BitVec.allOnes 64 from rfl,
          BitVec.and_allOnes]]
    iApply (b49_spe c 9 (.badKeyLength n) (BitVec.ofNat 64 n) pubPtr privPtr pubCap privCap pa sa herr
      (by decide) (by decide) (fun _ h => h) hcPub hpPub hcPriv hpPriv hpa hsa); iFrame!
  · exfalso; revert hb2; decide

private theorem b24_val (c : IdkpCtx onExit pl ctx) (pubPtr privPtr : BitVec 64) (pubCap privCap pa sa : Nat)
    (st : IdentityKeyPairStructure) (hdec : IdentityKeyPairStructure.decode c.bs = some st)
    (hlePub : st.publicKey.length ≤ pubCap) (hcPub : pubCap < 2 ^ 63)
    (hpPub : pubPtr ≠ 0#64) (hbdPub : pubPtr.toNat + pubCap ≤ 2 ^ 64)
    (hlePriv : st.privateKey.length ≤ privCap) (hcPriv : privCap < 2 ^ 63)
    (hpPriv : privPtr ≠ 0#64) (hbdPriv : privPtr.toNat + privCap ≤ 2 ^ 64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 128 ∗ ptsToUninit (c.ab 1) 8 ∗
      VecBufOwn c.m.Block pubPtr pubCap st.publicKey ∗
      VecBufOwn c.m.Block privPtr privCap st.privateKey ∗
      ptsToUninit c.sretPtr 72 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 24 [.i64 pubPtr, .i64 (BitVec.ofNat 64 st.publicKey.length),
        .i64 (BitVec.ofNat 64 st.privateKey.length), .i64 c.sretPtr,
        .i64 (speTagBaseWord + 9#64), .i64 (BitVec.ofNat 64 pubCap),
        .i64 privPtr, .i64 (BitVec.ofNat 64 privCap)] := by
  iStart as [#hctx [ha0 [ha1 [hpub [hpriv [hsret [hsl hheap]]]]]]]
  iDestruct (Entails.of_eq (uninit128_split_val (c.ab 0))) with [ha0] as [hu80 [hu40 hu8_top]]
  wp_steps
  have h80_40 : (c.ab 0 + 80#64).toNat + 40 ≤ 2 ^ 64 := by have := c.hab0; bv_omega
  have hpub_bd : pubPtr.toNat + st.publicKey.length ≤ 2 ^ 64 := by omega
  have hsb := prostDecodeSubStack_bounds c.m
  iDestruct (Entails.of_eq (vecBufOwn_split c.m.Block pubPtr pubCap st.publicKey)) with [hpub] as [hpubBytes hpubRest]
  v2_call_idkp 4 gs2 g0 (publicKeyDeserializeSpec (c.ab 0 + 80#64) pubPtr .full st.publicKey)
    (public_key_try_from_sym_ok (c.ab 0 + 80#64) pubPtr .full st.publicKey c.hpl c.hcore c.hlog c.hlog_align c.hlog_bnd)
    stack (have := c.hst; dsimp [publicKeyDeserializeSpec]; omega)
  iSplitR [hu80 hu8_top ha1 hpubRest hpriv hsret hsl hheap]
  · dsimp only [publicKeyDeserializeSpec]; iSplitL []
    · iPureIntro; exact ⟨by bv_omega, rfl, rfl, by omega, h80_40, hpub_bd⟩
    iFrame!
  iIntros hpost
  dsimp only [publicKeyDeserializeSpec]
  iDestruct hpost as [hpubBytes hpkRes]
  iDestruct (Entails.of_eq (vecBufOwn_split c.m.Block pubPtr pubCap st.publicKey).symm) with [hpubBytes hpubRest] as hpub
  iMod (vecBufOwn_clear c.m.Block pubPtr pubCap st.publicKey hlePub hbdPub) with [hpub] as hpubCl
  rcases pubKeyDeser_exhaustive st.publicKey with hnk | ⟨t, hbt⟩ | ⟨n, hbl⟩ | ⟨pk, hpk⟩
  · rw [hnk]; dsimp only [CurvePubKeyResultOwn]
    iDestruct hpkRes as ⟨%pad7, %tail24, %hpkp, ht0, hp7, hw8, ht24⟩
    obtain ⟨_, hpad7, htail24⟩ := hpkp
    have hsplit8 : ptsTo (c.ab 0 + 80#64 + 8#64) .full (leBytes64 0#64) =
        (ptsToU8 (c.ab 0 + 88#64) .full 0#8 ∗ ptsToU8 (c.ab 0 + 89#64) .full 0#8 ∗
         ptsTo (c.ab 0 + 90#64) .full (List.replicate 6 0#8)) := by
      rw [show (c.ab 0 + 80#64) + 8#64 = c.ab 0 + 88#64 by bv_omega,
          show leBytes64 0#64 = [0#8] ++ [0#8] ++ List.replicate 6 0#8 from rfl]
      unfold ptsToU8; rw [ptsTo_append (by decide), ptsTo_append (by decide)]
      simp [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    iDestruct (Entails.of_eq hsplit8) with [hw8] as [hb88 [hb89 hb90]]
    dsimp only [ptsToU8, ptsToU64]
    wp_steps_norm; wp_branch hb; · exfalso; revert hb; decide
    wp_steps_norm; wp_branch hb2; · exfalso; revert hb2; decide
    wp_steps_norm; wp_branch hb3; · exfalso; revert hb3; decide
    wp_steps_norm; wp_jump; wp_steps_norm; wp_jump
    iMod (vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv) with [hpriv] as hprivCl
    iMod (ptsTo_forget_bytes (c.ab 0 + 80#64) [1#8] 1 rfl) with [ht0] as u80
    rw [show c.ab 0 + BitVec.ofNat 64 (80 + 1) = c.ab 0 + 80#64 + 1#64 by bv_omega,
        show c.ab 0 + BitVec.ofNat 64 (80 + 16) = c.ab 0 + 80#64 + 16#64 by bv_omega]
    iMod (ptsTo_forget_bytes (c.ab 0 + 80#64 + 1#64) pad7 7 hpad7) with [hp7] as u81
    iMod (ptsTo_forget_bytes (c.ab 0 + 88#64) [0#8] 1 rfl) with [hb88] as u88
    iMod (ptsTo_forget_bytes (c.ab 0 + 89#64) [0#8] 1 rfl) with [hb89] as u89
    iMod (ptsTo_forget_bytes (c.ab 0 + 90#64) (List.replicate 6 0#8) 6 rfl) with [hb90] as u90
    iMod (ptsTo_forget_bytes (c.ab 0 + 80#64 + 16#64) tail24 24 htail24) with [ht24] as u96
    iDestruct (Entails.of_eq (uninit128_join_nk (c.ab 0))) with
      [hu80 u80 u81 u88 u89 u90 u96 hu8_top] as ha0
    have herr : tryFromIdentityKeyPair c.bs = .error .noKeyTypeIdentifier := by
      unfold tryFromIdentityKeyPair decodeIdentityKey; rw [hdec]; dsimp only; rw [hnk]; rfl
    iApply (b49_spe c 7 .noKeyTypeIdentifier 0#64 pubPtr privPtr pubCap privCap pa sa herr
      (by decide) (by decide) (fun _ h => h) hcPub hpPub hcPriv hpPriv hpa hsa); iFrame!
  · rw [hbt]; dsimp only [CurvePubKeyResultOwn]
    iDestruct hpkRes as ⟨%pad7, %tail30, %hpkp, ht0, hp7, hw2, ht30⟩
    obtain ⟨_, hpad7, htail30⟩ := hpkp
    have hsplit2 : ptsTo (c.ab 0 + 80#64 + 8#64) .full [1#8, t] =
        (ptsToU8 (c.ab 0 + 88#64) .full 1#8 ∗ ptsToU8 (c.ab 0 + 89#64) .full t) := by
      rw [show (c.ab 0 + 80#64) + 8#64 = c.ab 0 + 88#64 by bv_omega]; unfold ptsToU8
      rw [show [1#8, t] = [1#8] ++ [t] from rfl, ptsTo_append (by simp), List.length_singleton, BitVec.add_assoc]; rfl
    iDestruct (Entails.of_eq hsplit2) with [hw2] as [hb88 hb89]
    dsimp only [ptsToU8]
    wp_steps_norm; wp_branch hb; · exfalso; revert hb; decide
    wp_steps_norm; wp_branch hb2; · exfalso; revert hb2; decide
    wp_steps_norm; wp_branch hb3
    · wp_steps_norm; wp_jump; wp_steps_norm; wp_jump
      iMod (vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv) with [hpriv] as hprivCl
      iMod (ptsTo_forget_bytes (c.ab 0 + 80#64) [1#8] 1 rfl) with [ht0] as u80
      rw [show c.ab 0 + BitVec.ofNat 64 (80 + 1) = c.ab 0 + 80#64 + 1#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (80 + 10) = c.ab 0 + 80#64 + 10#64 by bv_omega]
      iMod (ptsTo_forget_bytes (c.ab 0 + 80#64 + 1#64) pad7 7 hpad7) with [hp7] as u81
      iMod (ptsTo_forget_bytes (c.ab 0 + 88#64) [1#8] 1 rfl) with [hb88] as u88
      iMod (ptsTo_forget_bytes (c.ab 0 + 89#64) [t] 1 rfl) with [hb89] as u89
      iMod (ptsTo_forget_bytes (c.ab 0 + 80#64 + 10#64) tail30 30 htail30) with [ht30] as u90
      iDestruct (Entails.of_eq (uninit128_join_bt (c.ab 0))) with
        [hu80 u80 u81 u88 u89 u90 hu8_top] as ha0
      have herr : tryFromIdentityKeyPair c.bs = .error (.badKeyType t) := by
        unfold tryFromIdentityKeyPair decodeIdentityKey; rw [hdec]; dsimp only; rw [hbt]; rfl
      rw [show (speTagBaseWord + 9#64) - 1#64 = speTagBaseWord + 8#64 from rfl,
          show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 t) &&& 0xff#64 = BitVec.zeroExtend 64 t by
            generalize t = b; revert b; decide]
      iApply (b49_spe c 8 (.badKeyType t) (BitVec.zeroExtend 64 t) pubPtr privPtr pubCap privCap pa sa herr
        (by decide) (by decide) (fun _ h => h) hcPub hpPub hcPriv hpPriv hpa hsa); iFrame!
    · exfalso; revert hb3; decide
  · rw [hbl]; dsimp only [CurvePubKeyResultOwn]
    iDestruct hpkRes as ⟨%pad7, %tail16, %hpkp, ht0, hp7, hw8, hlenN, ht16⟩
    obtain ⟨_, hpad7, htail16⟩ := hpkp
    have hsplit8 : ptsTo (c.ab 0 + 80#64 + 8#64) .full (leBytes64 2#64) =
        (ptsToU8 (c.ab 0 + 88#64) .full 2#8 ∗ ptsToU8 (c.ab 0 + 89#64) .full 0#8 ∗
         ptsTo (c.ab 0 + 90#64) .full (List.replicate 6 0#8)) := by
      rw [show (c.ab 0 + 80#64) + 8#64 = c.ab 0 + 88#64 by bv_omega,
          show leBytes64 2#64 = [2#8] ++ [0#8] ++ List.replicate 6 0#8 from rfl]
      unfold ptsToU8; rw [ptsTo_append (by decide), ptsTo_append (by decide)]
      simp [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    iDestruct (Entails.of_eq hsplit8) with [hw8] as [hb88 [hb89 hb90]]
    dsimp only [ptsToU8, ptsToU64]
    rw [show c.ab 0 + 80#64 + 16#64 = c.ab 0 + 96#64 by bv_omega]
    wp_steps_norm; wp_branch hb; · exfalso; revert hb; decide
    iApply (b25_bad_len c pubPtr privPtr pubCap privCap pa sa n st pad7 tail16 hdec hbl hpad7 htail16
      hcPub hpPub hlePriv hcPriv hpPriv hbdPriv hpa hsa); iFrame!
  · rw [hpk]; dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
    iDestruct hpkRes as ⟨%pad7, %hpkp, ht0, [%_hpk hpkB], hp7⟩
    obtain ⟨_, hpad7⟩ := hpkp
    have hpk32 : pk.bytes.toList.length = 32 := pk.bytes.toList_length
    iDestruct (Entails.of_eq (ptsTo_split32_pk (c.ab 0 + 80#64 + 1#64) pk.bytes.toList hpk32))
      with [hpkB] as [pk0 [pk8 [pk9 [pk13 [pk15 [pk23 pk31]]]]]]
    dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64]
    rw [show c.ab 0 + 80#64 + 1#64 + 8#64 = c.ab 0 + 89#64 by bv_omega,
        show c.ab 0 + 80#64 + 1#64 + 9#64 = c.ab 0 + 90#64 by bv_omega,
        show c.ab 0 + 80#64 + 1#64 + 13#64 = c.ab 0 + 94#64 by bv_omega,
        show c.ab 0 + 80#64 + 1#64 + 15#64 = c.ab 0 + 96#64 by bv_omega,
        show c.ab 0 + 80#64 + 1#64 + 23#64 = c.ab 0 + 96#64 + 8#64 by bv_omega,
        show c.ab 0 + 80#64 + 1#64 + 31#64 = c.ab 0 + 112#64 by bv_omega,
        show c.ab 0 + 80#64 + 1#64 = c.ab 0 + 81#64 by bv_omega]
    wp_steps_norm; wp_branch hb
    · iApply (b28_ok c pubPtr privPtr pubCap privCap pa sa st pk pad7 hdec hpk hpad7
        hcPub hpPub hlePriv hcPriv hpPriv hbdPriv hpa hsa); iFrame!
    · exfalso; revert hb; decide

private theorem b4_cur_forget (c : IdkpCtx onExit pl ctx) (p : BitVec 64) (xs : List (BitVec 8)) :
    ProstBufCursorOwn (c.ab 1) (c.ab 0 + 16#64) p xs ⊢
      |==> (ptsToUninit (c.ab 1) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 16) := by
  iStart as hcur
  iMod (ptsTo_forget_cursor (c.ab 1) (c.ab 0 + 16#64) p xs) with [hcur] as [hb1 hs16]
  iMod (ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 16#64)) with [hb1] as hu1
  iModIntro; iFrame!

private theorem b3_cont (c : IdkpCtx onExit pl ctx)
    (curLen : Nat)
    (ih : ∀ m < curLen, ∀ (curBs : List (BitVec 8)) (st : IdentityKeyPairStructure) (s : c.B.S),
      curBs.length = m → 1 ≤ curBs.length → curBs.length ≤ c.bs.length →
      curBs = c.bs.drop (c.bs.length - curBs.length) →
      IdentityKeyPairStructure.decode c.bs =
        decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs →
      c.B.Inv s curBs.length →
      (□ ctx ∗ ptsToUninit (c.ab 0) 16 ∗
        ProstBufCursorOwn (c.ab 1) (c.ab 0 + 16#64)
          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - curBs.length)) curBs ∗
        c.B.Vec1 s (c.ab 0 + 32#64) st.publicKey ∗ c.B.Vec2 s (c.ab 0 + 56#64) st.privateKey ∗
        ptsToUninit (c.ab 0 + 80#64) 48 ∗ ptsToUninit c.sretPtr 72 ∗
        ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s) ⊢
        c.wp 4 [.i64 (c.ab 0 + 16#64), .i64 (BitVec.ofNat 64 curBs.length),
          .i64 (c.ab 0 + 24#64), .i64 (speTagBaseWord + 9#64), .i64 c.sretPtr])
    (st' : IdentityKeyPairStructure) (nextBs : List (BitVec 8)) (s' : c.B.S)
    (hlt : nextBs.length < curLen) (hle' : nextBs.length ≤ c.bs.length)
    (hd' : nextBs = c.bs.drop (c.bs.length - nextBs.length))
    (hinv' : IdentityKeyPairStructure.decode c.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs)
    (hs' : c.B.Inv s' nextBs.length) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 16 ∗
      ProstBufCursorOwn (c.ab 1) (c.ab 0 + 16#64)
        (c.slicePtr + BitVec.ofNat 64 (c.bs.length - nextBs.length)) nextBs ∗
      c.B.Vec1 s' (c.ab 0 + 32#64) st'.publicKey ∗ c.B.Vec2 s' (c.ab 0 + 56#64) st'.privateKey ∗
      ptsToUninit (c.ab 0 + 80#64) 48 ∗ ptsToUninit c.sretPtr 72 ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s') ⊢
      c.wp 3 [.i64 (speTagBaseWord + 9#64), .i64 c.sretPtr] := by
  have h16_16 : (ptsToUninit (c.ab 0) 16 ∗ ptsToUninit (c.ab 0 + 16#64) 16) = ptsToUninit (c.ab 0) 32 :=
    (uninit_split_2 (c.ab 0) 16 16 (by decide)).symm
  iStart as [#hctx [hu16 [hcur [hv1 [hv2 [hu48 [hsret [hsl hheap]]]]]]]]
  unfold ProstBufCursorOwn
  iDestruct hcur as [%hcp [hb1 [hp hlen]]]
  obtain ⟨hc168, hc32, hcur_bd⟩ := hcp
  dsimp only [ptsToU64]
  wp_steps
  by_cases hne : nextBs.length = 0
  · rw [hne]; wp_branch hb
    · have hnil : nextBs = [] := List.eq_nil_of_length_eq_zero hne
      have hdec : IdentityKeyPairStructure.decode c.bs = some st' := by
        rw [hinv', hnil]; unfold decodeFieldsLoop; rfl
      iDestruct (c.B.vec1_to_own s' (c.ab 0 + 32#64) st'.publicKey) with [hv1] as hv1
      iDestruct (c.B.vec2_to_own s' (c.ab 0 + 56#64) st'.privateKey) with [hv2] as hv2
      iDestruct (c.B.exit_ok s' nextBs.length hs') with [hheap] as hheap
      dsimp only [idkpErrHeap]
      iDestruct hheap as ⟨%pa', %sa', %hpas', hheap⟩
      obtain ⟨hpa', hsa'⟩ := hpas'
      unfold RustVecU8Own
      iDestruct hv1 as ⟨%pubCap, %pubPtr, %hp1p, hc1, hp1, hl1, hb1_buf⟩
      obtain ⟨_, hlePub, hcPub, hpPub, hbdPub⟩ := hp1p
      iDestruct hv2 as ⟨%privCap, %privPtr, %hp2p, hc2, hp2, hl2, hb2_buf⟩
      obtain ⟨_, hlePriv, hcPriv, hpPriv, hbdPriv⟩ := hp2p
      iDestruct (vecBufOwn_of_rustVec c.m.Block pubPtr pubCap st'.publicKey hlePub) with [hb1_buf] as hb1_buf
      iDestruct (vecBufOwn_of_rustVec c.m.Block privPtr privCap st'.privateKey hlePriv) with [hb2_buf] as hb2_buf
      dsimp only [ptsToU64]
      wp_steps
      rw [show c.ab 0 + BitVec.ofNat 64 (32 + 8) = c.ab 0 + 32#64 + 8#64 by bv_omega]
      wp_pair_at (c.ab 0 + 32#64)
      have hcmn : (BitVec.ofNat 64 pubCap + 1#64 == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro heq
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq)
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pubCap < 2 ^ 64)] at ht
        change (pubCap + 1) % 2 ^ 64 = 0 at ht; omega
      wp_branch hbniche
      · exfalso; simp [hcmn] at hbniche
      · wp_steps
        rw [show c.ab 0 + BitVec.ofNat 64 (56 + 8) = c.ab 0 + 64#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (56 + 16) = c.ab 0 + 64#64 + 8#64 by bv_omega]
        wp_pair_at (c.ab 0 + 64#64)
        rw [show c.ab 0 + BitVec.ofNat 64 (32 + 16) = c.ab 0 + 48#64 by bv_omega,
            show c.ab 0 + 56#64 = c.ab 0 + 48#64 + 8#64 by bv_omega]
        wp_pair_at (c.ab 0 + 48#64)
        wp_jump
        rw [show c.ab 0 + BitVec.ofNat 64 (16 + 8) = c.ab 0 + 16#64 + 8#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (32 + 8) = c.ab 0 + 32#64 + 8#64 by bv_omega,
            show c.ab 0 + 48#64 + 8#64 = c.ab 0 + 56#64 by bv_omega,
            show c.ab 0 + 48#64 = c.ab 0 + 32#64 + 16#64 by bv_omega,
            show c.ab 0 + 64#64 = c.ab 0 + 56#64 + 8#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (64 + 8) = c.ab 0 + 56#64 + 16#64 by bv_omega]
        iMod (ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 16#64)) with [hb1] as ha1
        iMod (ptsToU64_forget_both (c.ab 0 + 16#64) _ _) with [hp hlen] as hu16_2
        iMod (rustVec_hdr_forget (c.ab 0 + 32#64) _ _ _) with [hc1 hp1 hl1] as hu_v1
        iMod (rustVec_hdr_forget (c.ab 0 + 56#64) _ _ _) with [hc2 hp2 hl2] as hu_v2
        iDestruct (Entails.of_eq h16_16) with [hu16 hu16_2] as hu32
        have h24_24 : (ptsToUninit (c.ab 0 + 32#64) 24 ∗ ptsToUninit (c.ab 0 + 56#64) 24) =
            ptsToUninit (c.ab 0 + 32#64) 48 := by
          rw [← show (c.ab 0 + 32#64) + 24#64 = c.ab 0 + 56#64 by bv_omega]
          exact (uninit_split_2 (c.ab 0 + 32#64) 24 24 (by decide)).symm
        iDestruct (Entails.of_eq h24_24) with [hu_v1 hu_v2] as huv
        iDestruct (Entails.of_eq (uninit_split_2 (c.ab 0) 32 48 (by decide)).symm) with [hu32 huv] as hu80
        iDestruct (Entails.of_eq (uninit_split_2 (c.ab 0) 80 48 (by decide)).symm) with [hu80 hu48] as ha0
        iApply (b24_val c pubPtr privPtr pubCap privCap pa' sa' st' hdec
          hlePub hcPub hpPub hbdPub hlePriv hcPriv hpPriv hbdPriv hpa' hsa'); iFrame!
    · exfalso; simp at hb
  · wp_branch hb
    · exfalso
      have hcap := c.hbs_cap; unfold FILE_CAP at hcap
      exact hne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hb))
    · rw [show c.ab 0 + BitVec.ofNat 64 (16 + 8) = c.ab 0 + 16#64 + 8#64 by bv_omega]
      have hpack : (ptsTo (c.ab 1) .full (leBytes64 (c.ab 0 + 16#64)) ∗
          ptsTo (c.ab 0 + 16#64) .full (leBytes64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - nextBs.length))) ∗
          ptsTo (c.ab 0 + 16#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 nextBs.length))) ⊢
          ProstBufCursorOwn (c.ab 1) (c.ab 0 + 16#64)
            (c.slicePtr + BitVec.ofNat 64 (c.bs.length - nextBs.length)) nextBs :=
        pure_sepConj_intro_left ⟨hc168, hc32, hcur_bd⟩ Entails.rfl
      iDestruct (hpack) with [hb1 hp hlen] as hcur
      rw [show c.ab 0 + 16#64 + 8#64 = c.ab 0 + 24#64 by bv_omega]
      iApply (ih nextBs.length hlt nextBs st' s' rfl (by omega) hle' hd' hinv' hs'); iFrame!

private theorem b12_disp (c : IdkpCtx onExit pl ctx)
    (curBs : List (BitVec 8)) (st : IdentityKeyPairStructure) (s : c.B.S)
    (hpos : 1 ≤ curBs.length) (hle : curBs.length ≤ c.bs.length)
    (hinv : IdentityKeyPairStructure.decode c.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs)
    (hsinv : c.B.Inv s curBs.length)
    (hb3_cont : ∀ (st' : IdentityKeyPairStructure) (nextBs : List (BitVec 8)) (s' : c.B.S),
      nextBs.length < curBs.length → nextBs.length ≤ c.bs.length →
      nextBs = c.bs.drop (c.bs.length - nextBs.length) →
      IdentityKeyPairStructure.decode c.bs =
        decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs →
      c.B.Inv s' nextBs.length →
      (□ ctx ∗ ptsToUninit (c.ab 0) 16 ∗
        ProstBufCursorOwn (c.ab 1) (c.ab 0 + 16#64)
          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - nextBs.length)) nextBs ∗
        c.B.Vec1 s' (c.ab 0 + 32#64) st'.publicKey ∗ c.B.Vec2 s' (c.ab 0 + 56#64) st'.privateKey ∗
        ptsToUninit (c.ab 0 + 80#64) 48 ∗ ptsToUninit c.sretPtr 72 ∗
        ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s') ⊢
        c.wp 3 [.i64 (speTagBaseWord + 9#64), .i64 c.sretPtr])
    (key : BitVec 64) (rest : List (BitVec 8))
    (hrest_lt : rest.length + 1 ≤ curBs.length)
    (hd_rest : rest = c.bs.drop (c.bs.length - rest.length))
    (hdec_v : decodeVarint curBs = some (key, rest)) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 16 ∗
      ProstBufCursorOwn (c.ab 1) (c.ab 0 + 16#64)
        (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) rest ∗
      c.B.Vec1 s (c.ab 0 + 32#64) st.publicKey ∗ c.B.Vec2 s (c.ab 0 + 56#64) st.privateKey ∗
      ptsToUninit (c.ab 0 + 80#64) 48 ∗ ptsToUninit c.sretPtr 72 ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s) ⊢
      c.wp 12 [.i64 key, .i64 (speTagBaseWord + 9#64), .i64 c.sretPtr] := by
  have h16_16 : (ptsToUninit (c.ab 0) 16 ∗ ptsToUninit (c.ab 0 + 16#64) 16) = ptsToUninit (c.ab 0) 32 :=
    (uninit_split_2 (c.ab 0) 16 16 (by decide)).symm
  have hnone_of_dk : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none →
      IdentityKeyPairStructure.decode c.bs = none := by
    intro hfail; rw [hinv]; cases hc : curBs.length with
    | zero => omega
    | succ _ => unfold decodeFieldsLoop; cases hcb : curBs with
      | nil => simp [hcb] at hc | cons _ _ => simp [hcb] at hfail ⊢; rw [hfail]
  have hnone_of_mf : ∀ (tag : Nat) (wt : WireType),
      CryptoVerification.LibsignalProtoCodec.decodeKey curBs = some ((tag, wt), rest) →
      IdentityKeyPairStructure.mergeField st tag wt rest = none →
      IdentityKeyPairStructure.decode c.bs = none := by
    intro tag wt hdk hfail; rw [hinv]; cases hc : curBs.length with
    | zero => omega
    | succ _ => unfold decodeFieldsLoop; cases hcb : curBs with
      | nil => simp [hcb] at hc | cons _ _ => simp only [hcb] at hdk ⊢; simp only [hdk, hfail]
  iStart as [#hctx [hu16 [hcur [hv1 [hv2 [hu48 [hsret [hsl hheap]]]]]]]]
  wp_steps
  by_cases hhi : key >>> 32 = 0#64
  · wp_branch hb_hi
    · exfalso; simp [hhi] at hb_hi
    · have hkey_lt32 : key.toNat < 2 ^ 32 := by
        have h := congrArg BitVec.toNat hhi
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
        change key.toNat / 2 ^ 32 = 0 at h; omega
      wp_steps
      by_cases hwt6 : (key &&& 7#64).toNat < 6
      · wp_branch hb_wt
        · exfalso
          have h6 : 6#64 ≤ (key &&& 7#64) := by simpa [AtomSep.conditionHolds_CS_subPState] using hb_wt
          rw [BitVec.le_def] at h6; change 6 ≤ (key &&& 7#64).toNat at h6; omega
        · have hwt_ex : ∃ wt : WireType, WireType.ofNat? (key &&& 7#64).toNat = some wt ∧
              (key &&& 7#64) = BitVec.ofNat 64 wt.toNat := by
            interval_cases hv : (key &&& 7#64).toNat
            · exact ⟨.varint, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
            · exact ⟨.sixtyFourBit, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
            · exact ⟨.lengthDelimited, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
            · exact ⟨.startGroup, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
            · exact ⟨.endGroup, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
            · exact ⟨.thirtyTwoBit, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
          rcases hwt_ex with ⟨wt, hwt_of, hwt_eq⟩
          have hmod8 : key.toNat % 8 = (key &&& 7#64).toNat := by
            rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl,
              Nat.and_two_pow_sub_one_eq_mod key.toNat 3]
          wp_steps
          set tag32 := (key.truncate 32) >>> 3
          have htag_toNat : tag32.toNat = key.toNat / 8 := by
            dsimp only [tag32]
            rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt hkey_lt32, Nat.shiftRight_eq_div_pow]
          by_cases htag0 : tag32 = 0#32
          · wp_branch hb_t0
            · have hdk_none : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none := by
                unfold CryptoVerification.LibsignalProtoCodec.decodeKey; rw [hdec_v]; dsimp only
                rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hmod8, hwt_of]
                have hz : key.toNat / 8 = 0 := by rw [← htag_toNat, htag0]; rfl
                simp [hz]
              iMod (b4_cur_forget c _ rest) with [hcur] as [ha1 hu16_2]
              iDestruct (Entails.of_eq h16_16) with [hu16 hu16_2] as hu32
              iDestruct (Entails.of_eq (uninit_split_2 (c.ab 0 + 80#64) 8 40 (by decide))) with [hu48] as [hu80 hu40]
              rw [show (c.ab 0 + 80#64) + 8#64 = c.ab 0 + 88#64 by bv_omega]
              iMaterialize hu40 as ⟨%pad40, %hpad40, hp40⟩
              iDestruct (c.B.vec1_to_own s _ _) with [hv1] as hv1
              iDestruct (c.B.vec2_to_own s _ _) with [hv2] as hv2
              iDestruct (c.B.exit_from s curBs.length hsinv hpos) with [hheap] as hheap
              dsimp only [idkpErrPushHeap]
              iDestruct hheap as ⟨%pa1, %sa1, %hp1s, hheap⟩
              obtain ⟨hpaF, hsaF, hpaM, hsaM⟩ := hp1s
              wp_steps; wp_jump
              rw [show (speTagBaseWord + 9#64) - 4#64 = speTagBaseWord + BitVec.ofNat 64 5 from rfl]
              iApply (b35_from c 5 pad40 st pa1 sa1 (hnone_of_dk hdk_none) (by decide) hpad40
                hpaF hsaF hpaM hsaM); iFrame!
            · exfalso; simp [htag0] at hb_t0
          · wp_branch hb_t0
            · exfalso; simp [htag0] at hb_t0
            · have htag_pos : 0 < key.toNat / 8 := by
                by_contra hz; apply htag0; apply BitVec.eq_of_toNat_eq
                rw [htag_toNat]; change key.toNat / 8 = 0; omega
              have hdk_some : CryptoVerification.LibsignalProtoCodec.decodeKey curBs =
                  some ((key.toNat / 8, wt), rest) := by
                unfold CryptoVerification.LibsignalProtoCodec.decodeKey; rw [hdec_v]; dsimp only
                rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hmod8, hwt_of]
                simp [show ¬(key.toNat / 8 < 1) by omega]
              wp_steps; rw [tag_ze64_trunc32 tag32]
              by_cases htag2 : tag32 = 2#32
              · wp_branch hb_t2
                · wp_steps; rw [hwt_eq]
                  iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest))
                    with [hsl] as [hslPre hslRest]
                  v2_call_idkp 7 g3 g1
                    (idkpBytesMergeSpec c.B.Inv c.B.Vec2 c.B.Vec1 c.B.Heap c.m.Block
                      (idkpErrPushHeap c.m c.physMin c.slotsMin) s wt (c.ab 0 + 56#64)
                      (c.ab 1) (c.ab 0 + 16#64) (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length))
                      c.dqSlice st.privateKey rest c.subStack)
                    (c.B.bytes_merge_2_ok s curBs.length wt (c.ab 0 + 56#64) (c.ab 1) (c.ab 0 + 16#64)
                      (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) st.privateKey rest hsinv hrest_lt)
                    stack (exact Nat.le_refl _)
                  iSplitR [hu16 hv1 hu48 hsret hslPre]
                  · dsimp only [idkpBytesMergeSpec]; iSplitL []
                    · iPureIntro; exact ⟨wt_ofNat64_trunc8 wt, by bv_omega, rfl, by have := c.hbs_cap; unfold FILE_CAP at *; omega⟩
                    iFrame!
                  iIntros %ret0 hpost
                  dsimp only [idkpBytesMergeSpec]
                  cases hmb : mergeBytes wt rest with
                  | none =>
                    dsimp only
                    iDestruct hpost as [hv2 [hb1 [hs16 [hslRest [herr0 hheap]]]]]
                    iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest).symm)
                      with [hslPre hslRest] as hsl
                    iDestruct (prostDecodeErr0Own_peek_nz c.m.Block _) with [herr0] as [%hbm_nz herr0]
                    wp_branch hb_err
                    · have hfail : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest = none := by
                        have h2 : key.toNat / 8 = 2 := by rw [← htag_toNat, htag2]; rfl
                        rw [h2]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                      iMod (ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 16#64)) with [hb1] as ha1
                      iDestruct (Entails.of_eq h16_16) with [hu16 hs16] as hu32
                      iDestruct (Entails.of_eq (uninit_split_2 (c.ab 0 + 80#64) 8 40 (by decide))) with [hu48] as [hu80 hu40]
                      rw [show (c.ab 0 + 80#64) + 8#64 = c.ab 0 + 88#64 by bv_omega]
                      iDestruct (c.B.vec1_to_own s _ _) with [hv1] as hv1
                      dsimp only [idkpErrPushHeap]
                      iDestruct hheap as ⟨%pa2, %sa2, %hp2s, hheap⟩
                      obtain ⟨hpaF, hsaF, hpaM, hsaM⟩ := hp2s
                      wp_steps_norm; wp_jump
                      iApply (b57_push c ret0 _ _ 11#64 st pa2 sa2
                        (hnone_of_mf (key.toNat / 8) wt hdk_some hfail) hpaF hsaF hpaM hsaM); iFrame!
                    · exfalso; exact hbm_nz (by simpa [bne_iff_ne] using hb_err)
                  | some val =>
                    dsimp only; rcases val with ⟨v', nextBs⟩
                    iDestruct hpost as ⟨%s', %hbmp, hv2, hcur, hslRest, hheap⟩
                    obtain ⟨hbm_z, hs'inv, hvo⟩ := hbmp
                    iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest).symm)
                      with [hslPre hslRest] as hsl
                    have hnext_suf := mergeBytes_some_suffix hmb
                    have hnext_lt : nextBs.length < curBs.length := by have := hnext_suf.2.1; omega
                    have hd_next : nextBs = c.bs.drop (c.bs.length - nextBs.length) :=
                      (drop_chain (by omega) hd_rest (by have := hnext_suf.2.1; omega) hnext_suf.2.2).2
                    have hinv_next : IdentityKeyPairStructure.decode c.bs =
                        decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length { st with privateKey := v' } nextBs := by
                      have h2 : key.toNat / 8 = 2 := by rw [← htag_toNat, htag2]; rfl
                      have hmf : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest =
                          some ({ st with privateKey := v' }, nextBs) := by
                        rw [h2]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                      rw [hinv]; exact idkp_decodeFieldsLoop_step (by omega) hdk_some hmf hnext_lt
                    wp_branch hb_err
                    · exfalso; simp [hbm_z] at hb_err
                    · rw [show c.bs.length - rest.length + (rest.length - nextBs.length) =
                            c.bs.length - nextBs.length by have := hnext_suf.2.1; omega, ← hvo]
                      iApply (hb3_cont { st with privateKey := v' } nextBs s' hnext_lt (by omega) hd_next hinv_next hs'inv)
                      iFrame!
                · exfalso; simp [htag2] at hb_t2
              · wp_branch hb_t2
                · exfalso; simp [htag2] at hb_t2
                · wp_steps; rw [tag_ze64_trunc32 tag32]
                  by_cases htag1 : tag32 = 1#32
                  · wp_branch hb_t1
                    · exfalso; simp [htag1] at hb_t1
                    · wp_steps; rw [hwt_eq]
                      iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest))
                        with [hsl] as [hslPre hslRest]
                      v2_call_idkp 7 g3 g1
                        (idkpBytesMergeSpec c.B.Inv c.B.Vec1 c.B.Vec2 c.B.Heap c.m.Block
                          (idkpErrPushHeap c.m c.physMin c.slotsMin) s wt (c.ab 0 + 32#64)
                          (c.ab 1) (c.ab 0 + 16#64) (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length))
                          c.dqSlice st.publicKey rest c.subStack)
                        (c.B.bytes_merge_1_ok s curBs.length wt (c.ab 0 + 32#64) (c.ab 1) (c.ab 0 + 16#64)
                          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) st.publicKey rest hsinv hrest_lt)
                        stack (exact Nat.le_refl _)
                      iSplitR [hu16 hv2 hu48 hsret hslPre]
                      · dsimp only [idkpBytesMergeSpec]; iSplitL []
                        · iPureIntro; exact ⟨wt_ofNat64_trunc8 wt, by bv_omega, rfl, by have := c.hbs_cap; unfold FILE_CAP at *; omega⟩
                        iFrame!
                      iIntros %ret0 hpost
                      dsimp only [idkpBytesMergeSpec]
                      cases hmb : mergeBytes wt rest with
                      | none =>
                        dsimp only
                        iDestruct hpost as [hv1 [hb1 [hs16 [hslRest [herr0 hheap]]]]]
                        iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest).symm)
                          with [hslPre hslRest] as hsl
                        iDestruct (prostDecodeErr0Own_peek_nz c.m.Block _) with [herr0] as [%hbm_nz herr0]
                        wp_branch hb_err
                        · exfalso; exact hbm_nz (by simpa [bne_iff_ne] using hb_err)
                        · wp_jump
                          have hfail : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest = none := by
                            have h1 : key.toNat / 8 = 1 := by rw [← htag_toNat, htag1]; rfl
                            rw [h1]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                          iMod (ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 16#64)) with [hb1] as ha1
                          iDestruct (Entails.of_eq h16_16) with [hu16 hs16] as hu32
                          iDestruct (Entails.of_eq (uninit_split_2 (c.ab 0 + 80#64) 8 40 (by decide))) with [hu48] as [hu80 hu40]
                          rw [show (c.ab 0 + 80#64) + 8#64 = c.ab 0 + 88#64 by bv_omega]
                          iDestruct (c.B.vec2_to_own s _ _) with [hv2] as hv2
                          dsimp only [idkpErrPushHeap]
                          iDestruct hheap as ⟨%pa2, %sa2, %hp2s, hheap⟩
                          obtain ⟨hpaF, hsaF, hpaM, hsaM⟩ := hp2s
                          wp_steps_norm; wp_jump
                          iApply (b57_push c ret0 _ _ 10#64 st pa2 sa2
                            (hnone_of_mf (key.toNat / 8) wt hdk_some hfail) hpaF hsaF hpaM hsaM); iFrame!
                      | some val =>
                        dsimp only; rcases val with ⟨v', nextBs⟩
                        iDestruct hpost as ⟨%s', %hbmp, hv1, hcur, hslRest, hheap⟩
                        obtain ⟨hbm_z, hs'inv, hvo⟩ := hbmp
                        iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest).symm)
                          with [hslPre hslRest] as hsl
                        have hnext_suf := mergeBytes_some_suffix hmb
                        have hnext_lt : nextBs.length < curBs.length := by have := hnext_suf.2.1; omega
                        have hd_next : nextBs = c.bs.drop (c.bs.length - nextBs.length) :=
                          (drop_chain (by omega) hd_rest (by have := hnext_suf.2.1; omega) hnext_suf.2.2).2
                        have hinv_next : IdentityKeyPairStructure.decode c.bs =
                            decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length { st with publicKey := v' } nextBs := by
                          have h1 : key.toNat / 8 = 1 := by rw [← htag_toNat, htag1]; rfl
                          have hmf : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest =
                              some ({ st with publicKey := v' }, nextBs) := by
                            rw [h1]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                          rw [hinv]; exact idkp_decodeFieldsLoop_step (by omega) hdk_some hmf hnext_lt
                        wp_branch hb_err
                        · rw [show c.bs.length - rest.length + (rest.length - nextBs.length) =
                                c.bs.length - nextBs.length by have := hnext_suf.2.1; omega, ← hvo]
                          iApply (hb3_cont { st with publicKey := v' } nextBs s' hnext_lt (by omega) hd_next hinv_next hs'inv)
                          iFrame!
                        · exfalso; simp [hbm_z] at hb_err
                  · wp_branch hb_t1
                    · wp_steps; rw [hwt_eq, show BitVec.zeroExtend 64 100#32 = 100#64 from rfl]
                      iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest))
                        with [hsl] as [hslPre hslRest]
                      v2_call_idkp 6 g4 g1
                        (idkpSkipFieldSpec c.m.Block (c.B.Heap s) (idkpErrHeap c.m c.physMin c.slotsMin)
                          wt tag32 (c.ab 1) (c.ab 0 + 16#64)
                          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) c.dqSlice rest c.subStack)
                        (c.B.skip_field_ok s curBs.length wt tag32 (c.ab 1) (c.ab 0 + 16#64)
                          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) rest hsinv hrest_lt)
                        stack (exact Nat.le_refl _)
                      iSplitR [hu16 hv1 hv2 hu48 hsret hslPre]
                      · dsimp only [idkpSkipFieldSpec]; iSplitL []
                        · iPureIntro; exact ⟨wt_ofNat64_trunc8 wt, tag_ze64_trunc32 tag32, rfl, by decide,
                            by have := c.hbs_cap; unfold FILE_CAP at *; omega⟩
                        iFrame!
                      iIntros %ret0 hpost
                      dsimp only [idkpSkipFieldSpec]
                      iDestruct hpost as [hslRest hskPost]
                      iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest).symm)
                        with [hslPre hslRest] as hsl
                      have hne1 : key.toNat / 8 ≠ 1 := fun h => htag1 (BitVec.eq_of_toNat_eq (by rw [htag_toNat, h]; rfl))
                      have hne2 : key.toNat / 8 ≠ 2 := fun h => htag2 (BitVec.eq_of_toNat_eq (by rw [htag_toNat, h]; rfl))
                      cases hsk : skipField (2 * rest.length + 2) recursionLimit tag32.toNat wt rest with
                      | none =>
                        dsimp only
                        iDestruct hskPost as [hb1 [hs16 [herr0 hheap]]]
                        iDestruct (prostDecodeErr0Own_peek_nz c.m.Block _) with [herr0] as [%hsk_nz herr0]
                        wp_branch hb_err
                        · exfalso; exact hsk_nz (by simpa [bne_iff_ne] using hb_err)
                        · wp_jump; wp_steps; wp_jump
                          have hfail : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest = none := by
                            unfold IdentityKeyPairStructure.mergeField skipUnknown
                            cases htagv : key.toNat / 8 with
                            | zero => rw [← htag_toNat] at htagv; rw [htagv] at hsk; simp [hsk]
                            | succ m1 => cases m1 with
                              | zero => exact absurd htagv hne1
                              | succ m2 => cases m2 with
                                | zero => exact absurd htagv hne2
                                | succ _ => rw [← htag_toNat] at htagv; rw [htagv] at hsk; simp [hsk]
                          iDestruct (prostDecodeErr0Own_to_box4 c.m.Block _) with [herr0] as hbox
                          iMod (ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 16#64)) with [hb1] as ha1
                          iDestruct (Entails.of_eq h16_16) with [hu16 hs16] as hu32
                          iDestruct (c.B.vec1_to_own s _ _) with [hv1] as hv1
                          iDestruct (c.B.vec2_to_own s _ _) with [hv2] as hv2
                          dsimp only [idkpErrHeap]
                          iDestruct hheap as ⟨%pa2, %sa2, %hp2s, hheap⟩
                          obtain ⟨hpa2, hsa2⟩ := hp2s
                          iApply (b37_err c ret0 st pa2 sa2 (hnone_of_mf (key.toNat / 8) wt hdk_some hfail) hpa2 hsa2)
                          iFrame!
                      | some nextBs =>
                        dsimp only
                        iDestruct hskPost as [%hsk_z [hcur hheap]]
                        have hnext_suf := skipField_some_suffix (2 * rest.length + 2) recursionLimit tag32.toNat wt rest nextBs hsk
                        have hnext_lt : nextBs.length < curBs.length := by omega
                        have hd_next : nextBs = c.bs.drop (c.bs.length - nextBs.length) :=
                          (drop_chain (by omega) hd_rest hnext_suf.1 hnext_suf.2).2
                        have hinv_next : IdentityKeyPairStructure.decode c.bs =
                            decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st nextBs := by
                          have hmf : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest = some (st, nextBs) := by
                            unfold IdentityKeyPairStructure.mergeField skipUnknown
                            cases htagv : key.toNat / 8 with
                            | zero => rw [← htag_toNat] at htagv; rw [htagv] at hsk; simp [hsk]
                            | succ m1 => cases m1 with
                              | zero => exact absurd htagv hne1
                              | succ m2 => cases m2 with
                                | zero => exact absurd htagv hne2
                                | succ _ => rw [← htag_toNat] at htagv; rw [htagv] at hsk; simp [hsk]
                          rw [hinv]; exact idkp_decodeFieldsLoop_step (by omega) hdk_some hmf hnext_lt
                        wp_branch hb_err
                        · rw [show c.bs.length - rest.length + (rest.length - nextBs.length) =
                                c.bs.length - nextBs.length by have := hnext_suf.1; omega]
                          iApply (hb3_cont st nextBs s hnext_lt (by omega) hd_next hinv_next
                            (c.B.inv_shrink hsinv (Nat.le_of_lt hnext_lt))); iFrame!
                        · exfalso; simp [hsk_z] at hb_err
                    · exfalso; simp [htag1] at hb_t1
      · wp_branch hb_wt
        · have hdk_none : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none := by
            unfold CryptoVerification.LibsignalProtoCodec.decodeKey
            have hmod8 : key.toNat % 8 = (key &&& 7#64).toNat := by
              rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl,
                Nat.and_two_pow_sub_one_eq_mod key.toNat 3]
            have hwn : WireType.ofNat? (key &&& 7#64).toNat = none := by
              have hlt8 : (key &&& 7#64).toNat < 8 := by
                rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl]
                exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
              interval_cases (key &&& 7#64).toNat <;> rfl
            rw [hdec_v]; dsimp only
            rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hmod8, hwn]
          iMod (b4_cur_forget c _ rest) with [hcur] as [ha1 hu16_2]
          iDestruct (Entails.of_eq h16_16) with [hu16 hu16_2] as hu32
          iDestruct (Entails.of_eq (uninit48_split_8_8_32 (c.ab 0 + 80#64))) with [hu48] as [hu80 [hu88 hu32p]]
          rw [show (c.ab 0 + 80#64) + 8#64 = c.ab 0 + BitVec.ofNat 64 (128 + 18446744073709551576) by bv_omega,
              show (c.ab 0 + 80#64) + 16#64 = c.ab 0 + 96#64 by bv_omega]
          iMaterialize hu32p as ⟨%pad32, %hpad32, hp32⟩
          iDestruct (c.B.vec1_to_own s _ _) with [hv1] as hv1
          iDestruct (c.B.vec2_to_own s _ _) with [hv2] as hv2
          iDestruct (c.B.exit_from s curBs.length hsinv hpos) with [hheap] as hheap
          dsimp only [idkpErrPushHeap]
          iDestruct hheap as ⟨%pa1, %sa1, %hp1s, hheap⟩
          obtain ⟨hpaF, hsaF, hpaM, hsaM⟩ := hp1s
          wp_steps; wp_jump
          rw [show BitVec.ofNat 64 (128 + 18446744073709551576) = 88#64 from rfl,
              show (0x8000000000000003#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 3 from rfl]
          iDestruct (Entails.of_eq (ptsToU64_join pad32 (by bv_omega : (c.ab 0 + 88#64) + 8#64 = c.ab 0 + 96#64) (by omega)))
            with [hu88 hp32] as hp40
          iApply (b35_from c 3 (leBytes64 (key &&& 7#64) ++ pad32) st pa1 sa1 (hnone_of_dk hdk_none)
            (by decide) (by simp [hpad32]) hpaF hsaF hpaM hsaM); iFrame!
        · exfalso
          have hlt6 : (key &&& 7#64) < 6#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hb_wt
          rw [BitVec.lt_def] at hlt6; change (key &&& 7#64).toNat < 6 at hlt6; omega
  · wp_branch hb_hi
    · have hdk_none : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none := by
        unfold CryptoVerification.LibsignalProtoCodec.decodeKey
        have hge : 2 ^ 32 ≤ key.toNat := by
          by_contra hlt; apply hhi; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          change key.toNat / 2 ^ 32 = 0; omega
        rw [hdec_v]; dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd hge h)]
      iMod (b4_cur_forget c _ rest) with [hcur] as [ha1 hu16_2]
      iDestruct (Entails.of_eq h16_16) with [hu16 hu16_2] as hu32
      iDestruct (Entails.of_eq (uninit48_split_8_8_32 (c.ab 0 + 80#64))) with [hu48] as [hu80 [hu88 hu32p]]
      rw [show (c.ab 0 + 80#64) + 8#64 = c.ab 0 + BitVec.ofNat 64 (128 + 18446744073709551576) by bv_omega,
          show (c.ab 0 + 80#64) + 16#64 = c.ab 0 + 96#64 by bv_omega]
      iMaterialize hu32p as ⟨%pad32, %hpad32, hp32⟩
      iDestruct (c.B.vec1_to_own s _ _) with [hv1] as hv1
      iDestruct (c.B.vec2_to_own s _ _) with [hv2] as hv2
      iDestruct (c.B.exit_from s curBs.length hsinv hpos) with [hheap] as hheap
      dsimp only [idkpErrPushHeap]
      iDestruct hheap as ⟨%pa1, %sa1, %hp1s, hheap⟩
      obtain ⟨hpaF, hsaF, hpaM, hsaM⟩ := hp1s
      wp_steps; wp_jump
      rw [show BitVec.ofNat 64 (128 + 18446744073709551576) = 88#64 from rfl,
          show (speTagBaseWord + 9#64) - 5#64 = speTagBaseWord + BitVec.ofNat 64 4 from rfl]
      iDestruct (Entails.of_eq (ptsToU64_join pad32 (by bv_omega : (c.ab 0 + 88#64) + 8#64 = c.ab 0 + 96#64) (by omega)))
        with [hu88 hp32] as hp40
      iApply (b35_from c 4 (leBytes64 key ++ pad32) st pa1 sa1 (hnone_of_dk hdk_none)
        (by decide) (by simp [hpad32]) hpaF hsaF hpaM hsaM); iFrame!
    · exfalso; simp [hhi] at hb_hi

private theorem b8_slice (c : IdkpCtx onExit pl ctx)
    (b0 : BitVec 8) (rest0 : List (BitVec 8)) (st : IdentityKeyPairStructure) (s : c.B.S)
    (hle_cons : (b0 :: rest0).length ≤ c.bs.length)
    (hd_cons : b0 :: rest0 = c.bs.drop (c.bs.length - (b0 :: rest0).length))
    (hcur_ptr_bd : (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)).toNat +
      (b0 :: rest0).length ≤ 2 ^ 64)
    (hc168 : (c.ab 1).toNat + 8 ≤ 2 ^ 64) (hc32 : (c.ab 0 + 16#64).toNat + 16 ≤ 2 ^ 64)
    (hinv : IdentityKeyPairStructure.decode c.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField (b0 :: rest0).length st (b0 :: rest0))
    (hsinv : c.B.Inv s (b0 :: rest0).length)
    (hb12_disp : ∀ (key : BitVec 64) (rest : List (BitVec 8)),
      rest.length + 1 ≤ (b0 :: rest0).length → rest = c.bs.drop (c.bs.length - rest.length) →
      decodeVarint (b0 :: rest0) = some (key, rest) →
      (□ ctx ∗ ptsToUninit (c.ab 0) 16 ∗
        ProstBufCursorOwn (c.ab 1) (c.ab 0 + 16#64)
          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) rest ∗
        c.B.Vec1 s (c.ab 0 + 32#64) st.publicKey ∗ c.B.Vec2 s (c.ab 0 + 56#64) st.privateKey ∗
        ptsToUninit (c.ab 0 + 80#64) 48 ∗ ptsToUninit c.sretPtr 72 ∗
        ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s) ⊢
        c.wp 12 [.i64 key, .i64 (speTagBaseWord + 9#64), .i64 c.sretPtr])
    (hpre_sl : 11 ≤ (b0 :: rest0).length ∨
      ((b0 :: rest0).getLast (List.cons_ne_nil b0 rest0)).getLsbD 7 = false) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 16 ∗ ptsToU64 (c.ab 1) .full (c.ab 0 + 16#64) ∗
      ptsToU64 (c.ab 0 + 16#64) .full (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) ∗
      ptsToU64 (c.ab 0 + 24#64) .full (BitVec.ofNat 64 (b0 :: rest0).length) ∗
      c.B.Vec1 s (c.ab 0 + 32#64) st.publicKey ∗ c.B.Vec2 s (c.ab 0 + 56#64) st.privateKey ∗
      ptsToUninit (c.ab 0 + 80#64) 48 ∗ ptsToUninit c.sretPtr 72 ∗
      ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - (b0 :: rest0).length)) ∗
      ptsTo (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) c.dqSlice (b0 :: rest0) ∗
      c.B.Heap s) ⊢
      c.wp 8 [.i64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)),
        .i64 (BitVec.ofNat 64 (b0 :: rest0).length), .i64 (c.ab 0 + 24#64),
        .i64 (c.ab 0 + 16#64), .i64 (speTagBaseWord + 9#64), .i64 c.sretPtr] := by
  have h16_16 : (ptsToUninit (c.ab 0) 16 ∗ ptsToUninit (c.ab 0 + 16#64) 16) = ptsToUninit (c.ab 0) 32 :=
    (uninit_split_2 (c.ab 0) 16 16 (by decide)).symm
  iStart as [#hctx [hu16 [hb1 [hp [hlen [hv1 [hv2 [hu48 [hsret [hslPre [hslCur hheap]]]]]]]]]]]
  iDestruct (Entails.of_eq (uninit_split_2 (c.ab 0 + 80#64) 24 24 (by decide))) with [hu48] as [hu24 hu24b]
  wp_steps
  v2_call_idkp 8 g3 g0
    (idkpVarintSliceSpec c.m.Block (c.B.Heap s) (idkpErrHeap c.m c.physMin c.slotsMin)
      (c.ab 0 + 80#64) (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length))
      c.dqSlice (b0 :: rest0) c.subStack)
    (c.B.varint_slice_ok s (b0 :: rest0) (c.ab 0 + 80#64)
      (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) hsinv (by simp))
    stack (exact Nat.le_refl _)
  iSplitR [hu16 hb1 hp hlen hv1 hv2 hu24b hsret hslPre]
  · dsimp only [idkpVarintSliceSpec]; iSplitL []
    · iPureIntro; exact ⟨by bv_omega, rfl, rfl, ⟨List.cons_ne_nil b0 rest0, hpre_sl⟩,
        by have := c.hbs_cap; unfold FILE_CAP at *; omega, by have := c.hab0; bv_omega, hcur_ptr_bd⟩
    iFrame!
  iIntros hpost
  dsimp only [idkpVarintSliceSpec]
  iDestruct hpost as [hslCur hdvPost]
  iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd hle_cons hd_cons).symm) with [hslPre hslCur] as hsl
  cases hdv : decodeVarint (b0 :: rest0) with
  | none =>
    dsimp only
    iDestruct hdvPost as ⟨%errPtr, %pad8, %hpad8, ht1, heptr, hp8, herr0, hheap⟩
    iDestruct (Entails.of_eq (ptsToU64_one_split (c.ab 0 + 80#64))) with [ht1] as [ht1a ht1b]
    dsimp only [ptsToU32, ptsToU64]
    rw [show c.ab 0 + 80#64 + 8#64 = c.ab 0 + 88#64 by bv_omega]
    wp_steps_norm; wp_branch hb_dv
    · wp_steps_norm; wp_jump
      have hnone_bs : IdentityKeyPairStructure.decode c.bs = none := by
        rw [hinv]; unfold decodeFieldsLoop CryptoVerification.LibsignalProtoCodec.decodeKey; simp [hdv]
      iDestruct (prostDecodeErr0Own_to_box4 c.m.Block errPtr) with [herr0] as hbox
      rw [show c.ab 0 + BitVec.ofNat 64 (80 + 4) = c.ab 0 + 80#64 + 4#64 by bv_omega,
          show c.ab 0 + 88#64 = c.ab 0 + 80#64 + 8#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (80 + 16) = c.ab 0 + 80#64 + 16#64 by bv_omega]
      iDestruct (Entails.of_eq (ptsToU64_one_split (c.ab 0 + 80#64)).symm) with [ht1a ht1b] as ht1
      iMod (ptsToU64_forget_both (c.ab 0 + 80#64) 1#64 errPtr) with [ht1 heptr] as u80_16
      iMod (ptsTo_forget_bytes (c.ab 0 + 80#64 + 16#64) pad8 8 hpad8) with [hp8] as u96_8
      iDestruct (Entails.of_eq (uninit_split_2 (c.ab 0 + 80#64) 16 8 (by decide)).symm) with [u80_16 u96_8] as u80_24
      rw [show c.ab 0 + BitVec.ofNat 64 (80 + 24) = c.ab 0 + 80#64 + 24#64 by bv_omega]
      iDestruct (Entails.of_eq (uninit_split_2 (c.ab 0 + 80#64) 24 24 (by decide)).symm) with [u80_24 hu24b] as hu48
      iMod (ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 16#64)) with [hb1] as ha1
      rw [show c.ab 0 + 24#64 = c.ab 0 + 16#64 + 8#64 by bv_omega]
      iMod (ptsToU64_forget_both (c.ab 0 + 16#64) _ _) with [hp hlen] as hu16_2
      iDestruct (Entails.of_eq h16_16) with [hu16 hu16_2] as hu32
      iDestruct (c.B.vec1_to_own s _ _) with [hv1] as hv1
      iDestruct (c.B.vec2_to_own s _ _) with [hv2] as hv2
      dsimp only [idkpErrHeap]
      iDestruct hheap as ⟨%pa2, %sa2, %hp2s, hheap⟩
      obtain ⟨hpa2, hsa2⟩ := hp2s
      iApply (b37_err c errPtr st pa2 sa2 hnone_bs hpa2 hsa2); iFrame!
    · exfalso; revert hb_dv; decide
  | some vr =>
    dsimp only; rcases vr with ⟨key, rest⟩
    obtain ⟨k, hk1, hkle, hr_drop⟩ := decodeVarintAux_suffix (b0 :: rest0) 0 0#64 key rest hdv
    have hrest_len : rest.length = (b0 :: rest0).length - k := by rw [hr_drop, List.length_drop]
    have hr_suf := suffix_of_drop_k hkle hr_drop
    iDestruct hdvPost as [ht0 [hkv [hadv hheap]]]
    iDestruct (Entails.of_eq (ptsToU64_zero_split (c.ab 0 + 80#64))) with [ht0] as [ht0a ht0b]
    dsimp only [ptsToU32, ptsToU64]
    rw [show c.ab 0 + 80#64 + 8#64 = c.ab 0 + 88#64 by bv_omega,
        show c.ab 0 + 80#64 + 16#64 = c.ab 0 + 96#64 by bv_omega]
    wp_steps_norm; wp_branch hb_dv
    · exfalso; revert hb_dv; decide
    · wp_steps_norm; wp_branch hb_uf
      · exfalso
        have hlt64 : (b0 :: rest0).length < 2 ^ 64 := by have := c.hbs_cap; unfold FILE_CAP at *; omega
        have hlt : BitVec.ofNat 64 (b0 :: rest0).length < BitVec.ofNat 64 ((b0 :: rest0).length - rest.length) := by
          simpa [AtomSep.conditionHolds_CC_subPState] using hb_uf
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega)] at hlt; omega
      · wp_steps_norm; wp_jump; wp_steps_norm; wp_jump
        rw [show c.ab 0 + BitVec.ofNat 64 (80 + 4) = c.ab 0 + 80#64 + 4#64 by bv_omega,
            show c.ab 0 + 88#64 = c.ab 0 + 80#64 + 8#64 by bv_omega,
            show c.ab 0 + 96#64 = c.ab 0 + 80#64 + 16#64 by bv_omega]
        iDestruct (Entails.of_eq (ptsToU64_zero_split (c.ab 0 + 80#64)).symm) with [ht0a ht0b] as ht0
        iMod (rustVec_hdr_forget (c.ab 0 + 80#64) 0#64 key _) with [ht0 hkv hadv] as u80_24
        rw [show c.ab 0 + BitVec.ofNat 64 (80 + 24) = c.ab 0 + 80#64 + 24#64 by bv_omega]
        iDestruct (Entails.of_eq (uninit_split_2 (c.ab 0 + 80#64) 24 24 (by decide)).symm) with [u80_24 hu24b] as hu48
        have hlt64 : (b0 :: rest0).length < 2 ^ 64 := by have := c.hbs_cap; unfold FILE_CAP at *; omega
        have hsub_len : BitVec.ofNat 64 (b0 :: rest0).length -
            BitVec.ofNat 64 ((b0 :: rest0).length - rest.length) = BitVec.ofNat 64 rest.length := by
          rw [bv64_ofNat_sub (by omega) hlt64, Nat.sub_sub_self (by omega)]
        have hd_r : rest = c.bs.drop (c.bs.length - rest.length) := (drop_chain hle_cons hd_cons hr_suf.1 hr_suf.2).2
        rw [show c.bs.length - (b0 :: rest0).length + ((b0 :: rest0).length - rest.length) =
              c.bs.length - rest.length by omega, hsub_len]
        have hpack : (ptsTo (c.ab 1) .full (leBytes64 (c.ab 0 + 16#64)) ∗
            ptsTo (c.ab 0 + 16#64) .full (leBytes64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length))) ∗
            ptsTo (c.ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 rest.length))) ⊢
            ProstBufCursorOwn (c.ab 1) (c.ab 0 + 16#64)
              (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) rest := by
          unfold ProstBufCursorOwn; rw [show c.ab 0 + 16#64 + 8#64 = c.ab 0 + 24#64 by bv_omega]
          exact pure_sepConj_intro_left ⟨hc168, hc32, by
            have h := cursor_advance_bound c.hs_bd (Nat.sub_le c.bs.length rest.length)
            rwa [Nat.sub_sub_self (by omega)] at h⟩ Entails.rfl
        iDestruct (hpack) with [hb1 hp hlen] as hcur
        iApply (hb12_disp key rest (by omega) hd_r hdv); iFrame!

private theorem b4_loop (c : IdkpCtx onExit pl ctx) :
    ∀ (curLen : Nat) (curBs : List (BitVec 8)) (st : IdentityKeyPairStructure) (s : c.B.S),
      curBs.length = curLen → 1 ≤ curBs.length → curBs.length ≤ c.bs.length →
      curBs = c.bs.drop (c.bs.length - curBs.length) →
      IdentityKeyPairStructure.decode c.bs =
        decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs →
      c.B.Inv s curBs.length →
      (□ ctx ∗ ptsToUninit (c.ab 0) 16 ∗
        ProstBufCursorOwn (c.ab 1) (c.ab 0 + 16#64)
          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - curBs.length)) curBs ∗
        c.B.Vec1 s (c.ab 0 + 32#64) st.publicKey ∗ c.B.Vec2 s (c.ab 0 + 56#64) st.privateKey ∗
        ptsToUninit (c.ab 0 + 80#64) 48 ∗ ptsToUninit c.sretPtr 72 ∗
        ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s) ⊢
        c.wp 4 [.i64 (c.ab 0 + 16#64), .i64 (BitVec.ofNat 64 curBs.length),
          .i64 (c.ab 0 + 24#64), .i64 (speTagBaseWord + 9#64), .i64 c.sretPtr] := by
  intro curLen
  induction curLen using Nat.strongRecOn with
  | ind curLen ih =>
    intro curBs st s hclen hpos hle hd_cur hinv hsinv
    subst hclen
    have h16_16 : (ptsToUninit (c.ab 0) 16 ∗ ptsToUninit (c.ab 0 + 16#64) 16) = ptsToUninit (c.ab 0) 32 :=
      (uninit_split_2 (c.ab 0) 16 16 (by decide)).symm
    have hb3 := b3_cont c curBs.length ih
    have hb12 := b12_disp c curBs st s hpos hle hinv hsinv hb3
    cases hcb : curBs with
    | nil => simp [hcb] at hpos
    | cons b0 rest0 =>
      subst hcb
      have hcur_ptr_bd : (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)).toNat +
          (b0 :: rest0).length ≤ 2 ^ 64 := by
        have h := cursor_advance_bound c.hs_bd (Nat.sub_le c.bs.length (b0 :: rest0).length)
        rwa [Nat.sub_sub_self hle] at h
      iStart as [#hctx [hu16 [hcur [hv1 [hv2 [hu48 [hsret [hsl hheap]]]]]]]]
      unfold ProstBufCursorOwn
      iDestruct hcur as [%hcp [hb1 [hp hlen]]]
      obtain ⟨hc168, hc32, hcur_bd⟩ := hcp
      rw [show c.ab 0 + 16#64 + 8#64 = c.ab 0 + 24#64 by bv_omega]
      iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd hle hd_cur)) with [hsl] as [hslPre hslCur]
      have hcons_split : ptsTo (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) c.dqSlice (b0 :: rest0) =
          (ptsToU8 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) c.dqSlice b0 ∗
           ptsTo (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length) + 1#64) c.dqSlice rest0) := by
        unfold ptsToU8; rw [show b0 :: rest0 = [b0] ++ rest0 from rfl,
          ptsTo_append (by simp only [List.length_singleton]; have : (b0 :: rest0).length = rest0.length + 1 := rfl
                           have := c.hbs_cap; unfold FILE_CAP at *; omega), List.length_singleton]
      iDestruct (Entails.of_eq hcons_split) with [hslCur] as [hb0 hrest0]
      dsimp only [ptsToU8, ptsToU64]
      wp_steps
      rw [show c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length + 1) =
          c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length) + 1#64 by
        rw [BitVec.ofNat_add, BitVec.add_assoc]]
      iDestruct (Entails.of_eq hcons_split.symm) with [hb0 hrest0] as hslCur
      by_cases hb7 : b0.getLsbD 7 = false
      · wp_branch hbit
        · exfalso; rw [signExtend64_bit63 b0, hb7] at hbit; cases hbit
        · wp_steps; wp_jump; wp_steps; wp_jump
          iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd hle hd_cur).symm) with [hslPre hslCur] as hsl
          have hse_eq : b0.signExtend 64 = b0.zeroExtend 64 :=
            BitVec.signExtend_eq_setWidth_of_msb_false (by simpa [BitVec.msb_eq_getLsbD_last] using hb7)
          have hdec1 : decodeVarint (b0 :: rest0) = some (b0.zeroExtend 64, rest0) := by
            rw [← hse_eq]; exact decodeVarint_cons_bit7_false hb7
          have hptr_adv : c.bs.length - (b0 :: rest0).length + 1 = c.bs.length - rest0.length := by
            simp only [List.length_cons] at hle ⊢; omega
          have hlen_sub : BitVec.ofNat 64 (b0 :: rest0).length - 1#64 = BitVec.ofNat 64 rest0.length := by
            apply BitVec.eq_of_toNat_eq; simp only [List.length_cons] at hle ⊢
            simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := c.hbs_cap; unfold FILE_CAP at *; omega
          have hd_r0 : rest0 = c.bs.drop (c.bs.length - rest0.length) :=
            (drop_chain hle hd_cur (by simp) (by simp)).2
          rw [hptr_adv, hlen_sub]
          have hpack : (ptsTo (c.ab 1) .full (leBytes64 (c.ab 0 + 16#64)) ∗
              ptsTo (c.ab 0 + 16#64) .full (leBytes64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest0.length))) ∗
              ptsTo (c.ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 rest0.length))) ⊢
              ProstBufCursorOwn (c.ab 1) (c.ab 0 + 16#64)
                (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest0.length)) rest0 := by
            unfold ProstBufCursorOwn; rw [show c.ab 0 + 16#64 + 8#64 = c.ab 0 + 24#64 by bv_omega]
            exact pure_sepConj_intro_left ⟨hc168, hc32, by
              have h := cursor_advance_bound c.hs_bd (Nat.sub_le c.bs.length rest0.length)
              rwa [Nat.sub_sub_self (by simp at hle; omega)] at h⟩ Entails.rfl
          iDestruct (hpack) with [hb1 hp hlen] as hcur
          rw [hse_eq]
          iApply (hb12 (b0.zeroExtend 64) rest0 (by simp) hd_r0 hdec1); iFrame!
      · have hb7t : b0.getLsbD 7 = true := Bool.eq_true_of_not_eq_false hb7
        wp_branch hbit
        · wp_steps
          have hlt64 : (b0 :: rest0).length < 2 ^ 64 := by have := c.hbs_cap; unfold FILE_CAP at *; omega
          by_cases hgt10 : 10 < (b0 :: rest0).length
          · wp_branch hb_gt10
            · iApply (b8_slice c b0 rest0 st s hle hd_cur hcur_ptr_bd hc168 hc32 hinv hsinv hb12 (Or.inl (by omega))); iFrame!
            · exfalso
              have hle10 : BitVec.ofNat 64 (b0 :: rest0).length ≤ 10#64 := by
                simpa [AtomSep.conditionHolds_HI_subPState] using hb_gt10
              rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hle10; omega
          · wp_branch hb_gt10
            · exfalso
              have hgt10' : 10#64 < BitVec.ofNat 64 (b0 :: rest0).length := by
                simpa [AtomSep.conditionHolds_HI_subPState] using hb_gt10
              rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hgt10'; omega
            · obtain ⟨pLast, hpLast, hlast_split⟩ := ptsTo_split_last_at_m1
                (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length))
                c.dqSlice (b0 :: rest0) (List.cons_ne_nil b0 rest0)
                (by have := c.hbs_cap; unfold FILE_CAP at *; omega) hcur_ptr_bd
              iDestruct (Entails.of_eq hlast_split) with [hslCur] as [hslInit hlast]
              have hpLast_eq : pLast = c.slicePtr +
                  BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length + (b0 :: rest0).length + 18446744073709551615) := by
                rw [← hpLast]; bv_omega
              rw [hpLast_eq]
              wp_steps
              rw [← hpLast_eq]
              iDestruct (Entails.of_eq hlast_split.symm) with [hslInit hlast] as hslCur
              set bLast := (b0 :: rest0).getLast (List.cons_ne_nil b0 rest0)
              by_cases hlb7 : bLast.getLsbD 7 = true
              · wp_branch hb_lb
                · wp_steps
                  have hsl_ref : (ptsTo (c.ab 0 + 16#64) .full
                      (leBytes64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length))) ∗
                      ptsTo (c.ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 (b0 :: rest0).length))) =
                      SliceRefOwn (c.ab 0 + 16#64)
                        (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) (b0 :: rest0).length := by
                    unfold SliceRefOwn ptsToU64; rw [show c.ab 0 + 16#64 + 8#64 = c.ab 0 + 24#64 by bv_omega]
                  iDestruct (Entails.of_eq hsl_ref) with [hp hlen] as hsr
                  v2_call_idkp 0 g1 g2
                    (decodeVarintSlowCallSpec c.subStack (c.ab 1) (c.ab 0 + 16#64)
                      (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) .full c.dqSlice (b0 :: rest0)
                      (c.B.Heap s) (fun kb bp => ProstDecodeErrorInnerOwn c.m.Block bp kb 0 [] ∗
                        idkpErrHeap c.m c.physMin c.slotsMin))
                    (c.B.varint_slow_ok s (b0 :: rest0) (c.ab 1) (c.ab 0 + 16#64)
                      (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) hsinv (by simp))
                    stack (exact Nat.le_refl _)
                  iSplitR [hu16 hv1 hv2 hu48 hsret hslPre]
                  · dsimp only [decodeVarintSlowCallSpec]; iSplitL []; · iPureIntro; exact ⟨rfl, hlt64, hcur_ptr_bd⟩
                    iFrame!
                  iIntros %r0 %r1 hpost
                  wp_steps
                  dsimp only [decodeVarintSlowCallSpec, DecodeVarintSlowPost, SliceRefOwn]
                  cases hvs : CryptoVerification.LibsignalTripleRatchet.varintSlow (b0 :: rest0) with
                  | none =>
                    dsimp only
                    iDestruct hpost as [hb1 [[hp hlen] [hslCur hvsPost]]]
                    iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd hle hd_cur).symm)
                      with [hslPre hslCur] as hsl
                    iDestruct hvsPost as ⟨%padBs, %hvsp, hinn, hheap⟩
                    obtain ⟨hr0_1, hpadBs⟩ := hvsp
                    wp_branch hb_slow
                    · exfalso; simp [hr0_1] at hb_slow
                    · wp_jump
                      have hdv : decodeVarint (b0 :: rest0) = none := decodeVarint_none_of_varintSlow_none hvs
                      have hnone_bs : IdentityKeyPairStructure.decode c.bs = none := by
                        rw [hinv]; unfold decodeFieldsLoop CryptoVerification.LibsignalProtoCodec.decodeKey; simp [hdv]
                      have hkind : ProstKindNonOwning (leBytes64 invalidVarintKindWord ++ padBs) :=
                        prostKindNonOwning_of_word (k := 1) padBs hpadBs (by decide) rfl
                      iDestruct (prostDecodeErrInner_to_box4 c.m.Block r1 (c := 0) [] hkind (by decide)) with [hinn] as hbox
                      iMod (ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 16#64)) with [hb1] as ha1
                      rw [show c.ab 0 + BitVec.ofNat 64 (16 + 8) = c.ab 0 + 16#64 + 8#64 by bv_omega]
                      iMod (ptsToU64_forget_both (c.ab 0 + 16#64) _ _) with [hp hlen] as hu16_2
                      iDestruct (Entails.of_eq h16_16) with [hu16 hu16_2] as hu32
                      iDestruct (c.B.vec1_to_own s _ _) with [hv1] as hv1
                      iDestruct (c.B.vec2_to_own s _ _) with [hv2] as hv2
                      dsimp only [idkpErrHeap]
                      iDestruct hheap as ⟨%pa2, %sa2, %hp2s, hheap⟩
                      obtain ⟨hpa2, hsa2⟩ := hp2s
                      iApply (b37_err c r1 st pa2 sa2 hnone_bs hpa2 hsa2); iFrame!
                  | some vk =>
                    dsimp only; rcases vk with ⟨key, k⟩
                    iDestruct hpost as [%hvsp [hb1 [[hp hlen] [hslCur hheap]]]]
                    iDestruct (Entails.of_eq (ptsTo_split_at_drop c.hs_bd hle hd_cur).symm)
                      with [hslPre hslCur] as hsl
                    obtain ⟨hr0_0, hr1_key⟩ := hvsp
                    obtain ⟨hk1, hkle, hdv⟩ := (varintSlow_some_iff (b0 :: rest0) key k).mp hvs
                    set rest := (b0 :: rest0).drop k
                    have hrest_len : rest.length = (b0 :: rest0).length - k := List.length_drop
                    have hr_suf := suffix_of_drop_k hkle (rfl : rest = (b0 :: rest0).drop k)
                    wp_branch hb_slow
                    · have hd_r : rest = c.bs.drop (c.bs.length - rest.length) :=
                        (drop_chain hle hd_cur hr_suf.1 hr_suf.2).2
                      rw [show c.bs.length - (b0 :: rest0).length + k = c.bs.length - rest.length by omega,
                          ← hrest_len,
                          show c.ab 0 + BitVec.ofNat 64 (16 + 8) = c.ab 0 + 16#64 + 8#64 by bv_omega]
                      have hpack : (ptsToU64 (c.ab 1) .full (c.ab 0 + 16#64) ∗
                          ptsToU64 (c.ab 0 + 16#64) .full (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) ∗
                          ptsToU64 (c.ab 0 + 16#64 + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
                          ProstBufCursorOwn (c.ab 1) (c.ab 0 + 16#64)
                            (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) rest :=
                        pure_sepConj_intro_left ⟨hc168, hc32, by
                          have h := cursor_advance_bound c.hs_bd (Nat.sub_le c.bs.length rest.length)
                          rwa [Nat.sub_sub_self (by omega)] at h⟩ Entails.rfl
                      iDestruct (hpack) with [hb1 hp hlen] as hcur
                      rw [hr1_key]
                      iApply (hb12 key rest (by omega) hd_r hdv); iFrame!
                    · exfalso; simp [hr0_0] at hb_slow
                · exfalso; rw [signExtend32_ze64_bit31 bLast, hlb7] at hb_lb; cases hb_lb
              · have hlb7f : bLast.getLsbD 7 = false := by cases h : bLast.getLsbD 7 <;> simp [h] at hlb7 ⊢
                wp_branch hb_lb
                · exfalso; rw [signExtend32_ze64_bit31 bLast, hlb7f] at hb_lb; cases hb_lb
                · iApply (b8_slice c b0 rest0 st s hle hd_cur hcur_ptr_bd hc168 hc32 hinv hsinv hb12 (Or.inr hlb7f)); iFrame!
        · exfalso; rw [signExtend64_bit63 b0, hb7t] at hbit; cases hbit

end Blocks

/-! ## 4. Unified Backend-Parametric Theorem & Standard Instantiations -/

theorem identity_key_pair_try_from_gen_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hB : bs.length ≤ FILE_CAP → physNeed ≤ physAvail → slotsNeed ≤ slotsAvail →
      IdkpLoopBackend ctx m dqSlice bs physAvail slotsAvail
        (physAvail - physNeed) (slotsAvail - slotsNeed) (stackNeed - 224)) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairTryFromAtom.id) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers identityKeyPairTryFromAtom.id off))
  let specV2 : CallSpec := CallSpec.sret2 stackNeed
    (pre := fun v8 v0 v1 =>
      ⌜v8 = sretPtr ∧ v0 = slicePtr ∧ v1 = BitVec.ofNat 64 bs.length ∧
        sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
        bs.length ≤ FILE_CAP ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail)
    (post := fun _ _ _ =>
      ∃ₛ pa sa : Nat, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
        IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa)
  refine AbiCallOk.conseq (spec := specV2.toAbiSpec) (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFn_abiCallOk_decompiled_withMaxCalleeStack
    identityKeyPairTryFromAtom protoIdentityKeyPairTryFromMachCFG
    protoIdentityKeyPairTryFromHints protoIdentityKeyPairTryFromIR
    specV2 (stackNeed - 224) hcode hven protoIdentityKeyPairTryFrom_decompiled ?_
    (hstack := by dsimp only [specV2, CallSpec.sret2, CallSig.sret, protoIdentityKeyPairTryFromHints]; omega)
    (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    (hchkShape := by dsimp only [specV2, CallSpec.sret2, CallSig.sret]; decide)
  intro ab args hab hargs
  have hargLocs : specV2.sig.argLocs = [.sret, .x 0, .x 1] := rfl
  unfold VDec.V2.ArgsMatchSig at hargs; rw [hargLocs] at hargs
  rcases args with _ | ⟨v8, r8⟩; · simp [VDec.V2.ArgsMatchLocs] at hargs
  rcases r8 with _ | ⟨v0, r0⟩; · simp [VDec.V2.ArgsMatchLocs] at hargs
  rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.V2.ArgsMatchLocs] at hargs
  rcases r1 with _ | ⟨_, _⟩; swap; · simp [VDec.V2.ArgsMatchLocs] at hargs
  dsimp only [VDec.V2.ArgsMatchLocs] at hargs
  cases v8 with | i64 a8 => _ | _ => exact False.elim hargs.1
  cases v0 with | i64 a0 => _ | _ => exact False.elim hargs.2.1
  cases v1 with | i64 a1 => _ | _ => exact False.elim hargs.2.2.1
  dsimp only [specV2, CallSpec.sret2, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.IR.allocasUninit,
    protoIdentityKeyPairTryFromIR]
  iStart as [#hctx [[%hpre [hsret [hsl hheap]]] [ha0 [ha1 _]]]]
  obtain ⟨hv8, hv0, hv1, hsret_bd, hs_bd, hbs_cap, hpa_need, hsa_need⟩ := hpre
  subst a8 a0 a1
  rw [show (0 + 1 : Nat) = 1 from rfl]
  have hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64 := by
    have h := (hab 0 128 (by simp [protoIdentityKeyPairTryFromIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab1_bd : (ab 1).toNat + 8 ≤ 2 ^ 64 := by
    have h := (hab 1 8 (by simp [protoIdentityKeyPairTryFromIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  let B := hB hbs_cap hpa_need hsa_need
  let c : IdkpCtx onExit pl ctx :=
    ⟨m, sretPtr, slicePtr, dqSlice, bs, physAvail, slotsAvail,
     physAvail - physNeed, slotsAvail - slotsNeed, stackNeed - 224, ab,
     hab0_bd, hab1_bd, hsret_bd, hs_bd, hbs_cap, by omega,
     hpl, halloc, hcore, hrt, hm, hlog, hlog_align, hlog_bnd, hwire, B⟩
  iDestruct (Entails.of_eq (uninit128_split_entry (ab 0))) with [ha0] as
    [hu16 [hcur_p [hcur_l [hv1_c [hv1_p [hv1_l [hv2_c [hv2_p [hv2_l hu48]]]]]]]]]
  wp_steps
  rw [show ab 0 + 40#64 = ab 0 + 32#64 + 8#64 by bv_omega]
  wp_pair_at (ab 0 + 32#64)
  rw [show ab 0 + 72#64 = ab 0 + 64#64 + 8#64 by bv_omega]
  wp_pair_at (ab 0 + 64#64)
  rw [show ab 0 + 24#64 = ab 0 + 16#64 + 8#64 by bv_omega]
  wp_pair_at (ab 0 + 16#64)
  rw [show ab 0 + 56#64 = ab 0 + 48#64 + 8#64 by bv_omega]
  wp_pair_at (ab 0 + 48#64)
  have hspe9 : ((0x9#64 : BitVec 64) &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64 =
      speTagBaseWord + 9#64 := rfl
  rw [hspe9]
  by_cases hnil : bs.length = 0
  · have hlen0 : BitVec.ofNat 64 bs.length = 0#64 := by rw [hnil]
    wp_branch hb0
    · have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hnil
      have hdec_empty : IdentityKeyPairStructure.decode bs = some IdentityKeyPairStructure.empty := by
        rw [hbs_nil]; unfold IdentityKeyPairStructure.decode decodeFieldsLoop; rfl
      wp_steps; wp_jump
      rw [show ab 0 + BitVec.ofNat 64 (16 + 8) = ab 0 + 16#64 + 8#64 by bv_omega,
          show ab 0 + BitVec.ofNat 64 (32 + 8) = ab 0 + 32#64 + 8#64 by bv_omega,
          show ab 0 + 48#64 = ab 0 + 32#64 + 16#64 by bv_omega,
          show ab 0 + BitVec.ofNat 64 (48 + 8) = ab 0 + 56#64 by bv_omega,
          show ab 0 + 64#64 = ab 0 + 56#64 + 8#64 by bv_omega,
          show ab 0 + BitVec.ofNat 64 (64 + 8) = ab 0 + 56#64 + 16#64 by bv_omega]
      iMod (ptsTo_forget_u64 (ab 1) _) with [ha1] as ha1
      iMod (ptsToU64_forget_both (ab 0 + 16#64) _ _) with [hcur_p hcur_l] as hu16_2
      iMod (rustVec_hdr_forget (ab 0 + 32#64) _ _ _) with [hv1_c hv1_p hv1_l] as hu_v1
      iMod (rustVec_hdr_forget (ab 0 + 56#64) _ _ _) with [hv2_c hv2_p hv2_l] as hu_v2
      iDestruct (Entails.of_eq (uninit_split_2 (ab 0) 16 16 (by decide)).symm) with [hu16 hu16_2] as hu32
      rw [show ab 0 + 56#64 = ab 0 + 32#64 + 24#64 by bv_omega]
      iDestruct (Entails.of_eq (uninit_split_2 (ab 0 + 32#64) 24 24 (by decide)).symm) with [hu_v1 hu_v2] as huv
      iDestruct (Entails.of_eq (uninit_split_2 (ab 0) 32 48 (by decide)).symm) with [hu32 huv] as hu80
      iDestruct (Entails.of_eq (uninit_split_2 (ab 0) 80 48 (by decide)).symm) with [hu80 hu48] as ha0
      iDestruct (vecBufOwn_add_empty m.Block 1#64 _) with [ha0] as [ha0 hvb1]
      iDestruct (vecBufOwn_add_empty m.Block 1#64 _) with [ha0] as [ha0 hvb2]
      rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, hlen0]
      iApply (b24_val c 1#64 1#64 0 0 physAvail slotsAvail IdentityKeyPairStructure.empty hdec_empty
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by dsimp [c]; omega) (by dsimp [c]; omega)); iFrame!
    · exfalso; simp [hlen0] at hb0
  · wp_branch hb0
    · exfalso; exact hnil ((ofNat64_eq_zero_iff (by unfold FILE_CAP at hbs_cap; omega)).mp (by simpa using hb0))
    · wp_steps; wp_jump
      iDestruct (B.enter) with [hheap] as ⟨%s0, %hs0p, hheap⟩
      obtain ⟨hs0_inv, hs0_init⟩ := hs0p
      rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl,
          show ab 0 + BitVec.ofNat 64 (16 + 8) = ab 0 + 24#64 by bv_omega,
          show ab 0 + BitVec.ofNat 64 (32 + 8) = ab 0 + 32#64 + 8#64 by bv_omega,
          show ab 0 + 48#64 = ab 0 + 32#64 + 16#64 by bv_omega,
          show ab 0 + BitVec.ofNat 64 (48 + 8) = ab 0 + 56#64 by bv_omega,
          show ab 0 + 64#64 = ab 0 + 56#64 + 8#64 by bv_omega,
          show ab 0 + BitVec.ofNat 64 (64 + 8) = ab 0 + 56#64 + 16#64 by bv_omega]
      iDestruct (B.init_vec1 hs0_init (by bv_omega)) with [hv1_c hv1_p hv1_l] as hv1
      iDestruct (B.init_vec2 hs0_init (by bv_omega)) with [hv2_c hv2_p hv2_l] as hv2
      have hcur : (ptsToU64 (ab 1) .full (ab 0 + 16#64) ∗
          ptsToU64 (ab 0 + 16#64) .full slicePtr ∗
          ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 bs.length)) ⊢
          ProstBufCursorOwn (ab 1) (ab 0 + 16#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - bs.length)) bs := by
        unfold ProstBufCursorOwn
        rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
            show ab 0 + 16#64 + 8#64 = ab 0 + 24#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, hs_bd⟩ Entails.rfl
      iDestruct (hcur) with [ha1 hcur_p hcur_l] as hcur
      iApply (b4_loop c bs.length bs IdentityKeyPairStructure.empty s0 rfl
        (by omega) (Nat.le_refl _) (by rw [Nat.sub_self]; rfl) rfl hs0_inv); iFrame!

/-! ## 5. Worst-Case `MallocngIface` Backend & Top-Level Contracts -/

private theorem prostLoopPhys_mono {n m : Nat} (h : n ≤ m) : prostLoopPhys n ≤ prostLoopPhys m := by
  unfold prostLoopPhys; exact Nat.mul_le_mul_right _ (by omega)

private theorem prostLoopPhys_step2 {n m : Nat} (h : n + 2 ≤ m) :
    prostLoopPhys n + 4 * 2200000 ≤ prostLoopPhys m := by
  unfold prostLoopPhys; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)

private noncomputable def worstCaseIdkpBackend {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed) (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : prostDecodeSubStack m ≤ subStack) (hbs : bs.length ≤ FILE_CAP)
    (hpa_n : physNeed ≤ physAvail) (hsa_n : slotsNeed ≤ slotsAvail)
    (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    IdkpLoopBackend ctx m dqSlice bs physAvail slotsAvail
      (physAvail - physNeed) (slotsAvail - slotsNeed) subStack := by
  have hsb := prostDecodeSubStack_bounds m
  have hc72 := prostCost72_bounds
  obtain ⟨hlp_p, hlp_s⟩ := prostLoop_le_budget hbs
  have hpn' : (2 * 2097152 + 8) * 2200000 ≤ physNeed := hpn
  have hsn' : (2 * 2097152 + 8) * 36 ≤ slotsNeed := hsn
  let physMin := physAvail - physNeed
  let slotsMin := slotsAvail - slotsNeed
  let wcInv : Nat × Nat → Nat → Prop :=
    fun s rem => rem ≤ FILE_CAP ∧ physMin + prostLoopPhys rem ≤ s.1 ∧ slotsMin + prostLoopSlots rem ≤ s.2
  let hbm_ok : ∀ (s : Nat × Nat) (curLen : Nat) (wt : WireType)
      (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (oldBs rest : List (BitVec 8)),
      wcInv s curLen → rest.length + 1 ≤ curLen →
      AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
        (idkpBytesMergeSpec wcInv
          (fun _ p v => RustVecU8Own m.Block p .full v) (fun _ p v => RustVecU8Own m.Block p .full v)
          (fun s => m.Heap s.1 s.2) m.Block (idkpErrPushHeap m physMin slotsMin)
          s wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest subStack) :=
    fun ⟨pa, sa⟩ curLen wt vecPtr bufPtrPtr slicePtr dataPtr oldBs rest ⟨hcapC, hp, hs⟩ hrl =>
      AbiCallOk.conseq
        (spec := prostBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest pa sa)
        (by dsimp [prostBytesMergeVecSpec, idkpBytesMergeSpec]; omega)
        (fun _ => by
          dsimp only [prostBytesMergeVecSpec, idkpBytesMergeSpec]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
          have hbm := prostBytesMergeStepPhys_le (n := rest.length) h4
          exact pure_sepConj_intro_left ⟨h1, h2, h3, by unfold FILE_CAP at h4; omega, hbm.2,
            by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (fun _ _ => by
          dsimp only [prostBytesMergeVecSpec, idkpBytesMergeSpec, idkpErrPushHeap]
          cases hmb : mergeBytes wt rest with
          | none =>
            refine sepExists_elim fun pa2 => sepExists_elim fun sa2 =>
              pure_sepConj_elim_left fun ⟨hpa_e, hsa_e⟩ => ?_
            have hbm := prostBytesMergeStepPhys_le (n := rest.length) (by unfold FILE_CAP at hcapC; omega)
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
            refine Entails.trans ?_ (sepExists_intro _ pa2)
            refine Entails.trans ?_ (sepExists_intro _ sa2)
            exact pure_sepConj_intro_left
              ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega,
               by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl
          | some val =>
            rcases val with ⟨v', nextBs⟩
            refine sepExists_elim fun pa2 => sepExists_elim fun sa2 =>
              pure_sepConj_elim_left fun ⟨hz, hpa_o, hsa_o⟩ => ?_
            have hns := mergeBytes_some_suffix hmb
            have hbm := prostBytesMergeStepPhys_le (n := rest.length) (by unfold FILE_CAP at hcapC; omega)
            have hs2 := prostLoopPhys_step2 (n := nextBs.length) (m := curLen) (by omega)
            refine Entails.trans ?_ (sepExists_intro _ (pa2, sa2))
            exact pure_sepConj_intro_left
              ⟨hz, ⟨by omega, Nat.le_trans (by have := hbm.1; have := hns.2.1; omega) hpa_o,
                by have := hns.2.1; unfold prostLoopSlots at hs ⊢; omega⟩, rfl⟩ Entails.rfl)
        (hprost.bytes_merge_vec_ok wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest pa sa)
  refine {
    S := Nat × Nat
    IsInit := fun _ => True
    Inv := wcInv
    Vec1 := fun _ p v => RustVecU8Own m.Block p .full v
    Vec2 := fun _ p v => RustVecU8Own m.Block p .full v
    Heap := fun s => m.Heap s.1 s.2
    enter := by
      refine Entails.trans ?_ (sepExists_intro _ (physAvail, slotsAvail))
      exact pure_sepConj_intro_left ⟨⟨hbs, by omega, by omega⟩, trivial⟩ Entails.rfl
    init_vec1 := fun _ hp24 => by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 1#64)
      simp only [↓reduceIte, List.length_nil]
      exact pure_sepConj_intro_left ⟨hp24, by decide, by decide, by decide, by decide⟩ (by sep_cancel)
    init_vec2 := fun _ hp24 => by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 1#64)
      simp only [↓reduceIte, List.length_nil]
      exact pure_sepConj_intro_left ⟨hp24, by decide, by decide, by decide, by decide⟩ (by sep_cancel)
    vec1_to_own := fun _ _ _ => Entails.rfl
    vec2_to_own := fun _ _ _ => Entails.rfl
    inv_shrink := fun ⟨hcapC, hp, hs⟩ hle =>
      ⟨by omega, Nat.le_trans (Nat.add_le_add_left (prostLoopPhys_mono hle) _) hp,
        by unfold prostLoopSlots at hs ⊢; omega⟩
    exit_ok := fun ⟨pa, sa⟩ _ ⟨_, hp, hs⟩ => by
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
    exit_from := fun ⟨pa, sa⟩ rem ⟨_, hp, hs⟩ _ => by
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left
        ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega,
         by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl
    varint_slice_ok := fun ⟨pa, sa⟩ cur sretPtr dataPtr ⟨_, hp, hs⟩ _ =>
      AbiCallOk.conseq
        (spec := decodeVarintSliceSpec m.Heap m.Block sretPtr dataPtr dqSlice cur pa sa m.mallocStackNeed)
        (by dsimp [decodeVarintSliceSpec, idkpVarintSliceSpec]; omega)
        (fun _ => by
          dsimp only [decodeVarintSliceSpec, idkpVarintSliceSpec]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
            pure_sepConj_intro_left ⟨h1, h2, h3, h4, by unfold FILE_CAP at h5; omega, h6, h7,
              by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (fun _ _ => by
          dsimp only [decodeVarintSliceSpec, idkpVarintSliceSpec, idkpErrHeap]
          cases decodeVarint cur with
          | some _ => dsimp only; sep_perm
          | none =>
            dsimp only
            refine sepExists_elim fun boxPtr => sepExists_elim fun pad8 => ?_
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo dataPtr dqSlice cur ∗
              (⌜pad8.length = 8⌝ ∗ ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
                ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own m.Block boxPtr ∗
                m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))) ?_
            refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ boxPtr))
            refine Entails.trans ?_ (sepExists_intro _ pad8)
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
            refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 72))
            refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 72))
            exact pure_sepConj_intro_left
              ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (hprost.decode_varint_slice_ok sretPtr dataPtr dqSlice cur pa sa)
    varint_slow_ok := fun ⟨pa, sa⟩ cur outerPtr sliceCellPtr dataPtr ⟨_, hp, hs⟩ _ =>
      AbiCallOk.conseq
        (spec := decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr
          .full dqSlice cur (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kb bp => ProstDecodeErrorInnerOwn m.Block bp kb 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)))
        (by dsimp [decodeVarintSlowCallSpec]; omega)
        (fun _ => by
          dsimp only [decodeVarintSlowCallSpec]
          refine pure_sepConj_elim_left fun hx0 => pure_sepConj_intro_left hx0 ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
          exact pure_sepConj_intro_left
            ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (fun _ _ => by
          dsimp only [decodeVarintSlowCallSpec, DecodeVarintSlowPost, idkpErrHeap]
          cases CryptoVerification.LibsignalTripleRatchet.varintSlow cur with
          | some _ =>
            dsimp only
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl))))
          | none =>
            dsimp only
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (AtomSep.sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ ?_))))
            refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 72))
            refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 72))
            exact pure_sepConj_intro_left
              ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (hslow outerPtr sliceCellPtr dataPtr .full dqSlice cur pa sa)
    skip_field_ok := fun ⟨pa, sa⟩ _ wt tag bufPtrPtr slicePtr dataPtr rest ⟨_, hp, hs⟩ _ =>
      AbiCallOk.conseq
        (spec := prostSkipFieldSpec m.Heap m.Block wt tag recursionLimit bufPtrPtr slicePtr dataPtr
          dqSlice rest pa sa m.mallocStackNeed)
        (by dsimp [prostSkipFieldSpec, idkpSkipFieldSpec, recursionLimit]; omega)
        (fun _ => by
          dsimp only [prostSkipFieldSpec, idkpSkipFieldSpec]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ =>
            pure_sepConj_intro_left ⟨h1, h2, h3, by rw [h4]; decide, by decide,
              by unfold FILE_CAP at h5; omega,
              by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (fun _ rb' => by
          dsimp only [prostSkipFieldSpec, idkpSkipFieldSpec, idkpErrHeap]
          cases skipField (2 * rest.length + 2) recursionLimit tag.toNat wt rest with
          | some _ => dsimp only; sep_perm
          | none =>
            dsimp only
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo dataPtr dqSlice rest ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              ProstDecodeErr0Own m.Block rb'.x0 ∗ m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) ?_
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ ?_)))
            refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 72))
            refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 72))
            exact pure_sepConj_intro_left
              ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (hprost.skip_field_ok wt tag recursionLimit bufPtrPtr slicePtr dataPtr dqSlice rest pa sa)
    bytes_merge_1_ok := hbm_ok
    bytes_merge_2_ok := hbm_ok
  }

theorem identity_key_pair_try_from_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed) (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed) (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairTryFromAtom.id) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  identity_key_pair_try_from_gen_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail physNeed slotsNeed stackNeed hst hpl halloc hcore hrt hm
    hlog hlog_align hlog_bnd hwire fun hbs hpa hsa =>
      worstCaseIdkpBackend m dqSlice bs physAvail slotsAvail physNeed slotsNeed (stackNeed - 224)
        hpn hsn (by omega) hbs hpa hsa hslow hprost

theorem identity_key_pair_try_from_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed) (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed) (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show identityKeyPairTryFromSym =
      "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from" from rfl,
    hpl.sym_52]
  exact identity_key_pair_try_from_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
    hpn hsn hst hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost

theorem identity_key_pair_try_from_fixed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairTryFromAtom.id) ctx
      (identityKeyPairTryFromFixedSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  identity_key_pair_try_from_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS (IDKP_TRY_FROM_STACK m) (Nat.le_refl _) (Nat.le_refl _)
    (by unfold prostDecodeSubStack IDKP_TRY_FROM_STACK; omega)
    hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost

theorem identity_key_pair_try_from_fixed_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromFixedSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  identity_key_pair_try_from_sym_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS (IDKP_TRY_FROM_STACK m) (Nat.le_refl _) (Nat.le_refl _)
    (by unfold prostDecodeSubStack IDKP_TRY_FROM_STACK; omega)
    hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost

theorem identity_key_pair_try_from_sym_spqr_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed) (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed) (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  identity_key_pair_try_from_sym_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
    hpn hsn hst hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire (decodeVarintSlowOk_of_spqr hspqr)
    (protocolProstPrimitives_ok m hpl hcodecs halloc hrt hm hwire (decodeVarintSlowOk_of_spqr hspqr))

theorem identity_key_pair_try_from_fixed_sym_spqr_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromFixedSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  identity_key_pair_try_from_sym_spqr_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS (IDKP_TRY_FROM_STACK m) (Nat.le_refl _) (Nat.le_refl _)
    (by unfold prostDecodeSubStack IDKP_TRY_FROM_STACK; omega)
    hpl halloc hcore hcodecs hrt hm hlog hlog_align hlog_bnd hwire hspqr

end LibsignalBinary.Proofs.Protocol.CoreVerify4

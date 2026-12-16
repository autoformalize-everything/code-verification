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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsProst9
import LibsignalBinary.Proofs.Protocol.CoreVerify4
import LibsignalBinary.Proofs.Protocol.PoolAlloc4e
import LibsignalBinary.Proofs.Protocol.PoolAlloc4e5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4f

/-!
# Pooled `P002` `IdentityKeyPair::try_from` Contracts (`Protocol.PoolAlloc4f4`)

Instantiates the unified VDec V2 theorem `CoreVerify4.identity_key_pair_try_from_gen_atom_ok`
with the `.gib2` `Deser2State` pool backend at `KEY_CODEC_POOL_PHYS` (`32 MiB`) and
`KEY_CODEC_POOL_SLOTS` (`2,048` slots).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4f4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails GName SepPersistent SepProp
  ptsTo ptsToU64 ptsToUninit
  sepExists sepExists_elim sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_right
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngPlacement mkMallocngIfaceGib2 MallocngBlock MallocngHeapPAt Gib2IfacePred
  mkMallocngIfaceGib2_mallocStackNeed mkMallocngIfaceGib2_reallocStackNeed
  mkMallocngIfaceGib2_freeStackNeed
)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes recursionLimit skipField)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolPlacementCore maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  DecodeVarintSlowPost MaxLogOffCtx ProtocolExtWire decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (decodeVarintSliceSpec prostSkipFieldSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (mallocSlotsCost_le_32)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (prostDecodeSubStack prostDecodeSubStack_bounds)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (
  IdentityKeyPairResultOwn identityKeyPairTryFromAtom identityKeyPairTryFromSpec
  identityKeyPairTryFromSym tryFromIdentityKeyPair
)
open LibsignalBinary.Proofs.Protocol.CoreVerify4 (
  IdkpLoopBackend idkpBytesMergeSpec idkpErrHeap idkpErrPushHeap idkpSkipFieldSpec
  idkpVarintSliceSpec identity_key_pair_try_from_gen_atom_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (KEY_CODEC_POOL_PHYS KEY_CODEC_POOL_SLOTS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e (
  RustVecU8CapOwn rustVecU8CapOwn_to_own pack_rustVecU8CapOwn
  prostBytesMergeDeserSubStack m72_phys_eq
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e5 (
  prostBytesMergeVecDeserSpec prost_bytes_merge_vec_deser_atom_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4f (
  mergeBytes_some_len_add deserGuardHeap_ok deserGuardHeap_err
  decode_varint_slice_deser_ok prost_skip_field_deser_ok decode_varint_slow_deser_ok
  Deser2State enter_deser2
)

private def deser2IdkpBackend {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots subStack : Nat)
    (hpn : KEY_CODEC_POOL_PHYS ≤ codecPhys) (hsn : KEY_CODEC_POOL_SLOTS ≤ codecSlots)
    (hsub : prostDecodeSubStack
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ subStack)
    (hbs : bs.length ≤ FILE_CAP) (hpa : codecPhys ≤ physAvail) (hsa : codecSlots ≤ slotsAvail)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    IdkpLoopBackend ctx m dqSlice bs physAvail slotsAvail
      (physAvail - codecPhys) (slotsAvail - codecSlots) subStack := by
  intro m
  let paFloor := (physAvail - codecPhys) + 4081344
  let saFloor := (slotsAvail - codecSlots) + 300
  have hm72p := m72_phys_eq
  have hm72s := mallocSlotsCost_le_32 72
  have hsb := prostDecodeSubStack_bounds m
  have hsub_m : prostDecodeSubStack m ≤ subStack := hsub
  have hmstk : m.mallocStackNeed = 4880 := mkMallocngIfaceGib2_mallocStackNeed ..
  have hpa_fl : 1085440 ≤ paFloor := by dsimp only [paFloor]; omega
  have hsa_fl : 64 ≤ saFloor := by dsimp only [saFloor]; omega
  have herr_mono :
      (∃ₛ paOut saOut : Nat,
        ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
        MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut) ⊢
      idkpErrHeap m (physAvail - codecPhys) (slotsAvail - codecSlots) := by
    refine sepExists_elim fun paOut => sepExists_elim fun saOut =>
      pure_sepConj_elim_left fun ⟨hp, hs⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ paOut)
    refine Entails.trans ?_ (sepExists_intro _ saOut)
    exact pure_sepConj_intro_left ⟨by dsimp only [paFloor] at hp; omega,
      by dsimp only [saFloor] at hs; omega⟩ Entails.rfl
  have herr_push_mono :
      (∃ₛ paOut saOut : Nat,
        ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
        MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut) ⊢
      idkpErrPushHeap m (physAvail - codecPhys) (slotsAvail - codecSlots) := by
    refine sepExists_elim fun paOut => sepExists_elim fun saOut =>
      pure_sepConj_elim_left fun ⟨hp, hs⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ paOut)
    refine Entails.trans ?_ (sepExists_intro _ saOut)
    exact pure_sepConj_intro_left
      ⟨by dsimp only [paFloor] at hp; omega, by dsimp only [saFloor] at hs; omega,
       by dsimp only [paFloor] at hp; omega, by dsimp only [saFloor] at hs; omega⟩ Entails.rfl
  have hvec_init : ∀ {p : BitVec 64}, p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8CapOwn (MallocngBlock γ) p .full 0 [] := fun {p} hp24 => by
    simpa using pack_rustVecU8CapOwn (MallocngBlock γ) p 1#64 0 [] hp24
      (Nat.le_refl 0) (by decide) (by decide) (by decide)
  refine {
    S := Deser2State
    IsInit := fun s => s.c1 = 0 ∧ s.c2 = 0
    Inv := Deser2State.Inv
    Vec1 := fun s p v => RustVecU8CapOwn (MallocngBlock γ) p .full s.c1 v
    Vec2 := fun s p v => RustVecU8CapOwn (MallocngBlock γ) p .full s.c2 v
    Heap := fun s => s.Heap γ pl paFloor saFloor
    enter := by
      have hent := enter_deser2 γ pl (physAvail := physAvail) (slotsAvail := slotsAvail)
        (paFloor := paFloor) (saFloor := saFloor)
        (by dsimp only [paFloor]; unfold KEY_CODEC_POOL_PHYS at hpn; omega)
        (by dsimp only [saFloor]; unfold KEY_CODEC_POOL_SLOTS at hsn; omega)
      refine Entails.trans hent (sepExists_elim fun gid0 => ?_)
      refine Entails.trans ?_ (sepExists_intro _ (Deser2State.init gid0))
      exact pure_sepConj_intro_left
        ⟨Deser2State.init_inv gid0 (by unfold FILE_CAP at hbs; omega), ⟨rfl, rfl⟩⟩ Entails.rfl
    init_vec1 := fun hinit hp24 => by rw [hinit.1]; exact hvec_init hp24
    init_vec2 := fun hinit hp24 => by rw [hinit.2]; exact hvec_init hp24
    vec1_to_own := fun _ _ _ => rustVecU8CapOwn_to_own
    vec2_to_own := fun _ _ _ => rustVecU8CapOwn_to_own
    inv_shrink := Deser2State.inv_shrink
    exit_ok := fun s _ _ => by
      refine Entails.trans (s.exit_heap γ pl paFloor saFloor) ?_
      refine Entails.trans ?_ (sepExists_intro _ (paFloor + s.remMp + s.remSlack))
      refine Entails.trans ?_ (sepExists_intro _ (saFloor + 2 * s.remMc))
      exact pure_sepConj_intro_left
        ⟨by dsimp only [paFloor]; omega, by dsimp only [saFloor]; omega⟩ Entails.rfl
    exit_from := fun s _ _ _ => by
      refine Entails.trans (s.exit_heap γ pl paFloor saFloor) ?_
      refine Entails.trans ?_ (sepExists_intro _ (paFloor + s.remMp + s.remSlack))
      refine Entails.trans ?_ (sepExists_intro _ (saFloor + 2 * s.remMc))
      exact pure_sepConj_intro_left
        ⟨by dsimp only [paFloor]; omega, by dsimp only [saFloor]; omega,
         by dsimp only [paFloor]; omega, by dsimp only [saFloor]; omega⟩ Entails.rfl
    varint_slice_ok := fun s cur sretPtr dataPtr _ _ =>
      AbiCallOk.conseq
        (spec := decodeVarintSliceSpec (s.GuardHeap γ pl paFloor saFloor)
          (MallocngBlock γ) sretPtr dataPtr dqSlice cur (mallocPhysCost 72) 64 4880)
        (by dsimp only [decodeVarintSliceSpec, idkpVarintSliceSpec]; omega)
        (fun _ => by
          dsimp only [decodeVarintSliceSpec, idkpVarintSliceSpec, Deser2State.GuardHeap, Deser2State.Heap]
          rw [deserGuardHeap_ok]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
            pure_sepConj_intro_left ⟨h1, h2, h3, h4, by unfold FILE_CAP at h5; omega, h6, h7,
              Nat.le_refl _, by omega⟩ Entails.rfl)
        (fun _ _ => by
          dsimp only [decodeVarintSliceSpec, idkpVarintSliceSpec, Deser2State.GuardHeap, Deser2State.Heap]
          cases decodeVarint cur with
          | some _ => dsimp only; rw [deserGuardHeap_ok]; sep_perm
          | none =>
            dsimp only; rw [deserGuardHeap_err]
            refine sepExists_elim fun errPtr => sepExists_elim fun pad8 => ?_
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo dataPtr dqSlice cur ∗
              (⌜pad8.length = 8⌝ ∗ ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full errPtr ∗
                ptsTo (sretPtr + 16#64) .full pad8 ∗ CodecsProstSpecs.ProstDecodeErr0Own (MallocngBlock γ) errPtr ∗
                ∃ₛ paOut saOut : Nat,
                  ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
                  MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut)) ?_
            refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ errPtr))
            refine Entails.trans ?_ (sepExists_intro _ pad8)
            exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ herr_mono)))))
        (decode_varint_slice_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          s.gid0 60 1900096 1108 paFloor saFloor s.remW s.remCnt s.remSlack
          s.liveMp s.remMp s.liveMc s.remMc sretPtr dataPtr dqSlice cur
          hpa_fl hsa_fl hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx
          hslowCode hslowSym hslowVen)
    varint_slow_ok := fun s cur outerPtr sliceCellPtr dataPtr _ _ =>
      AbiCallOk.conseq
        (spec := decodeVarintSlowCallSpec (96 + 4880) outerPtr sliceCellPtr dataPtr .full dqSlice cur
          (s.Heap γ pl paFloor saFloor)
          (fun kb bp => ProstDecodeErrorInnerOwn (MallocngBlock γ) bp kb 0 [] ∗
            ∃ₛ paOut saOut : Nat,
              ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
              MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut))
        (by dsimp only [decodeVarintSlowCallSpec]; omega)
        (fun _ => Entails.rfl)
        (fun _ _ => by
          dsimp only [decodeVarintSlowCallSpec, DecodeVarintSlowPost]
          cases varintSlow cur with
          | some _ => exact Entails.rfl
          | none =>
            exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (AtomSep.sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ herr_mono)))))
        (decode_varint_slow_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          s.gid0 60 1900096 1108 paFloor saFloor s.remW s.remCnt s.remSlack
          s.liveMp s.remMp s.liveMc s.remMc outerPtr sliceCellPtr dataPtr .full dqSlice cur
          hpa_fl hsa_fl hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx
          hslowCode hslowSym hslowVen)
    skip_field_ok := fun s _ wt tag bufPtrPtr slicePtr dataPtr rest _ _ =>
      AbiCallOk.conseq
        (spec := prostSkipFieldSpec (s.GuardHeap γ pl paFloor saFloor)
          (MallocngBlock γ) wt tag recursionLimit bufPtrPtr slicePtr dataPtr dqSlice rest
          (mallocPhysCost 72) 64 4880)
        (by dsimp only [prostSkipFieldSpec, idkpSkipFieldSpec, recursionLimit]; omega)
        (fun _ => by
          dsimp only [prostSkipFieldSpec, idkpSkipFieldSpec, Deser2State.GuardHeap, Deser2State.Heap]
          rw [deserGuardHeap_ok]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ =>
            pure_sepConj_intro_left ⟨h1, h2, h3, by rw [h4]; decide, by decide,
              by unfold FILE_CAP at h5; omega, Nat.le_refl _, by omega⟩ Entails.rfl)
        (fun _ rb' => by
          dsimp only [prostSkipFieldSpec, idkpSkipFieldSpec, Deser2State.GuardHeap, Deser2State.Heap]
          cases skipField (2 * rest.length + 2) recursionLimit tag.toNat wt rest with
          | some _ => dsimp only; rw [deserGuardHeap_ok]; sep_perm
          | none =>
            dsimp only; rw [deserGuardHeap_err]
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo dataPtr dqSlice rest ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              CodecsProstSpecs.ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
              ∃ₛ paOut saOut : Nat,
                ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
                MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut) ?_
            exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ herr_mono))))
        (prost_skip_field_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          s.gid0 60 1900096 1108 paFloor saFloor s.remW s.remCnt s.remSlack
          s.liveMp s.remMp s.liveMc s.remMc wt tag recursionLimit bufPtrPtr slicePtr dataPtr dqSlice rest
          hpa_fl hsa_fl hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx
          hslowCode hslowSym hslowVen)
    bytes_merge_1_ok := fun s curLen wt vecPtr bufPtrPtr slicePtr dataPtr oldBs rest hinv hlt =>
      AbiCallOk.conseq
        (spec := prostBytesMergeVecDeserSpec γ pl wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice
          oldBs rest s.c1 s.gid0 60 1900096 1108 paFloor saFloor
          s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc)
        (by dsimp only [prostBytesMergeVecDeserSpec, idkpBytesMergeSpec]
            unfold prostBytesMergeDeserSubStack; omega)
        (fun _ => by
          dsimp only [prostBytesMergeVecDeserSpec, idkpBytesMergeSpec, Deser2State.Heap]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ =>
            pure_sepConj_intro_left ⟨h1, h2, h3, by unfold FILE_CAP at h4; omega, hpa_fl, hsa_fl,
              fun valBs nextBs hmb =>
                (s.step1_ok (s.inv_shrink hinv (by omega)) (mergeBytes_some_len_add hmb) hpa_fl hsa_fl).1⟩
              Entails.rfl)
        (fun _ _ => by
          dsimp only [prostBytesMergeVecDeserSpec, idkpBytesMergeSpec, Deser2State.Heap]
          cases hmb : mergeBytes wt rest with
          | none =>
            refine sepExists_elim fun paOut => sepExists_elim fun saOut =>
              pure_sepConj_elim_left fun ⟨hp, hs⟩ => ?_
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
            refine Entails.trans ?_ herr_push_mono
            refine Entails.trans ?_ (sepExists_intro _ paOut)
            refine Entails.trans ?_ (sepExists_intro _ saOut)
            exact pure_sepConj_intro_left ⟨hp, hs⟩ Entails.rfl
          | some val =>
            rcases val with ⟨valBs, nextBs⟩
            have hstep := s.step1_ok (s.inv_shrink hinv (by omega)) (mergeBytes_some_len_add hmb) hpa_fl hsa_fl
            refine pure_sepConj_elim_left fun hz => ?_
            refine Entails.trans ?_ (sepExists_intro _ (s.step1 valBs.length))
            exact pure_sepConj_intro_left ⟨hz, hstep.2, rfl⟩ Entails.rfl)
        (prost_bytes_merge_vec_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest s.c1 s.gid0 60 1900096 1108
          paFloor saFloor s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
          hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen)
    bytes_merge_2_ok := fun s curLen wt vecPtr bufPtrPtr slicePtr dataPtr oldBs rest hinv hlt =>
      AbiCallOk.conseq
        (spec := prostBytesMergeVecDeserSpec γ pl wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice
          oldBs rest s.c2 s.gid0 60 1900096 1108 paFloor saFloor
          s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc)
        (by dsimp only [prostBytesMergeVecDeserSpec, idkpBytesMergeSpec]
            unfold prostBytesMergeDeserSubStack; omega)
        (fun _ => by
          dsimp only [prostBytesMergeVecDeserSpec, idkpBytesMergeSpec, Deser2State.Heap]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ =>
            pure_sepConj_intro_left ⟨h1, h2, h3, by unfold FILE_CAP at h4; omega, hpa_fl, hsa_fl,
              fun valBs nextBs hmb =>
                (s.step2_ok (s.inv_shrink hinv (by omega)) (mergeBytes_some_len_add hmb) hpa_fl hsa_fl).1⟩
              Entails.rfl)
        (fun _ _ => by
          dsimp only [prostBytesMergeVecDeserSpec, idkpBytesMergeSpec, Deser2State.Heap]
          cases hmb : mergeBytes wt rest with
          | none =>
            refine sepExists_elim fun paOut => sepExists_elim fun saOut =>
              pure_sepConj_elim_left fun ⟨hp, hs⟩ => ?_
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
            refine Entails.trans ?_ herr_push_mono
            refine Entails.trans ?_ (sepExists_intro _ paOut)
            refine Entails.trans ?_ (sepExists_intro _ saOut)
            exact pure_sepConj_intro_left ⟨hp, hs⟩ Entails.rfl
          | some val =>
            rcases val with ⟨valBs, nextBs⟩
            have hstep := s.step2_ok (s.inv_shrink hinv (by omega)) (mergeBytes_some_len_add hmb) hpa_fl hsa_fl
            refine pure_sepConj_elim_left fun hz => ?_
            refine Entails.trans ?_ (sepExists_intro _ (s.step2 valBs.length))
            exact pure_sepConj_intro_left ⟨hz, hstep.2, rfl⟩ Entails.rfl)
        (prost_bytes_merge_vec_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest s.c2 s.gid0 60 1900096 1108
          paFloor saFloor s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
          hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen)
  }

/-! ## Top-Level Pooled `P002` `IdentityKeyPair::try_from` Contracts -/

theorem identity_key_pair_try_from_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots stackNeed : Nat)
    (hpn : KEY_CODEC_POOL_PHYS ≤ codecPhys)
    (hsn : KEY_CODEC_POOL_SLOTS ≤ codecSlots)
    (hst : 224 + prostDecodeSubStack
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr identityKeyPairTryFromAtom.id) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots stackNeed) :=
  identity_key_pair_try_from_gen_atom_ok
    (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
    sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots stackNeed
    hst hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire fun hbs hpa hsa =>
      deser2IdkpBackend hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        dqSlice bs physAvail slotsAvail codecPhys codecSlots (stackNeed - 224)
        hpn hsn (by omega) hbs hpa hsa hpl halloc hcodecs hrt hm hwire hwireMod hwireCtx
        hslowCode hslowSym hslowVen

theorem identity_key_pair_try_from_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots stackNeed : Nat)
    (hpn : KEY_CODEC_POOL_PHYS ≤ codecPhys)
    (hsn : KEY_CODEC_POOL_SLOTS ≤ codecSlots)
    (hst : 224 + prostDecodeSubStack
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots stackNeed) := by
  intro m
  rw [show identityKeyPairTryFromSym =
      "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from" from rfl,
    hpl.sym_52]
  exact identity_key_pair_try_from_pool_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots stackNeed
    hpn hsn hst hpl halloc hcore hcodecs hrt hm hlog hlog_align hlog_bnd
    hwire hwireMod hwireCtx hslowCode hslowSym hslowVen

/-- Direct-postcondition `AbiSpec` matching `Cli.StoresSpecs.identityKeyPairTryFromSpec`'s layout
at `stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))`
and arbitrary `(codecPhys, codecSlots)`. -/
@[expose] def identityKeyPairTryFromDirectSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - codecPhys) (slotsAvail - codecSlots)

#derive_abi_frames identityKeyPairTryFromDirectSpec

theorem identity_key_pair_try_from_pool_32k_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hpn : KEY_CODEC_POOL_PHYS ≤ codecPhys)
    (hsn : KEY_CODEC_POOL_SLOTS ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromDirectSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  intro m
  have hst : 224 + prostDecodeSubStack m ≤
      32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) := by
    unfold prostDecodeSubStack; simp only [Nat.max_def]; split <;> split <;> split <;> omega
  have hok := identity_key_pair_try_from_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots _
    hpn hsn hst hpl halloc hcore hcodecs hrt hm hlog hlog_align hlog_bnd
    hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
  dsimp only at hok
  refine AbiCallOk.conseq
    (spec := identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots _)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hok
  dsimp only [identityKeyPairTryFromSpec, identityKeyPairTryFromDirectSpec]
  refine sepExists_elim fun pa => sepExists_elim fun sa => ?_
  apply pure_sepConj_elim_left; rintro ⟨hpa, hsa⟩
  exact sepConj_mono_right _ (sepConj_mono_right _ (m.Heap_mono hpa hsa))

end LibsignalBinary.Proofs.Protocol.PoolAlloc4f4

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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d

/-!
# Pooled `prost::encoding::bytes::merge` Spec & `DeserErr` Envelope (`Protocol.PoolAlloc5c3`)

Part of [LibsignalBinary](../../../README.md).

Defines the `DeserErr` error-unwinding heap envelope, proves pure `bytesValPoolPhys` /
`bytesValPoolSlots64` allocation + reserve bounds, and specifies `prostBytesMergePoolSpec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5c3

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec SepProp Dfrac Entails GName
  ptsTo ptsToU64 ptsToUninit
  sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngHeapPAt Gib2IfacePred MallocngBlock
)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rawVecMinNonZeroCap rawVecGrowCapGen)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeSubStack ProstBufCursorOwn ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP varintErrPhys varintErrSlots
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (mallocngHeapP_rebudget)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (
  poolAllocPhys bytesValPoolPhys bytesValPoolSlots64 bytesMergePoolPhys bytesMergePoolSlots64
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (
  poolAllocSlots6400 poolAllocSlots6400_bytes64_pair deserPoolPredCore_pe_se_floor
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (DeserPoolBPred deserPoolPredCore_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserPoolHeap DeserHeap0 exit_deserPoolHeap mkDeserPoolIface
)

/-! ## 1. `DeserErr` Envelope & Error Cushion Lending -/

/-- Post-error heap envelope tracking cumulative cushion `(bPhys ≤ maxBP, bSlots ≤ maxBS)`
borrowed from `DeserPoolPred`'s `9.5 MiB / 200-slot` floor. -/
@[expose] def DeserErr (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor maxBP maxBS : Nat) : SepProp :=
  ∃ₛ bPhys bSlots : Nat,
    ⌜bPhys ≤ maxBP ∧ bSlots ≤ maxBS⌝ ∗
    DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots 0 0 0 0

theorem deserPoolHeap_to_err (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor bPhys bSlots maxBP maxBS remPhys remSlots6400 pa sa : Nat}
    (hbp : bPhys ≤ maxBP) (hbs : bSlots ≤ maxBS) :
    DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa ⊢
      DeserErr γ pl gid0 ma0 m0 paFloor saFloor maxBP maxBS := by
  have hreb :
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa ⊢
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots 0 0 0 0 := by
    refine mallocngHeapP_rebudget fun _ pe1 se1 _ hP => ?_
    refine ⟨pa + pe1, sa + se1, by omega, by omega, ?_⟩
    unfold DeserPoolBPred at hP ⊢
    exact ⟨deserPoolPredCore_mono (by omega) (by omega) (by omega) (by omega) hP.1,
      by have := hP.2; unfold Gib2IfacePred at *; omega⟩
  refine Entails.trans hreb ?_
  refine Entails.trans ?_ (sepExists_intro _ bPhys)
  refine Entails.trans ?_ (sepExists_intro _ bSlots)
  exact pure_sepConj_intro_left ⟨hbp, hbs⟩ Entails.rfl

theorem deserHeap0_to_err (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor maxBP maxBS remPhys remSlots6400 : Nat} :
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ⊢
      DeserErr γ pl gid0 ma0 m0 paFloor saFloor maxBP maxBS :=
  deserPoolHeap_to_err γ pl (Nat.zero_le _) (Nat.zero_le _)

theorem deserErr_mono (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor bp1 bp2 bs1 bs2 : Nat}
    (hp : bp1 ≤ bp2) (hs : bs1 ≤ bs2) :
    DeserErr γ pl gid0 ma0 m0 paFloor saFloor bp1 bs1 ⊢
      DeserErr γ pl gid0 ma0 m0 paFloor saFloor bp2 bs2 :=
  sepExists_mono fun _ => sepExists_mono fun _ =>
    pure_sepConj_elim_left fun ⟨h1, h2⟩ =>
      pure_sepConj_intro_left ⟨Nat.le_trans h1 hp, Nat.le_trans h2 hs⟩ Entails.rfl

theorem deserErr_lend (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor maxBP maxBS addP addS : Nat}
    (hp : maxBP + addP ≤ 9400000) (hs : maxBS + addS ≤ 196) :
    DeserErr γ pl gid0 ma0 m0 paFloor saFloor maxBP maxBS ⊢
      ∃ₛ bP bS : Nat,
        ⌜bP ≤ maxBP + addP ∧ bS ≤ maxBS + addS⌝ ∗
        DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bP bS 0 0 addP addS := by
  refine sepExists_elim fun bP0 => sepExists_elim fun bS0 =>
    pure_sepConj_elim_left fun ⟨hbP0, hbS0⟩ => ?_
  have hreb :
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bP0 bS0 0 0 0 0 ⊢
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor (bP0 + addP) (bS0 + addS) 0 0 addP addS := by
    refine mallocngHeapP_rebudget fun _ pe1 se1 _ hP => ?_
    unfold DeserPoolBPred at hP
    obtain ⟨hpe, hse⟩ := deserPoolPredCore_pe_se_floor hP.1
    refine ⟨pe1 - addP, se1 - addS, by omega, by omega, ?_⟩
    unfold DeserPoolBPred
    rw [show pe1 - addP + (bP0 + addP) = pe1 + bP0 by omega,
        show se1 - addS + (bS0 + addS) = se1 + bS0 by omega]
    exact ⟨hP.1, by have := hP.2; unfold Gib2IfacePred at *; omega⟩
  refine Entails.trans hreb ?_
  refine Entails.trans ?_ (sepExists_intro _ (bP0 + addP))
  refine Entails.trans ?_ (sepExists_intro _ (bS0 + addS))
  exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

theorem exit_deserErr (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor maxBP maxBS : Nat}
    (hp : maxBP ≤ 9000000) (hs : maxBS ≤ 180) :
    DeserErr γ pl gid0 ma0 m0 paFloor saFloor maxBP maxBS ⊢
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl paFloor saFloor := by
  refine sepExists_elim fun bP => sepExists_elim fun bS =>
    pure_sepConj_elim_left fun ⟨hbP, hbS⟩ => ?_
  have h := exit_deserPoolHeap γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
    (paFloor := paFloor) (saFloor := saFloor) (bPhys := bP) (bSlots := bS)
    (remPhys := 0) (remSlots6400 := 0) (pa := 0) (sa := 0)
    (Nat.le_trans hbP hp) (Nat.le_trans hbS hs)
  rwa [Nat.add_zero, Nat.add_zero] at h

theorem mallocPhysCost_72_le : mallocPhysCost 72 ≤ 1200000 ∧ mallocSlotsCost 72 ≤ 36 := by
  have hlt : 72 < MMAP_THRESHOLD := by decide
  refine ⟨?_, ?_⟩
  · unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
  · unfold mallocSlotsCost; simp [hlt]

theorem mallocPhysCost_128_le : mallocPhysCost 128 ≤ 1200000 ∧ mallocSlotsCost 128 ≤ 36 := by
  have hlt : 128 < MMAP_THRESHOLD := by decide
  refine ⟨?_, ?_⟩
  · unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
  · unfold mallocSlotsCost; simp [hlt]

theorem varintErr_le : varintErrPhys ≤ 2200000 ∧ varintErrSlots ≤ 68 := by
  have hlt72 : 72 < MMAP_THRESHOLD := by decide
  have hlt128 : 128 < MMAP_THRESHOLD := by decide
  have hp72 : mallocPhysCost 72 ≤ 1081344 := by
    unfold mallocPhysCost; simp only [hlt72, ↓reduceIte, Nat.min_def]; split <;> omega
  have hp128 : mallocPhysCost 128 ≤ 1081344 := by
    unfold mallocPhysCost; simp only [hlt128, ↓reduceIte, Nat.min_def]; split <;> omega
  have hs72 : mallocSlotsCost 72 = 32 := by unfold mallocSlotsCost; simp [hlt72]
  have hs128 : mallocSlotsCost 128 = 32 := by unfold mallocSlotsCost; simp [hlt128]
  unfold varintErrPhys varintErrSlots; omega

/-! ## 2. Pure `bytesValPoolPhys` / `bytesValPoolSlots64` Bounds & `prostBytesMergePoolSpec` -/

private theorem poolAllocPhys_le_linear {k : Nat} (hk : 1 ≤ k) :
    poolAllocPhys k ≤ 2 * k + 24576 := by
  unfold poolAllocPhys
  by_cases h0 : k = 0
  · omega
  · by_cases h126 : k ≤ 126 <;> simp [h0, h126]

private theorem poolAllocSlots6400_le_25600 (k : Nat) : poolAllocSlots6400 k ≤ 25600 := by
  unfold poolAllocSlots6400
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h64 : k ≤ 64
    · simp [h0, h64]
    · by_cases h108 : k ≤ 108
      · simp [h0, h64, h108]
      · by_cases h126 : k ≤ 126 <;> simp [h0, h64, h108, h126]

theorem bytesValPool_alloc_only {n : Nat} (hn : 1 ≤ n) :
    poolAllocPhys n ≤ bytesValPoolPhys n ∧
    poolAllocSlots6400 n ≤ 100 * bytesValPoolSlots64 n := by
  have hne0 : n ≠ 0 := by omega
  by_cases h64 : n ≤ 64
  · have h126 : n ≤ 126 := by omega
    unfold poolAllocPhys bytesValPoolPhys poolAllocSlots6400 bytesValPoolSlots64
    simp [hne0, h64, h126]
  · have hl := poolAllocPhys_le_linear hn
    have hs := poolAllocSlots6400_le_25600 n
    unfold bytesValPoolPhys bytesValPoolSlots64
    simp only [hne0, h64, ↓reduceIte]; omega

theorem bytesValPool_alloc_and_reserve {n oldCap : Nat} (hn : 1 ≤ n) (holt : oldCap < n) :
    let newCap := rawVecGrowCapGen 1 oldCap n
    poolAllocPhys n + poolAllocPhys newCap ≤ bytesValPoolPhys n ∧
    poolAllocSlots6400 n + poolAllocSlots6400 newCap ≤ 100 * bytesValPoolSlots64 n := by
  dsimp only
  have hne0 : n ≠ 0 := by omega
  have hm8 : rawVecMinNonZeroCap 1 = 8 := rfl
  let newCap := rawVecGrowCapGen 1 oldCap n
  have hge8 : 8 ≤ newCap := Nat.le_max_right _ _
  have hnew_ne0 : newCap ≠ 0 := by omega
  by_cases h64 : n ≤ 64
  · have hnew126 : newCap ≤ 126 := by
      dsimp only [newCap, rawVecGrowCapGen]
      rw [hm8, Nat.max_le, Nat.max_le]
      exact ⟨⟨by omega, by omega⟩, by decide⟩
    have hn126 : n ≤ 126 := by omega
    have hp : poolAllocPhys n + poolAllocPhys newCap ≤ bytesValPoolPhys n := by
      unfold poolAllocPhys bytesValPoolPhys
      simp [hne0, hnew_ne0, h64, hn126, hnew126]
    exact ⟨hp, poolAllocSlots6400_bytes64_pair hn h64 hnew126⟩
  · have hnew2n : newCap ≤ 2 * n := by
      dsimp only [newCap, rawVecGrowCapGen]
      rw [hm8, Nat.max_le, Nat.max_le]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hp1 := poolAllocPhys_le_linear hn
    have hp2 := poolAllocPhys_le_linear (by omega : 1 ≤ newCap)
    have hs1 := poolAllocSlots6400_le_25600 n
    have hs2 := poolAllocSlots6400_le_25600 newCap
    dsimp only [newCap] at hnew2n hp2 hs2
    unfold bytesValPoolPhys bytesValPoolSlots64
    simp only [hne0, h64, ↓reduceIte]; omega

@[simp] theorem prostBytesMergeSubStack_deser_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    prostBytesMergeSubStack (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16
      secureByte γ gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) = 5136 := by
  unfold prostBytesMergeSubStack
  rw [PoolAlloc5c1.mkDeserPoolIface_mallocStackNeed,
    PoolAlloc5c1.mkDeserPoolIface_reallocStackNeed,
    PoolAlloc5c1.mkDeserPoolIface_freeStackNeed]
  decide

/-- Pooled `.gib2` `AbiSpec` for `prostBytesMergeVecAtom` (`P038`) over `DeserHeap0`. -/
@[expose] def prostBytesMergePoolSpec (γ : GName) (pl : LinkPlacement) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 224 + 5136
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1 = vecPtr ∧
      rb.x2 = bufPtrPtr ∧
      bs.length ≤ PROTO_LEN_CAP ∧
      bytesMergePoolPhys wt bs ≤ remPhys ∧
      100 * bytesMergePoolSlots64 wt bs ≤ remSlots6400⌝ ∗
    RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    match mergeBytes wt bs with
    | some (valBs, bs') =>
      ⌜rb'.x0 = 0#64⌝ ∗
      RustVecU8Own (MallocngBlock γ) vecPtr .full valBs ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - bytesMergePoolPhys wt bs)
        (remSlots6400 - 100 * bytesMergePoolSlots64 wt bs)
    | none =>
      RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗
      ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
      DeserErr γ pl gid0 ma0 m0 paFloor saFloor 1200000 36

#derive_abi_frames prostBytesMergePoolSpec

end LibsignalBinary.Proofs.Protocol.PoolAlloc5c3

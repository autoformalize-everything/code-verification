/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.RecordCodecs.Proto
import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b2
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d2
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsProst1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import GeneratedLean.ProtocolAtoms
import GeneratedLean.RuntimeAtoms

/-!
# `IdentityKeyPair::serialize` Pooled Proof (`Protocol.KeygenIdentitySer`)

Proves `identity_key_pair_serialize_deser_atom_ok` and `identity_key_pair_serialize_deser_sym_ok`
(`256` insns) for `IdentityKeyPair::serialize` returning `Box<[u8]>` in `(x0, x1)` over full-range
`.gib2` `DeserHeap0`:
1. Establishes a tight slotted `DeserHeap0` allocator lemma for `req = 69` (`sc ∈ {4, 5}`,
   `dP ≤ 119`, `dS ≤ 371 ≤ 375`) so all `5` heap allocations (`33, 33, 32, 32, 69` B) fit within
   `(ID_KP_SER_POOL_PHYS, ID_KP_SER_POOL_SLOTS6400) = (2048, 2048)` (`1920 ≤ 2048`, `1875 ≤ 2048`).
2. Establishes private pooled `PublicKey::serialize`, `PrivateKey::serialize`, and zero-loss
   `__rust_dealloc` bridges on `DeserHeap0`.
3. Symbolically executes the straight-line path of `IdentityKeyPair::serialize` (fixed field lengths
   `33` and `32` yield `encoded_len = 69`, killing all overflow/empty/reserve/shrink branches),
   discharging the two `encode_varint` calls via `prost_encode_varint_cap_atom_ok` and freeing all
   four temporary buffers before returning `(outBufPtr, 69)`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.KeygenIdentitySer

open Arm64 (USER_VA_LIMIT leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails AbiSpec AbiCallOk Reaches
  StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  sepExists_intro sepConj_mono pure_sepConj_intro_left bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngDepsIfaceAt MallocngBlock MallocngHeapPAt
  Gib2IfacePred SlottedSizeClassChoice SlottedOpenStepAt
  maxMallocReqAt maxMallocReqAt_gib2 mkMallocngIfaceGib2
  freeBlockBudgetSpec mallocOpenPoolStepSpecAt malloc_open_pool_step_sym_ok_at
  inv_groupId_nodup mallocngStateInv_group_props
)
open VerifiedLibraries.Mallocng.Pure (
  MallocngState GroupDesc MallocngStateInv MMAP_THRESHOLD
  mallocPhysCost mallocSlotsCost ctz32Pure heapPhysUsed mappedGroupCount heapSlotsUsed
  commitUserAllocState
)
open VerifiedLibraries.RustStd (
  rustAllocSym rdlAllocSym rustDeallocSym
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom rust_alloc_shim_tail_jump26_sym_ok
)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey djbType)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure encodeProto3BytesField)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom)
open LibsignalBinary.Generated.Protocol (
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom
  rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCarvedCtx ProtocolCoreCtx ProtocolCodecsCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt IdentityKeyAt PrivateKeyAt IdentityKeyPairAt
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSym privateKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (freeMetaSupply gib2IfacePred_slotted)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (zeroMaskNoFree_of_inv filter_map_set_eq_cond)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a (isNewRootAt newRootPhysAt)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS DESER_WARMUP_SLOTS64 poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (
  poolAllocSlots6400 sumBelow_congr
  newRootCountAt newMedPhysSum newOtherPhysSum newMedCountSum newOtherCountSum
  leafPaid_bounds_fin slottedChoice_sc_bounds_126
  capsPaidPhys capsPaidS6400 DeserPoolPredCore DeserPoolPred deserPoolPredCore_pe_se_floor
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b1 (
  SlotChildSound mem_eq_of_gid inv_to_slotChildSound slotChildSound_pullback_commit
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b2 (oldParentClosed_of_newSlotNewChild)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserHeap0 mkDeserPoolIface mkDeserPoolIface_ctx deserHeap0_mono deserPoolHeap_absorb
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  mallocCost_le_floor_add_pool rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rust_alloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (DeserPoolBPred deserPoolPred_pe_se_floor)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d1 (allocSlotStepTrace_deser_step)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d2 (BumpDelta commitUserAlloc_deser_bump)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProst1 (prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (bv_ofNat_add)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  encodeBytesField_eq_spqr vecU8CapOwn_open_copy
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  identityKeyPairSerializeSym identityKeyPairSerializeAtom
  ProtocolKeygenPlacement ProtocolKeygenLoadedCtx
  ID_KP_SER_POOL_PHYS ID_KP_SER_POOL_SLOTS6400
  publicKeySerializeDeserSpec publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30
  identityKeyPairSerializeDeserSpec
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30

/-! ## 1. Tight `req = 69` Slotted `DeserHeap0` Allocator (`(384, 375)`) & Zero-Loss Dealloc -/

private theorem bump_le_384_375_of_69 {sc dP dS : Nat}
    (hch : SlottedSizeClassChoice 69 sc) (hb : BumpDelta sc dP dS) :
    dP ≤ 384 ∧ dS ≤ 375 := by
  have hsc5 : sc ≤ 5 := by
    have h4 : VerifiedLibraries.Mallocng.Pure.sizeToClass 69 = 4 := by decide
    rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> omega
  rcases hb with ⟨rfl, rfl⟩ | ⟨h7, _, _⟩ | ⟨h19, _, _⟩ | ⟨h15, _, _⟩ |
    ⟨t, ht7, hsc20, _, _, hk_pos, rfl, rfl⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · omega
  · omega
  · omega
  · obtain ⟨_, _, _, _, hb5, _, _⟩ := leafPaid_bounds_fin ⟨sc, hsc20⟩ ⟨t, ht7⟩ hk_pos
    obtain ⟨hp, hs⟩ := hb5 hsc5
    dsimp only at hp hs
    exact ⟨by omega, by omega⟩

private theorem deserPoolPred_alloc_slotted_69 {gid0 ma0 m0 remPhys remSlots6400 : Nat}
    {st st'' : MallocngState} {pe se physRem slotsRem : Nat}
    (hp_rem : 384 ≤ remPhys) (hs_rem : 375 ≤ remSlots6400)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st 0 pe 0 se)
    (hstep : SlottedOpenStepAt .gib2 false 69 pe se st st'' physRem slotsRem) :
    DeserPoolPred gid0 ma0 m0 (remPhys - 384) (remSlots6400 - 375)
      st'' 0 physRem 0 slotsRem := by
  have h1 : 1 ≤ 69 := by decide
  have hlt : 69 < MMAP_THRESHOLD := by decide
  have hstep' := hstep
  obtain ⟨hgid0, hma0, hm0, hmb0, hop0, hwf0,
    tagOf0, ru, cuL, cu15, cu19, m63Paid, htwf0, hcaps0, hmc0, hp0, hs0⟩ := hP.1
  obtain ⟨hinv'', _, _, _, sc, gPos, st', hgPos, off, hsc48, hch, hpostOk, hextra, _, _, hst''⟩ := hstep
  have hgid_le : st.nextGroupId ≤ st'.nextGroupId := hextra.2.2.2.2.1
  have hgrel := hextra.2.2.2.2.2.1
  obtain ⟨hphys_std, hslots_std, _, hphys_tr, hslots_tr, htr⟩ := hextra.2.2.2.2.2.2
  obtain ⟨_, hidx, hdr3, hsl_free, hg_sc, _⟩ := hpostOk.slot_free_props hsc48
  obtain ⟨_, him0, hnc0⟩ := inv_to_slotChildSound hinv hop0
  let g := st'.groups[gPos]'hgPos
  let g' : GroupDesc := { g with
    availMask := VerifiedLibraries.Mallocng.Pure.popLowestBit32 g.availMask
    slots := g.slots.set (ctz32Pure g.availMask) (.userAlloc st'.nextAllocId 69 off) }
  have hsnd'' : SlotChildSound st'' := by
    have hnd'' := inv_groupId_nodup hinv''
    have hgw'' := (mallocngStateInv_group_props hinv'').1
    refine ⟨hnd'', fun pg hpg k hk cgid r o heq => ?_,
      fun p1 hp1 p2 hp2 k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2 => ?_⟩
    · have hsl := (hgw'' pg hpg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk
      dsimp only at hsl; rw [heq] at hsl
      obtain ⟨cg, hcg, hid, hsc, hmp, _, _⟩ := hsl.2.2.2.2; exact ⟨cg, hcg, hid, hsc, hmp⟩
    · have s1 := (hgw'' p1 hp1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k1 hk1
      have s2 := (hgw'' p2 hp2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k2 hk2
      dsimp only at s1 s2; rw [e1] at s1; rw [e2] at s2
      obtain ⟨c1, hc1, id1, _, _, ps1, _⟩ := s1.2.2.2.2
      obtain ⟨c2, hc2, id2, _, _, ps2, _⟩ := s2.2.2.2.2
      have heq_c := mem_eq_of_gid hnd'' hc1 hc2 (id1.trans id2.symm)
      subst heq_c; rw [ps1] at ps2; injection ps2 with hpair; injection hpair with hp_eq hk_eq
      exact ⟨hp_eq, hk_eq⟩
  have hsnd_c : SlotChildSound (commitUserAllocState st' gPos g') := by
    dsimp only [g', g]; rwa [← hst'']
  have hsnd1 := slotChildSound_pullback_commit (g' := g') hgPos hidx
    (fun cgid r o heq => by rw [hsl_free] at heq; nomatch heq) rfl rfl rfl rfl hsnd_c
  have hnew_gid : ∀ g1 ∈ st'.groups,
      (∀ g0 ∈ st.groups, g1.groupId ≠ g0.groupId ∨ g1.mapPages ≠ g0.mapPages) →
      gid0 ≤ g1.groupId := fun g1 hg1 hnot => by
    rcases hgrel.1 g1 hg1 with ⟨g0, hg0, e1, _, _, e4, _⟩ | ⟨hge, _⟩
    · rcases hnot g0 hg0 with h1' | h4'
      · exact absurd e1 h1'
      · exact absurd e4 h4'
    · omega
  obtain ⟨hma1, hold1, hmb1, hwf1, hnc1, ⟨tagOf1, htwf1, hcaps1⟩, hmc1, hpb_eq, hmc_eq⟩ :=
    allocSlotStepTrace_deser_step gid0 ma0 m0 hsc48 htr (zeroMaskNoFree_of_inv hinv)
      hma0 hm0 hmb0 hwf0 hnc0 him0 htwf0 hcaps0 hmc0 hsnd1 hnew_gid
  obtain ⟨hwf'', hnc'', htwf'', ru', cuL', cu15', cu19', dP, dS, hcaps'', hmc'', hcP, hcS, hbd⟩ :=
    commitUserAlloc_deser_bump (off := off) (req := 69) hgPos hidx hsl_free hg_sc hsc48
      hwf1 hnc1 htwf1 hcaps1 hmc1
  rw [← hst''] at hwf'' hnc'' htwf'' hcaps'' hmc''
  obtain ⟨hdP_le, hdS_le⟩ := bump_le_384_375_of_69 hch hbd
  have hop'' : LibsignalBinary.Proofs.Protocol.PoolAlloc5b.OldParentClosed gid0 st'' :=
    oldParentClosed_of_newSlotNewChild hinv'' hnc''
  have hold'' : (st''.groups.filter (fun x => decide (x.groupId < gid0))).length ≤ m0 := by
    rw [hst'']; dsimp only [commitUserAllocState]
    have hs := congrArg List.length (filter_map_set_eq_cond st'.groups hgPos g'
      (fun x => decide (x.groupId < gid0)) (fun _ => ()) rfl (fun _ => rfl))
    simp only [List.length_map] at hs; rw [hs]; exact hold1
  have hmp'' : newMedPhysSum gid0 st'' = newMedPhysSum gid0 st' := by
    have hrp : ∀ r, newRootPhysAt gid0 r st'' = newRootPhysAt gid0 r st' := fun r => by
      unfold newRootPhysAt; rw [hst'']; dsimp only [commitUserAllocState]
      exact congrArg List.sum (filter_map_set_eq_cond st'.groups hgPos g'
        (isNewRootAt gid0 r) GroupDesc.physBytes rfl (fun _ => rfl))
    unfold newMedPhysSum; rw [hrp 15, hrp 19, hrp 23]
  have hop_sum'' : newOtherPhysSum gid0 st'' = newOtherPhysSum gid0 st' :=
    sumBelow_congr 48 fun r _ => by
      split
      · unfold newRootPhysAt; rw [hst'']; dsimp only [commitUserAllocState]
        exact congrArg List.sum (filter_map_set_eq_cond st'.groups hgPos g'
          (isNewRootAt gid0 r) GroupDesc.physBytes rfl (fun _ => rfl))
      · rfl
  have hmcs'' : newMedCountSum gid0 st'' = newMedCountSum gid0 st' := by
    have hrc : ∀ r, newRootCountAt gid0 r st'' = newRootCountAt gid0 r st' := fun r => by
      unfold newRootCountAt; rw [hst'']; dsimp only [commitUserAllocState]
      have hs := congrArg List.length (filter_map_set_eq_cond st'.groups hgPos g'
        (isNewRootAt gid0 r) (fun _ => ()) rfl (fun _ => rfl))
      simp only [List.length_map] at hs; exact hs
    unfold newMedCountSum; rw [hrc 15, hrc 19, hrc 23]
  have hocs'' : newOtherCountSum gid0 st'' = newOtherCountSum gid0 st' :=
    sumBelow_congr 48 fun r _ => by
      split
      · unfold newRootCountAt; rw [hst'']; dsimp only [commitUserAllocState]
        have hs := congrArg List.length (filter_map_set_eq_cond st'.groups hgPos g'
          (isNewRootAt gid0 r) (fun _ => ()) rfl (fun _ => rfl))
        simp only [List.length_map] at hs; exact hs
      · rfl
  have hmeta'' : st''.metaAreas = st'.metaAreas ∧ st''.groups.length = st'.groups.length ∧
      freeMetaSupply st'' = freeMetaSupply st' ∧ st''.nextGroupId = st'.nextGroupId := by
    rw [hst'']; dsimp only [commitUserAllocState]; exact ⟨rfl, List.length_set, rfl, rfl⟩
  unfold heapPhysUsed at hphys_tr; unfold heapSlotsUsed at hslots_tr
  have hp_fin : DESER_WARMUP_PHYS + (remPhys - 384) +
      capsPaidPhys ru' cuL' cu15' cu19' m63Paid ≤
      physRem + newMedPhysSum gid0 st'' + newOtherPhysSum gid0 st'' +
        4096 * (st''.metaAreas.length - ma0) := by
    rw [hcP, hmp'', hop_sum'', hmeta''.1]
    generalize DESER_WARMUP_PHYS = W at hp0 ⊢
    generalize capsPaidPhys ru cuL cu15 cu19 m63Paid = CP at hp0 ⊢
    generalize newMedPhysSum gid0 st = MP0 at hp0 hpb_eq
    generalize newOtherPhysSum gid0 st = OP0 at hp0 hpb_eq
    generalize newMedPhysSum gid0 st' = MP1 at hpb_eq ⊢
    generalize newOtherPhysSum gid0 st' = OP1 at hpb_eq ⊢
    generalize (st.groups.map GroupDesc.physBytes).sum = PB0 at hpb_eq hphys_tr
    generalize (st'.groups.map GroupDesc.physBytes).sum = PB1 at hpb_eq hphys_tr
    generalize st.metaAreas.length = MA0 at hma0 hp0 hphys_tr
    generalize st'.metaAreas.length = MA1 at hma1 hphys_tr ⊢
    clear * - hp_rem hdP_le hma0 hma1 hp0 hpb_eq hphys_tr
    omega
  have hs_fin : 100 * DESER_WARMUP_SLOTS64 + (remSlots6400 - 375) +
      capsPaidS6400 ru' cuL' cu15' cu19' m63Paid ≤
      6400 * slotsRem + 12800 * newMedCountSum gid0 st'' +
        12800 * newOtherCountSum gid0 st'' + 12800 * (st''.metaAreas.length - ma0) := by
    rw [hcS, hmcs'', hocs'', hmeta''.1]
    generalize DESER_WARMUP_SLOTS64 = WS at hs0 ⊢
    generalize capsPaidS6400 ru cuL cu15 cu19 m63Paid = CS at hs0 ⊢
    generalize newMedCountSum gid0 st = MC0 at hs0 hmc_eq
    generalize newOtherCountSum gid0 st = OC0 at hs0 hmc_eq
    generalize newMedCountSum gid0 st' = MC1 at hmc_eq ⊢
    generalize newOtherCountSum gid0 st' = OC1 at hmc_eq ⊢
    generalize mappedGroupCount st = MG0 at hmc_eq hslots_tr
    generalize mappedGroupCount st' = MG1 at hmc_eq hslots_tr
    generalize st.metaAreas.length = MA0 at hma0 hs0 hslots_tr
    generalize st'.metaAreas.length = MA1 at hma1 hslots_tr ⊢
    clear * - hs_rem hdS_le hma0 hma1 hs0 hmc_eq hslots_tr
    omega
  have hcore : DeserPoolPredCore gid0 ma0 m0 (remPhys - 384) (remSlots6400 - 375)
      st'' 0 physRem 0 slotsRem :=
    ⟨by omega, by rw [hmeta''.1]; exact hma1, hold'',
      by rw [hmeta''.1, hmeta''.2.1, hmeta''.2.2.1]; exact hmb1,
      hop'', hwf'', tagOf1, ru', cuL', cu15', cu19', m63Paid, htwf'', hcaps'', hmc'', hp_fin, hs_fin⟩
  have hpe := (deserPoolPredCore_pe_se_floor hP.1).1
  have hmc_cost : mallocPhysCost 69 ≤ 1081344 := by decide
  have hgib : Gib2IfacePred st (mallocPhysCost 69) (pe - mallocPhysCost 69) 0 se := by
    have := hP.2; unfold Gib2IfacePred at *; omega
  have hgib' := gib2IfacePred_slotted h1 hlt (Nat.le_refl _) hgib
    (by simpa [show mallocPhysCost 69 + (pe - mallocPhysCost 69) = pe by omega] using hstep')
  exact ⟨hcore, by simpa [Gib2IfacePred] using hgib'⟩

private theorem malloc_deserHeap0_69_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hp_rem : 384 ≤ remPhys) (hs_rem : 375 ≤ remSlots6400) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocOpenPoolStepSpecAt .gib2 (· = 69)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - 384) (remSlots6400 - 375))
        (MallocngBlock γ) 4880) := by
  let P0 := DeserPoolBPred gid0 ma0 m0 0 0 (paFloor + remPhys) (6400 * saFloor + remSlots6400)
  let Q0 := DeserPoolBPred gid0 ma0 m0 0 0
    (paFloor + (remPhys - 384)) (6400 * saFloor + (remSlots6400 - 375))
  refine malloc_open_pool_step_sym_ok_at (vg := .gib2) (P := P0) (Q := Q0)
    (reqCond := (· = 69)) (γ := γ) hplM
    (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) hm ?_ ?_ ?_
    (hmeta_guard := fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (hva_guard := by intros; trivial)
  · intro st pe se r hr1 _ hreq_eq _ hP
    subst hreq_eq
    obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP
    obtain ⟨hmp, hms⟩ := mallocCost_le_floor_add_pool hr1
    have h69p : poolAllocPhys 69 = 384 := by decide
    exact ⟨by omega, by omega⟩
  · intro st st'' pe se r physRem slotsRem _ _ hreq_eq hinv _ hP hstep
    subst hreq_eq
    have h1 := deserPoolPred_alloc_slotted_69
      (show 384 ≤ paFloor + remPhys by omega)
      (show 375 ≤ 6400 * saFloor + remSlots6400 by omega)
      hinv (by simpa [P0, DeserPoolBPred] using hP) hstep
    simpa [Q0, DeserPoolBPred,
      show paFloor + remPhys - 384 = paFloor + (remPhys - 384) by omega,
      show 6400 * saFloor + remSlots6400 - 375 = 6400 * saFloor + (remSlots6400 - 375) by omega] using h1
  · intro _ _ _ _ _ r _ _ hge _ hreq_eq
    subst hreq_eq; exfalso; unfold MMAP_THRESHOLD at hge; omega

private def rdlAllocDeser69Spec (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 4880
  pre := fun rb =>
    ⌜rb.x0.toNat = req ∧ req = 69 ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req ∧
      384 ≤ remPhys ∧ 375 ≤ remSlots6400⌝ ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + req ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ MallocngBlock γ rb'.x0 req ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - 384) (remSlots6400 - 375)

private #derive_abi_frames rdlAllocDeser69Spec

private theorem rust_alloc_deserHeap0_69_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocDeser69Spec γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400) := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlAllocSym)
    hplR.sym_rust_alloc hshim (by decide) (by decide) (by decide) hplR.ven_rust_alloc ?_
  rw [hplR.sym_rdl_alloc]
  have hven := hplR.ven_rdl_alloc
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlAllocDeser69Spec]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x0.toNat = req ∧ req = 69 ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req ∧
        384 ≤ remPhys ∧ 375 ≤ remSlots6400⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4880 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400))
    (by sep_perm) (Reaches.pure_left fun ⟨hreq, h69, hal16, halReq, hpa, hsa⟩ => ?_)
  subst hreq
  sym_steps; sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps; sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      have hmax_gib2 : rb.x0.toNat ≤ maxMallocReqAt .gib2 := by
        rw [maxMallocReqAt_gib2]; omega
      have hmalloc := malloc_deserHeap0_69_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
        secureByte γ hm gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpa hsa
      have h1 : 1 ≤ rb.x0.toNat := by omega
      sym_call hmalloc

private def rustDeallocDeserSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1680
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private #derive_abi_frames rustDeallocDeserSpec

private theorem rust_dealloc_deserHeap0_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let mPool := mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400
  have hmPool : ctx ⊢ mPool.Ctx := by
    dsimp only [mPool]; rw [mkDeserPoolIface_ctx]; exact hm
  have hraw := rust_dealloc_block_in_runtime_ctx mPool ptr req 0 0 hplR hrt hmPool
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec mPool.Heap mPool.Block ptr req 0 0 mPool.freeStackNeed)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [freeBlockBudgetSpec, rustDeallocDeserSpec, mPool, mkDeserPoolIface, DeserHeap0]
      exact Entails.rfl)
    (fun _ _ => ?_) hraw
  dsimp only [freeBlockBudgetSpec, rustDeallocDeserSpec, mPool, mkDeserPoolIface]
  exact deserPoolHeap_absorb γ pl (Nat.zero_le _) (Nat.zero_le _)

/-! ## 2. Private Pooled `PublicKey::serialize` & `PrivateKey::serialize` Helpers -/

private theorem len_leBytes64 (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

private theorem leBytes128_lo32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp

private theorem leBytes128_hi32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [h])]

private theorem leBytes128_pair32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [leBytes128_lo32 h, leBytes128_hi32 h, List.take_append_drop]

private theorem public_key_serialize_deser_sym_ok_priv
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (publicKeySerializeDeserSpec γ pl pkPtr dqPk pk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr publicKeySerializeSym = _ from hplP.sym_25]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v10 := hplP.no_veneers rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id 0x10
  have v1c := hplP.no_veneers rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id 0x1c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have halloc := rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 33 remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [publicKeySerializeDeserSpec, PublicKeyAt]
  sym_open_inv as ⟨hx0, hphys, hslots, hpk32⟩; subst hx0
  sym_stack_alloc 32; stack_frame split (rb.sp - 32#64) [16, 8, 8]
  sym_steps; sym_call hshim; sym_steps
  have hpure_alloc :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 33#64)).toNat = 33 ∧
      1 ≤ 33 ∧ 33 ≤ 2 ^ 30 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 33 ∧
      poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400 :=
    ⟨by decide, by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩; sym_branch hoom
  · exfalso; simp [hbuf_ne] at hoom
  · have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
    have huninit33 : ∀ p : BitVec 64,
        ptsToUninit p 33 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 16 ∗ ptsToUninit (p + 17#64) 16) := fun p => by
      rw [ptsToUninit_add (addr := p) (m := 1) (n := 32) (by decide),
          ptsToUninit_add (addr := p + 1#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc]; rfl
    rw [huninit33]; sym_steps
    have h5b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 5#64)) = 5#8 := rfl
    rw [leBytes128_lo32 hpk_len, leBytes128_hi32 hpk_len, h5b]
    have hjoin_ser : ∀ p : BitVec 64, p.toNat + 33 ≤ 2 ^ 64 →
        (ptsTo p .full [5#8] ∗ ptsTo (p + 1#64) .full (pk.bytes.toList.take 16) ∗
          ptsTo (p + 17#64) .full (pk.bytes.toList.drop 16)) = ptsTo p .full pk.serialize := by
      intro p hp
      have l1 : (pk.bytes.toList.take 16).length = 16 := by simp [hpk_len]
      have hser : pk.serialize = [5#8] ++ (pk.bytes.toList.take 16 ++ pk.bytes.toList.drop 16) := by
        simp [PublicKey.serialize, djbType, List.take_append_drop]
      rw [hser, ptsTo_append (by simp [hpk_len] at hp ⊢), List.length_singleton,
          ptsTo_append (by simp [hpk_len] at hp ⊢), l1]
      simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq (hjoin_ser rb_ret.x0 (by omega))]
    stack_frame join (rb.sp - 32#64); sym_stack_free
    dsimp only [BoxSliceRegsOwn]
    have hser_len : pk.serialize.length = 33 := by simp [PublicKey.serialize, hpk_len]
    simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte]
    sym_ret

private theorem private_key_serialize_deser_sym_ok_priv
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx
      (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr privateKeySerializeSym = _ from hplP.sym_37]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v14 := hplP.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id 0x14
  have v20 := hplP.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id 0x20
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have halloc := rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 32 remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [privateKeySerializeDeserSpec, PrivateKeyAt]
  sym_open_inv as ⟨hx8, hx0, hsret24, hphys, hslots, hsk32⟩; subst hx8 hx0
  sym_stack_alloc 32; stack_frame split (rb.sp - 32#64) [16, 16]
  sym_steps; sym_call hshim; sym_steps
  have hpure_alloc :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 ∧
      1 ≤ 32 ∧ 32 ≤ 2 ^ 30 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 32 ∧
      poolAllocPhys 32 ≤ remPhys ∧ poolAllocSlots6400 32 ≤ remSlots6400 :=
    ⟨by decide, by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩; sym_branch hoom
  · exfalso; simp [hbuf_ne] at hoom
  · have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
    rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 8) (by decide)]
    sym_steps
    have h32w : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl
    rw [leBytes128_pair32 hsk_len, h32w]
    have hsret_split : ∀ b : BitVec 64,
        ptsTo rb.x8 .full (leBytes64 32#64 ++ leBytes64 b) =
          (ptsToU64 rb.x8 .full 32#64 ∗ ptsToU64 (rb.x8 + 8#64) .full b) := fun b => by
      rw [ptsTo_append (by simp)]; simp only [len_leBytes64]; rfl
    rw [hsret_split]; stack_frame join (rb.sp - 32#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (bupd_intro _); dsimp only [RustVecU8Own, ptsToU64]; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ 32)
    refine Entails.trans ?_ (sepExists_intro _ rb_ret.x0)
    simp only [hsk_len, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    sep_cancel
    all_goals (try repeat' apply And.intro)
    all_goals first | assumption | rfl | omega

/-! ## 3. Pure `IdentityKeyPairStructure.encode` & Spatial Helpers -/

private theorem idKpEncode_eq (ik : IdentityKey) (sk : PrivateKey) :
    IdentityKeyPairStructure.encode ⟨ik.publicKey.serialize, sk.bytes.toList⟩ =
      ([0x0a#8] ++ encodeVarint 33#64) ++ ik.publicKey.serialize ++
        [0x12#8] ++ encodeVarint 32#64 ++ sk.bytes.toList := by
  have hpk_len : ik.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, ik.publicKey.bytes.toList_length]
  have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
  have hpk_ne : ik.publicKey.serialize ≠ [] := fun h => by simp [h] at hpk_len
  have hsk_ne : sk.bytes.toList ≠ [] := fun h => by simp [h] at hsk_len
  unfold IdentityKeyPairStructure.encode encodeProto3BytesField
  simp only [hpk_ne, hsk_ne, ↓reduceIte]
  rw [encodeBytesField_eq_spqr (tag := 1) (tagByte := 0x0a#8) (by decide),
      encodeBytesField_eq_spqr (tag := 2) (tagByte := 0x12#8) (by decide),
      hpk_len, hsk_len]
  simp only [List.append_assoc]

private theorem exists_eq_of_ne {x : BitVec 64} (_ : x ≠ 0#64) : ∃ p : BitVec 64, x = p := ⟨x, rfl⟩

private theorem reaches_demote_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = len)
    (hk : Reaches onExit pc (ptsToUninit addr len ∗ R) post) :
    Reaches onExit pc P post := by
  subst hlen
  exact Reaches.mono_pre hperm
    (Reaches.bupd_left (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl)
      (AtomSep.bupd_frame_r _ R)) hk)

private theorem reaches_demote_u64_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr w : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU64 addr .full w ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 8 ∗ R) post) :
    Reaches onExit pc P post := by
  dsimp only [ptsToU64] at hperm
  exact reaches_demote_at addr 8 hperm (len_leBytes64 w) hk

/-! ## 4. Main `IdentityKeyPair::serialize` Theorems (`C03`) -/

set_option maxHeartbeats 600000 in
/-- Pooled `IdentityKeyPair::serialize` atom contract on `DeserHeap0` (`C03`), taking
`ProtocolCoreCtx` and `ProtocolCodecsCoreNoTryFromCtx` directly without requiring the 4 `SignalMessage`
atoms. -/
theorem identity_key_pair_serialize_deser_of_codecsCore_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.ProtocolCodecsCoreNoTryFromCtx pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (ik : IdentityKey) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairSerializeAtom.id) ctx
      (identityKeyPairSerializeDeserSpec γ pl selfPtr dqSelf ik sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairSerializeAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have v20 := hplK.no_veneers identityKeyPairSerializeAtom.id 0x20
  have v44 := hplK.no_veneers identityKeyPairSerializeAtom.id 0x44
  have v54 := hplK.no_veneers identityKeyPairSerializeAtom.id 0x54
  have v68 := hplK.no_veneers identityKeyPairSerializeAtom.id 0x68
  have v74 := hplK.no_veneers identityKeyPairSerializeAtom.id 0x74
  have vb0 := hplK.no_veneers identityKeyPairSerializeAtom.id 0xb0
  have vc0 := hplK.no_veneers identityKeyPairSerializeAtom.id 0xc0
  have vd4 := hplK.no_veneers identityKeyPairSerializeAtom.id 0xd4
  have ve8 := hplK.no_veneers identityKeyPairSerializeAtom.id 0xe8
  have vfc := hplK.no_veneers identityKeyPairSerializeAtom.id 0xfc
  have v15c := hplK.no_veneers identityKeyPairSerializeAtom.id 0x15c
  have v16c := hplK.no_veneers identityKeyPairSerializeAtom.id 0x16c
  have v1a0 := hplK.no_veneers identityKeyPairSerializeAtom.id 0x1a0
  have v1c8 := hplK.no_veneers identityKeyPairSerializeAtom.id 0x1c8
  have v250 := hplK.no_veneers identityKeyPairSerializeAtom.id 0x250
  have v278 := hplK.no_veneers identityKeyPairSerializeAtom.id 0x278
  have v2d8 := hplK.no_veneers identityKeyPairSerializeAtom.id 0x2d8
  have v2ec := hplK.no_veneers identityKeyPairSerializeAtom.id 0x2ec
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [identityKeyPairSerializeDeserSpec, IdentityKeyPairAt, IdentityKeyAt]
  sym_open_inv as ⟨hx0, hremP, hremS, hself64⟩; subst hx0
  have hpk_ser_len : ik.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, ik.publicKey.bytes.toList_length]
  have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
  have hp33 : poolAllocPhys 33 = 384 := by decide
  have hs33 : poolAllocSlots6400 33 = 375 := by decide
  have hp32 : poolAllocPhys 32 = 384 := by decide
  have hs32 : poolAllocSlots6400 32 = 375 := by decide
  have hkpP : ID_KP_SER_POOL_PHYS = 2048 := rfl
  have hkpS : ID_KP_SER_POOL_SLOTS6400 = 2048 := rfl
  sym_stack_alloc 112
  stack_frame split (rb.sp - 112#64) [8, 24, 16, 8, 8, 16, 16, 16]
  sym_steps
  -- 1. Call `PublicKey::serialize(&self.identity_key)` (`+0x20`).
  have hpkSer := public_key_serialize_deser_sym_ok_priv (onExit := onExit) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplP hcore hrt hm rb.x0 dqSelf ik.publicKey
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  have hp1 : rb.x0 = rb.x0 ∧ poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400 :=
    ⟨rfl, by omega, by omega⟩
  sym_call hpkSer
  dsimp only [BoxSliceRegsOwn]
  simp only [hpk_ser_len, show ¬(33 = 0) by decide, ↓reduceIte]
  sym_open_inv as ⟨_, hpub1_ne, hpub1_bnd, hpub1_len⟩
  rw [hpub1_len]
  obtain ⟨pub1Ptr, hpub1_eq⟩ := exists_eq_of_ne hpub1_ne
  rw [hpub1_eq] at hpub1_ne hpub1_bnd ⊢
  -- 2. Clone `pub1` (`33` B) into `pub2` (`+0x24..+0x68`).
  sym_steps; sym_call hshim; sym_steps
  have halloc2 := rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 33
    (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33)
  have hp2 :
      (33#64 : BitVec 64).toNat = 33 ∧ 1 ≤ 33 ∧ 33 ≤ 2 ^ 30 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 33 ∧
      poolAllocPhys 33 ≤ remPhys - poolAllocPhys 33 ∧
      poolAllocSlots6400 33 ≤ remSlots6400 - poolAllocSlots6400 33 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by omega, by omega⟩
  sym_call halloc2
  sym_open_inv as ⟨hpub2_ne, _, _, hpub2_bnd⟩
  obtain ⟨pub2Ptr, hpub2_eq⟩ := exists_eq_of_ne hpub2_ne
  rw [hpub2_eq] at hpub2_ne hpub2_bnd ⊢
  sym_branch hoom2
  · exfalso; simp [hpub2_ne] at hoom2
  · sym_steps
    have hmc1 := memcpy_in_rt (onExit := onExit) .full ik.publicKey.serialize hplP hrt
    have hmc1_pure :
        ik.publicKey.serialize.length = (33#64 : BitVec 64).toNat ∧
        pub2Ptr.toNat + (33#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
        pub1Ptr.toNat + (33#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
      ⟨by simp [hpk_ser_len], by simpa using hpub2_bnd, by simpa using hpub1_bnd⟩
    sym_call hmc1
    -- 3. Call `PrivateKey::serialize(&self.private_key)` (`+0x74`).
    sym_steps
    have hsp8_24 : (rb.sp - 112#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have hskSer := private_key_serialize_deser_sym_ok_priv (onExit := onExit) hplM muslDeps
      auxvPtr pairs randPtr rand16 secureByte γ hplR hplP hcore hrt hm
      (rb.sp - 112#64 + 8#64) (rb.x0 + 32#64) dqSelf sk
      gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 33 - poolAllocPhys 33)
      (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33)
    have hp3 :
        rb.sp - 112#64 + 8#64 = rb.sp - 112#64 + 8#64 ∧
        rb.x0 + 32#64 = rb.x0 + 32#64 ∧
        (rb.sp - 112#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
        poolAllocPhys 32 ≤ remPhys - poolAllocPhys 33 - poolAllocPhys 33 ∧
        poolAllocSlots6400 32 ≤ remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 :=
      ⟨rfl, rfl, hsp8_24, by omega, by omega⟩
    sym_call hskSer
    -- 4. Unpack `priv1` `Vec<u8>` at `sp + 8` and clone `priv1` (`32` B) into `priv2`.
    dsimp only [RustVecU8Own]
    sym_open_inv as ⟨priv1Cap, priv1Ptr, _, hpriv1_le, hpriv1_63, hpriv1_ne, hpriv1_bnd⟩
    have hpriv1_cap_pos : priv1Cap ≠ 0 := by omega
    simp only [hpriv1_cap_pos, ↓reduceIte, hsk_len, BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps; sym_call hshim; sym_steps
    have halloc4 := rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
      randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 32
      (remPhys - poolAllocPhys 33 - poolAllocPhys 33 - poolAllocPhys 32)
      (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 - poolAllocSlots6400 32)
    have hp4 :
        (32#64 : BitVec 64).toNat = 32 ∧ 1 ≤ 32 ∧ 32 ≤ 2 ^ 30 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 32 ∧
        poolAllocPhys 32 ≤ remPhys - poolAllocPhys 33 - poolAllocPhys 33 - poolAllocPhys 32 ∧
        poolAllocSlots6400 32 ≤ remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 - poolAllocSlots6400 32 :=
      ⟨by decide, by decide, by decide, by decide, by decide, by omega, by omega⟩
    sym_call halloc4
    sym_open_inv as ⟨hpriv2_ne, _, _, hpriv2_bnd⟩
    obtain ⟨priv2Ptr, hpriv2_eq⟩ := exists_eq_of_ne hpriv2_ne
    rw [hpriv2_eq] at hpriv2_ne hpriv2_bnd ⊢
    sym_branch hoom4
    · exfalso; simp [hpriv2_ne] at hoom4
    · sym_steps
      have hmc2 := memcpy_in_rt (onExit := onExit) .full sk.bytes.toList hplP hrt
      have hmc2_pure :
          sk.bytes.toList.length = (32#64 : BitVec 64).toNat ∧
          priv2Ptr.toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
          priv1Ptr.toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
        ⟨by simp [hsk_len], by simpa using hpriv2_bnd, by omega⟩
      sym_call hmc2
      -- 5. Dealloc `priv1Ptr` (`priv1Cap`) and `pub1Ptr` (`33` B).
      sym_steps
      have hcap_ne64 : BitVec.ofNat 64 priv1Cap ≠ 0#64 := by
        intro h
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
        exact hpriv1_cap_pos ht
      sym_branch hcbz_cap
      · exfalso; exact hcap_ne64 (beq_iff_eq.mp hcbz_cap)
      · sym_steps
        refine reaches_demote_at priv1Ptr 32 (by sep_perm) hsk_len ?_
        have hmerge_priv1 :
            (ptsToUninit priv1Ptr 32 ∗ ptsToUninit (priv1Ptr + 32#64) (priv1Cap - 32)) =
              ptsToUninit priv1Ptr priv1Cap := by
          rw [← ptsToUninit_add (addr := priv1Ptr) (m := 32) (n := priv1Cap - 32) (by omega),
              show 32 + (priv1Cap - 32) = priv1Cap by omega]
        sep_rw [Entails.of_eq hmerge_priv1]
        have hfree1 := rust_dealloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps
          auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm priv1Ptr priv1Cap
          gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 33 - poolAllocPhys 33 - poolAllocPhys 32 - poolAllocPhys 32)
          (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 - poolAllocSlots6400 32 - poolAllocSlots6400 32)
        sym_call hfree1
        sym_steps
        refine reaches_demote_at pub1Ptr 33 (by sep_perm) hpk_ser_len ?_
        have hfree2 := rust_dealloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps
          auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm pub1Ptr 33
          gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 33 - poolAllocPhys 33 - poolAllocPhys 32 - poolAllocPhys 32)
          (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 - poolAllocSlots6400 32 - poolAllocSlots6400 32)
        sym_call hfree2
        -- 6. Compute `encoded_len = 69` and allocate output buffer (`69` B, tight `(384, 375)`).
        sym_steps; sym_call hshim; sym_steps
        have halloc5 := rust_alloc_deserHeap0_69_sym_ok (onExit := onExit)
          hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm
          gid0 ma0 m0 paFloor saFloor 69
          (remPhys - poolAllocPhys 33 - poolAllocPhys 33 - poolAllocPhys 32 - poolAllocPhys 32)
          (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 - poolAllocSlots6400 32 - poolAllocSlots6400 32)
        have hp5 :
            (69#64 : BitVec 64).toNat = 69 ∧ (69 : Nat) = 69 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 69 ∧
            384 ≤ remPhys - poolAllocPhys 33 - poolAllocPhys 33 - poolAllocPhys 32 - poolAllocPhys 32 ∧
            375 ≤ remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 - poolAllocSlots6400 32 - poolAllocSlots6400 32 :=
          ⟨by decide, rfl, by decide, by decide, by omega, by omega⟩
        sym_call halloc5
        sym_open_inv as ⟨hout_ne, _, _, hout_bnd⟩
        obtain ⟨outBufPtr, hout_ptr_eq⟩ := exists_eq_of_ne hout_ne
        rw [hout_ptr_eq] at hout_ne hout_bnd ⊢
        have hout_bnd : outBufPtr.toNat + 69 ≤ 2 ^ 64 := by omega
        sym_branch hoom5
        · exfalso; simp [hout_ne] at hoom5
        · -- Demote old `[sp+8..sp+24)` to write `[69, outBuf]` via `stp`; `[sp+24]` stays `ptsToU64`.
          refine reaches_demote_u64_at (rb.sp - 112#64 + 8#64) (BitVec.ofNat 64 priv1Cap) (by sep_perm) ?_
          refine reaches_demote_u64_at (rb.sp - 112#64 + 16#64) priv1Ptr (by sep_perm) ?_
          have hsp8_16 :
              (ptsToUninit (rb.sp - 112#64 + 8#64) 8 ∗ ptsToUninit (rb.sp - 112#64 + 16#64) 8) =
                ptsToUninit (rb.sp - 112#64 + 8#64) 16 := by
            rw [ptsToUninit_add (addr := rb.sp - 112#64 + 8#64) (m := 8) (n := 8) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_rw [Entails.of_eq hsp8_16]
          rw [ptsToUninit_add (addr := outBufPtr) (m := 1) (n := 68) (by decide)]
          sym_steps
          have hsp8_split :
              ptsTo (rb.sp - 112#64 + 8#64) .full (leBytes64 69#64 ++ leBytes64 outBufPtr) =
                (ptsToU64 (rb.sp - 112#64 + 8#64) .full 69#64 ∗
                 ptsToU64 (rb.sp - 112#64 + 16#64) .full outBufPtr) := by
            rw [ptsTo_append (by simp)]
            simp only [len_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]; rfl
          sep_rw [Entails.of_eq hsp8_split]
          -- 7. Encode Field 1 (`0x0a`, `varint 33`, `pub33`).
          have h0a : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)) = 0x0a#8 := rfl
          rw [h0a]
          have hvec1 :
              (ptsToU64 (rb.sp - 112#64 + 8#64) .full 69#64 ∗
               ptsToU64 (rb.sp - 112#64 + 16#64) .full outBufPtr ∗
               ptsToU64 (rb.sp - 112#64 + 24#64) .full 1#64 ∗
               ptsTo outBufPtr .full [0x0a#8] ∗
               ptsToUninit (outBufPtr + 1#64) 68) ⊢
              VecU8CapOwn (rb.sp - 112#64 + 8#64) outBufPtr 69 [0x0a#8] := by
            unfold VecU8CapOwn
            refine pure_sepConj_intro_left ⟨hsp8_24, by decide, by decide, by decide, hout_ne, hout_bnd⟩ ?_
            simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
          sep_rw [hvec1]
          have hvar1_pure : [0x0a#8].length + (encodeVarint 33#64).length ≤ 69 := by decide
          have hvar1 := prost_encode_varint_cap_atom_ok (onExit := onExit)
            33#64 (rb.sp - 112#64 + 8#64) outBufPtr 69 [0x0a#8] hcodecs
          sym_call hvar1
          set acc1a := [0x0a#8] ++ encodeVarint 33#64
          have hacc1a_len : acc1a.length = 2 := by decide
          sep_rw [vecU8CapOwn_open_copy (rb.sp - 112#64 + 8#64) outBufPtr 69 33 acc1a (by omega)]
          sym_open_inv as ⟨_, _, _, _⟩
          rw [hacc1a_len]
          sym_steps
          have hmc3 := memcpy_in_rt (onExit := onExit) .full ik.publicKey.serialize hplP hrt
          have hmc3_pure :
              ik.publicKey.serialize.length = (33#64 : BitVec 64).toNat ∧
              (outBufPtr + 2#64).toNat + (33#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
              pub2Ptr.toNat + (33#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
            ⟨by simp [hpk_ser_len], by bv_omega, by simpa using hpub2_bnd⟩
          sym_call hmc3
          sym_steps
          -- 8. `sym_steps` already wrote Field 2 tag `0x12` and bumped len to `36`; pack `VecU8CapOwn`.
          have h12 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 18#64)) = 0x12#8 := rfl
          rw [h12]
          set acc1 := acc1a ++ ik.publicKey.serialize
          have hacc1_len : acc1.length = 35 := by simp [acc1, hacc1a_len, hpk_ser_len]
          have hvec2 :
              (ptsToU64 (rb.sp - 112#64 + 8#64) .full (BitVec.ofNat 64 69) ∗
               ptsToU64 (rb.sp - 112#64 + 8#64 + 8#64) .full outBufPtr ∗
               ptsToU64 (rb.sp - 112#64 + 8#64 + 16#64) .full 36#64 ∗
               ptsTo outBufPtr .full acc1a ∗
               ptsTo (outBufPtr + 2#64) .full ik.publicKey.serialize ∗
               ptsTo (outBufPtr + 35#64) .full [0x12#8] ∗
               ptsToUninit (outBufPtr + 35#64 + 1#64) 33) ⊢
              VecU8CapOwn (rb.sp - 112#64 + 8#64) outBufPtr 69 (acc1 ++ [0x12#8]) := by
            unfold VecU8CapOwn
            have hlen36 : (acc1 ++ [0x12#8]).length = 36 := by simp [hacc1_len]
            have hjoin1 :
                (ptsTo outBufPtr .full acc1a ∗ ptsTo (outBufPtr + 2#64) .full ik.publicKey.serialize) =
                  ptsTo outBufPtr .full acc1 := by
              have h := ptsTo_append (addr := outBufPtr) (dq := .full) (bs1 := acc1a)
                (bs2 := ik.publicKey.serialize)
                (by have : (acc1a ++ ik.publicKey.serialize).length = 35 := hacc1_len; omega)
              rw [hacc1a_len] at h; exact h.symm
            have hjoin2 :
                (ptsTo outBufPtr .full acc1 ∗ ptsTo (outBufPtr + 35#64) .full [0x12#8]) =
                  ptsTo outBufPtr .full (acc1 ++ [0x12#8]) := by
              have h := ptsTo_append (addr := outBufPtr) (dq := .full) (bs1 := acc1)
                (bs2 := [0x12#8])
                (by rw [hacc1_len, List.length_singleton]; omega)
              rw [hacc1_len] at h; exact h.symm
            have h36 : outBufPtr + 35#64 + 1#64 = outBufPtr + BitVec.ofNat 64 36 := by bv_omega
            refine pure_sepConj_intro_left ⟨hsp8_24, by omega, by decide, by decide, hout_ne, hout_bnd⟩ ?_
            rw [hlen36, ← hjoin2, ← hjoin1, ← h36]
            sep_perm
          sep_rw [hvec2]
          have hvar2_pure : acc1.length + 1 + (encodeVarint 32#64).length ≤ 69 := by
            have hvl : (encodeVarint 32#64).length = 1 := by decide
            omega
          have hvar2 := prost_encode_varint_cap_atom_ok (onExit := onExit)
            32#64 (rb.sp - 112#64 + 8#64) outBufPtr 69 (acc1 ++ [0x12#8]) hcodecs
          sym_call hvar2
          set acc2a := (acc1 ++ [0x12#8]) ++ encodeVarint 32#64
          have hacc2a_len : acc2a.length = 37 := by
            have hvl : (encodeVarint 32#64).length = 1 := by decide
            simp [acc2a, hacc1_len, hvl]
          sep_rw [vecU8CapOwn_open_copy (rb.sp - 112#64 + 8#64) outBufPtr 69 32 acc2a (by omega)]
          sym_open_inv as ⟨_, _, _, _⟩
          rw [hacc2a_len]
          sym_steps
          have hmc4 := memcpy_in_rt (onExit := onExit) .full sk.bytes.toList hplP hrt
          have hmc4_pure :
              sk.bytes.toList.length = (32#64 : BitVec 64).toNat ∧
              (outBufPtr + 37#64).toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
              priv2Ptr.toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
            ⟨by simp [hsk_len], by bv_omega, by simpa using hpriv2_bnd⟩
          sym_call hmc4
          -- 9. `ldp x24, x23, [sp+8]`, `cap == len == 69` skips shrink; free `pub2` and `priv2`.
          have hsp8_merge :
              (ptsToU64 (rb.sp - 112#64 + 8#64) .full (BitVec.ofNat 64 69) ∗
               ptsToU64 ((rb.sp - 112#64 + 8#64) + 8#64) .full outBufPtr) =
                ptsTo (rb.sp - 112#64 + 8#64) .full (leBytes64 69#64 ++ leBytes64 outBufPtr) := by
            unfold ptsToU64
            rw [ptsTo_append (by simp), len_leBytes64]
          sep_rw [Entails.of_eq hsp8_merge]
          set outBytes := acc2a ++ sk.bytes.toList
          have hout_eq : outBytes =
              IdentityKeyPairStructure.encode ⟨ik.publicKey.serialize, sk.bytes.toList⟩ := by
            rw [idKpEncode_eq]
          have hout_len : outBytes.length = 69 := by
            simp [outBytes, hacc2a_len, hsk_len]
          have hout_merge :
              (ptsTo outBufPtr .full acc2a ∗ ptsTo (outBufPtr + 37#64) .full sk.bytes.toList) =
                ptsTo outBufPtr .full outBytes := by
            have h := ptsTo_append (addr := outBufPtr) (dq := .full) (bs1 := acc2a)
              (bs2 := sk.bytes.toList)
              (by have : (acc2a ++ sk.bytes.toList).length = 69 := hout_len; omega)
            rw [hacc2a_len] at h; exact h.symm
          sep_rw [Entails.of_eq hout_merge]
          rw [show (69 - (37 + 32) : Nat) = 0 from rfl, ptsToUninit_zero]
          sym_steps
          refine reaches_demote_at pub2Ptr 33 (by sep_perm) hpk_ser_len ?_
          have hfree3 := rust_dealloc_deserHeap0_sym_ok (onExit := onExit)
            hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm
            pub2Ptr 33 gid0 ma0 m0 paFloor saFloor
            (remPhys - poolAllocPhys 33 - poolAllocPhys 33 - poolAllocPhys 32 - poolAllocPhys 32 - 384)
            (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 - poolAllocSlots6400 32 - poolAllocSlots6400 32 - 375)
          sym_call hfree3
          sym_steps
          refine reaches_demote_at priv2Ptr 32 (by sep_perm) hsk_len ?_
          have hfree4 := rust_dealloc_deserHeap0_sym_ok (onExit := onExit)
            hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm
            priv2Ptr 32 gid0 ma0 m0 paFloor saFloor
            (remPhys - poolAllocPhys 33 - poolAllocPhys 33 - poolAllocPhys 32 - poolAllocPhys 32 - 384)
            (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 - poolAllocSlots6400 32 - poolAllocSlots6400 32 - 375)
          sym_call hfree4
          have hlen16 : (leBytes64 69#64 ++ leBytes64 outBufPtr).length = 16 := by simp
          refine reaches_demote_at (rb.sp - 112#64 + 8#64) 16 (by sep_perm) hlen16 ?_
          refine reaches_demote_u64_at ((rb.sp - 112#64 + 8#64) + 16#64) 69#64 (by sep_perm) ?_
          have hsp8_24_uninit :
              (ptsToUninit (rb.sp - 112#64 + 8#64) 16 ∗
               ptsToUninit ((rb.sp - 112#64 + 8#64) + 16#64) 8) =
                ptsToUninit (rb.sp - 112#64 + 8#64) 24 := by
            rw [← ptsToUninit_add (addr := rb.sp - 112#64 + 8#64) (m := 16) (n := 8) (by decide)]
          sep_rw [Entails.of_eq hsp8_24_uninit]
          sym_steps
          stack_frame join (rb.sp - 112#64); sym_stack_free
          have hheap_wk := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
            (paFloor := paFloor) (saFloor := saFloor)
            (show remPhys - ID_KP_SER_POOL_PHYS ≤
              remPhys - poolAllocPhys 33 - poolAllocPhys 33 - poolAllocPhys 32 - poolAllocPhys 32 - 384 by omega)
            (show remSlots6400 - ID_KP_SER_POOL_SLOTS6400 ≤
              remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 - poolAllocSlots6400 32 - poolAllocSlots6400 32 - 375 by omega)
          sep_rw [hheap_wk]
          rw [← hout_eq, hout_len]
          simp only [show ¬(69 = 0) by decide, ↓reduceIte]
          sym_ret

/-- Pooled `IdentityKeyPair::serialize` atom contract on `DeserHeap0` (`C03`). -/
theorem identity_key_pair_serialize_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxP : ctx ⊢ ProtocolCarvedCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (ik : IdentityKey) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairSerializeAtom.id) ctx
      (identityKeyPairSerializeDeserSpec γ pl selfPtr dqSelf ik sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  identity_key_pair_serialize_deser_of_codecsCore_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hplP hplK (Entails.trans hctxP ProtocolCarvedCtx.toCore)
    (Entails.trans (Entails.trans hctxP ProtocolCarvedCtx.toCodecs)
      LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.protocolCodecsCtx_to_coreNoTryFrom)
    hctxK hrt hm selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Symbol-addressed `IdentityKeyPair::serialize` contract on `DeserHeap0` (`0-sorry` wrapper
taking `ProtocolCoreCtx` and `ProtocolCodecsCoreNoTryFromCtx` directly). -/
theorem identity_key_pair_serialize_deser_of_codecsCore_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.ProtocolCodecsCoreNoTryFromCtx pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (ik : IdentityKey) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr identityKeyPairSerializeSym) ctx
      (identityKeyPairSerializeDeserSpec γ pl selfPtr dqSelf ik sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_id_kp_serialize]
  exact identity_key_pair_serialize_deser_of_codecsCore_atom_ok hplM muslDeps auxvPtr pairs randPtr
    rand16 secureByte γ hplR hplP hplK hcore hcodecs hctxK hrt hm selfPtr dqSelf ik sk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Symbol-addressed `IdentityKeyPair::serialize` contract on `DeserHeap0` (`0-sorry` wrapper). -/
theorem identity_key_pair_serialize_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxP : ctx ⊢ ProtocolCarvedCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (ik : IdentityKey) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr identityKeyPairSerializeSym) ctx
      (identityKeyPairSerializeDeserSpec γ pl selfPtr dqSelf ik sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_id_kp_serialize]
  exact identity_key_pair_serialize_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hplP hplK hctxP hctxK hrt hm selfPtr dqSelf ik sk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

end LibsignalBinary.Proofs.Protocol.KeygenIdentitySer

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit5 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.MainRunInit3

/-!
# `libsignal_cli::run` `Call::Init` `PreKeyBundleOwn` Half-Borrow & Stage C Part 1 (`Cli.MainRun1a`)

Proves `PreKeyBundleOwn` fractional half-borrowing (`PreKeyBundleHalfWitness`) and Stage C Part 1
(`+0x2744..+0x28f0`: buffer deallocations + `PreKeyBundleOwn` stack assembly) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRun1a

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent CalleeSavedPreserved Dfrac Qp Entails Reaches MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add fdCredit fsEntries sepExists_intro emp_sepConj sepConj_mono sepConj_mono_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt IdentityKeyAt)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PreKeyBundleOwn CliAddressOwn DirOwn StoresState StoresOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement cliRunAtom)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers)
open LibsignalBinary.Proofs.Cli.MainRunDefs (VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (ptsTo_half_split ptsTo_half_merge_agree VecHalfWitness rustVecU8_borrow_half reaches_vec_unborrow_raw BoxSliceHalfWitness rustBoxSlice_borrow_half reaches_boxSlice_unborrow_raw CliAddrHalfWitness cliAddr_borrow_half StoresRest5 storesOwn_split3)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (reaches_mat_uninit ptsToU64_pair_eq readSlice_leBytes64_pair)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (sp_off_props reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 liftRunSymOk)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsTo_32_to_4u64 le128_w128_le128)
open LibsignalBinary.Proofs.Cli.MainRunInit3 (w64_pair_0 w64_pair_8)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (cliRunSub2740Atom tr8_ze64_b8 tr16_ze64_h16 tr32_ze64_w32 tr8_ze64_ze32_b8 sw1_recombine ptsTo7_lo ptsTo7_hi reaches_prep_overlap7_fwd reaches_prep_overlap7_rev ptsTo_pk32_split InitGapRest StageCPre)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
attribute [local irreducible] CliHwStorageInv

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 readSlice_leBytes64_pair le128_w128_le128 w64_pair_0 w64_pair_8 tr8_ze64_b8 tr16_ze64_h16 tr32_ze64_w32 tr8_ze64_ze32_b8

/-! ## 1. `PreKeyBundleOwn` Fractional `Qp.half` Borrow & Raw Unborrow -/

@[expose] def PreKeyBundleHalfWitness (block : BitVec 64 → Nat → SepProp)
    (ptr spkSigPtr kpkSigPtr kpkBoxPtr : BitVec 64) (b : PreKeyBundleData)
    (opkIdWord : BitVec 32) (opkPkBytes padSpk4 padKpk4 padEnd2 : List (BitVec 8)) : SepProp :=
  ⌜opkPkBytes.length = 32 ∧ padSpk4.length = 4 ∧ padKpk4.length = 4 ∧ padEnd2.length = 2⌝ ∗
  VecHalfWitness block ptr 64 spkSigPtr b.signedPreKeySig ∗
  ptsTo (ptr + 0x18#64) (.own Qp.half) b.signedPreKeyPublic.bytes.toList ∗
  ptsTo (ptr + 0x38#64) (.own Qp.half) (leBytes32 b.signedPreKeyId) ∗
  ptsTo (ptr + 0x3c#64) (.own Qp.half) padSpk4 ∗
  VecHalfWitness block (ptr + 0x40#64) 64 kpkSigPtr b.kyberPreKeySig ∗
  BoxSliceHalfWitness block (ptr + 0x58#64) kpkBoxPtr b.kyberPreKeyPublicRaw ∗
  ptsTo (ptr + 0x68#64) (.own Qp.half) (leBytes32 b.kyberPreKeyId) ∗
  ptsTo (ptr + 0x6c#64) (.own Qp.half) padKpk4 ∗
  ptsTo (ptr + 0x70#64) (.own Qp.half) (leBytes32 (if b.preKeyId.isSome then 1#32 else 0#32)) ∗
  ptsTo (ptr + 0x74#64) (.own Qp.half) (leBytes32 opkIdWord) ∗
  ptsTo (ptr + 0x78#64) (.own Qp.half) b.identityKey.publicKey.bytes.toList ∗
  ptsTo (ptr + 0x98#64) (.own Qp.half) (leBytes32 b.registrationId) ∗
  ptsTo (ptr + 0x9c#64) (.own Qp.half) [if b.preKeyPublic.isSome then 1#8 else 0#8] ∗
  ptsTo (ptr + 0x9d#64) (.own Qp.half) opkPkBytes ∗
  ptsTo (ptr + 0xbd#64) (.own Qp.half) [b.deviceId] ∗
  ptsTo (ptr + 0xbe#64) (.own Qp.half) padEnd2

theorem preKeyBundle_borrow_half (block : BitVec 64 → Nat → SepProp)
    {ptr spkSigPtr kpkSigPtr kpkBoxPtr : BitVec 64} {b : PreKeyBundleData}
    {opkIdWord : BitVec 32} {opkPkBytes padSpk4 padKpk4 padEnd2 : List (BitVec 8)}
    (hbnd : ptr.toNat + 192 ≤ 2 ^ 64)
    (hspk64 : b.signedPreKeySig.length = 64) (hkpk64 : b.kyberPreKeySig.length = 64) (hkraw : b.kyberPreKeyPublicRaw.length = 1568)
    (hspk_ne : spkSigPtr ≠ 0#64) (hspk_b : spkSigPtr.toNat + 64 ≤ 2 ^ 64)
    (hkpk_ne : kpkSigPtr ≠ 0#64) (hkpk_b : kpkSigPtr.toNat + 64 ≤ 2 ^ 64)
    (hkbox_ne : kpkBoxPtr ≠ 0#64) (hkbox_b : kpkBoxPtr.toNat + b.kyberPreKeyPublicRaw.length ≤ 2 ^ 64)
    (hopk32 : opkPkBytes.length = 32) (hps4 : padSpk4.length = 4) (hpk4 : padKpk4.length = 4) (hpe2 : padEnd2.length = 2)
    (hid_eq : ∀ id, b.preKeyId = some id → opkIdWord = id)
    (hpk_eq : ∀ pk, b.preKeyPublic = some pk → opkPkBytes = pk.bytes.toList) :
    (ptsToU64 ptr .full 64#64 ∗ ptsToU64 (ptr + 8#64) .full spkSigPtr ∗ ptsToU64 (ptr + 16#64) .full 64#64 ∗
      ptsTo spkSigPtr .full b.signedPreKeySig ∗ VecU8Tail block 64 spkSigPtr .full b.signedPreKeySig ∗
      ptsTo (ptr + 0x18#64) .full b.signedPreKeyPublic.bytes.toList ∗
      ptsToU32 (ptr + 0x38#64) .full b.signedPreKeyId ∗ ptsTo (ptr + 0x3c#64) .full padSpk4 ∗
      ptsToU64 (ptr + 0x40#64) .full 64#64 ∗ ptsToU64 (ptr + 0x48#64) .full kpkSigPtr ∗ ptsToU64 (ptr + 0x50#64) .full 64#64 ∗
      ptsTo kpkSigPtr .full b.kyberPreKeySig ∗ VecU8Tail block 64 kpkSigPtr .full b.kyberPreKeySig ∗
      ptsToU64 (ptr + 0x58#64) .full kpkBoxPtr ∗ ptsToU64 (ptr + 0x60#64) .full (BitVec.ofNat 64 b.kyberPreKeyPublicRaw.length) ∗
      ptsTo kpkBoxPtr .full b.kyberPreKeyPublicRaw ∗ block kpkBoxPtr b.kyberPreKeyPublicRaw.length ∗
      ptsToU32 (ptr + 0x68#64) .full b.kyberPreKeyId ∗ ptsTo (ptr + 0x6c#64) .full padKpk4 ∗
      ptsToU32 (ptr + 0x70#64) .full (if b.preKeyId.isSome then 1#32 else 0#32) ∗ ptsToU32 (ptr + 0x74#64) .full opkIdWord ∗
      ptsTo (ptr + 0x78#64) .full b.identityKey.publicKey.bytes.toList ∗
      ptsToU32 (ptr + 0x98#64) .full b.registrationId ∗
      ptsToU8 (ptr + 0x9c#64) .full (if b.preKeyPublic.isSome then 1#8 else 0#8) ∗ ptsTo (ptr + 0x9d#64) .full opkPkBytes ∗
      ptsToU8 (ptr + 0xbd#64) .full b.deviceId ∗ ptsTo (ptr + 0xbe#64) .full padEnd2) ⊢
      PreKeyBundleOwn block ptr (.own Qp.half) b ∗
      PreKeyBundleHalfWitness block ptr spkSigPtr kpkSigPtr kpkBoxPtr b opkIdWord opkPkBytes padSpk4 padKpk4 padEnd2 := by
  have h40_b : (ptr + 0x40#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x40#64 : BitVec 64).toNat = 0x40 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h58_b : (ptr + 0x58#64).toNat + 16 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x58#64 : BitVec 64).toNat = 0x58 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h18_b : (ptr + 0x18#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 0x18 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h70_b : (ptr + 0x70#64).toNat + 8 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x70#64 : BitVec 64).toNat = 0x70 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h78_b : (ptr + 0x78#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x78#64 : BitVec 64).toNat = 0x78 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h9c_b : (ptr + 0x9c#64).toNat + 33 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x9c#64 : BitVec 64).toNat = 0x9c from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h9d_b : (ptr + 0x9d#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x9d#64 : BitVec 64).toNat = 0x9d from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hv1 := rustVecU8_borrow_half block (hdrPtr := ptr) (bufPtr := spkSigPtr) (cap := 64) (bs := b.signedPreKeySig) (by omega) (by omega) (by decide) hspk_ne hspk_b
  have hv2 := rustVecU8_borrow_half block (hdrPtr := ptr + 0x40#64) (bufPtr := kpkSigPtr) (cap := 64) (bs := b.kyberPreKeySig) h40_b (by omega) (by decide) hkpk_ne hkpk_b
  have hb3 := rustBoxSlice_borrow_half block (hdrPtr := ptr + 0x58#64) (bufPtr := kpkBoxPtr) (bs := b.kyberPreKeyPublicRaw) h58_b (by omega) hkbox_ne hkbox_b
  rw [hspk64] at hv1; rw [hkpk64] at hv2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hb3
  have hk_ne0 : b.kyberPreKeyPublicRaw.length ≠ 0 := by omega
  simp only [hk_ne0, ↓reduceIte] at hb3
  sep_rw [hv1]; sep_rw [hv2]; sep_rw [hb3]; dsimp only [ptsToU8, ptsToU32]
  rw [ptsTo_half_split (ptr + 0x18#64), ptsTo_half_split (ptr + 0x38#64), ptsTo_half_split (ptr + 0x3c#64),
      ptsTo_half_split (ptr + 0x68#64), ptsTo_half_split (ptr + 0x6c#64), ptsTo_half_split (ptr + 0x70#64),
      ptsTo_half_split (ptr + 0x74#64), ptsTo_half_split (ptr + 0x78#64), ptsTo_half_split (ptr + 0x98#64),
      ptsTo_half_split (ptr + 0x9c#64), ptsTo_half_split (ptr + 0x9d#64), ptsTo_half_split (ptr + 0xbd#64),
      ptsTo_half_split (ptr + 0xbe#64)]
  have hopt_id : (ptsTo (ptr + 0x70#64) (.own Qp.half) (leBytes32 (if b.preKeyId.isSome then 1#32 else 0#32)) ∗
      ptsTo (ptr + 0x74#64) (.own Qp.half) (leBytes32 opkIdWord)) ⊢ OptPreKeyIdAt (ptr + 0x70#64) (.own Qp.half) b.preKeyId := by
    cases hid : b.preKeyId with
    | none =>
      dsimp only [OptPreKeyIdAt, Option.isSome, Bool.false_eq_true, ↓reduceIte, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ (leBytes32 opkIdWord))
      exact pure_sepConj_intro_left ⟨h70_b, by simp⟩ (by sep_cancel)
    | some id =>
      rw [hid_eq id hid]; dsimp only [OptPreKeyIdAt, Option.isSome, ↓reduceIte, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left h70_b (by sep_cancel)
  have hopt_pk : (ptsTo (ptr + 0x9c#64) (.own Qp.half) [if b.preKeyPublic.isSome then 1#8 else 0#8] ∗
      ptsTo (ptr + 0x9d#64) (.own Qp.half) opkPkBytes) ⊢ OptPublicKeyAt (ptr + 0x9c#64) (.own Qp.half) b.preKeyPublic := by
    cases hpk : b.preKeyPublic with
    | none =>
      dsimp only [OptPublicKeyAt, Option.isSome, Bool.false_eq_true, ↓reduceIte, ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ opkPkBytes)
      exact pure_sepConj_intro_left ⟨h9c_b, hopk32⟩ (by sep_cancel)
    | some pk =>
      rw [hpk_eq pk hpk]; dsimp only [OptPublicKeyAt, PublicKeyAt, Option.isSome, ↓reduceIte, ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left h9c_b (sepConj_mono Entails.rfl (pure_sepConj_intro_left h9d_b Entails.rfl))
  have hspk_at : ptsTo (ptr + 0x18#64) (.own Qp.half) b.signedPreKeyPublic.bytes.toList ⊢ PublicKeyAt (ptr + 0x18#64) (.own Qp.half) b.signedPreKeyPublic :=
    pure_sepConj_intro_left h18_b Entails.rfl
  have hik_at : ptsTo (ptr + 0x78#64) (.own Qp.half) b.identityKey.publicKey.bytes.toList ⊢ IdentityKeyAt (ptr + 0x78#64) (.own Qp.half) b.identityKey :=
    pure_sepConj_intro_left h78_b Entails.rfl
  unfold PreKeyBundleOwn PreKeyBundleHalfWitness; dsimp only [ptsToU8, ptsToU32]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padSpk4))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padKpk4))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padEnd2))
  sep_rw [hopt_id]; sep_rw [hopt_pk]; sep_rw [hspk_at]; sep_rw [hik_at]
  refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ⟨hbnd, hps4, hpk4, hpe2⟩ Entails.rfl)
    (pure_sepConj_intro_left ⟨hopk32, hps4, hpk4, hpe2⟩ Entails.rfl))
  sep_perm

private theorem reaches_half_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (n : Nat) (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = n) (h2 : bs2.length = n)
    (hperm : P ⊢ (ptsTo p (.own Qp.half) bs1 ∗ ptsTo p (.own Qp.half) bs2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  sep_rw [ptsTo_half_merge_agree (addr := p) (bs1 := bs1) (bs2 := bs2) (by omega)]
  refine Reaches.assert_pure (φ := bs1 = bs2) (by sep_cancel) fun _ => ?_
  exact reaches_forget_ptsTo p n (by sep_frame; exact Entails.rfl) h2 (Reaches.mono_pre (by sep_cancel) hk)

theorem reaches_preKeyBundle_unborrow_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr spkSigPtr kpkSigPtr kpkBoxPtr : BitVec 64) (b : PreKeyBundleData)
    (opkIdWord : BitVec 32) (opkPkBytes padSpk4 padKpk4 padEnd2 : List (BitVec 8))
    (hperm : P ⊢ (PreKeyBundleOwn block ptr (.own Qp.half) b ∗
      PreKeyBundleHalfWitness block ptr spkSigPtr kpkSigPtr kpkBoxPtr b opkIdWord opkPkBytes padSpk4 padKpk4 padEnd2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 192 ∗ RawHeapBuf block 64 spkSigPtr ∗ RawHeapBuf block 64 kpkSigPtr ∗
      RawHeapBuf block b.kyberPreKeyPublicRaw.length kpkBoxPtr ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  unfold PreKeyBundleOwn PreKeyBundleHalfWitness
  sym_open_inv as ⟨padSpk4', padKpk4', padEnd2', _, hps4', hpk4', hpe2'⟩
  refine Reaches.assert_pure (φ := opkPkBytes.length = 32 ∧ padSpk4.length = 4 ∧ padKpk4.length = 4 ∧ padEnd2.length = 2) (by sep_cancel) ?_
  rintro ⟨hopk32, hps4, hpk4, hpe2⟩
  dsimp only [PublicKeyAt, IdentityKeyAt, ptsToU8, ptsToU32]
  refine reaches_vec_unborrow_raw block ptr 64 spkSigPtr b.signedPreKeySig (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_unborrow_raw block (ptr + 0x40#64) 64 kpkSigPtr b.kyberPreKeySig (by sep_frame; exact Entails.rfl) ?_
  refine reaches_boxSlice_unborrow_raw block (ptr + 0x58#64) kpkBoxPtr b.kyberPreKeyPublicRaw (by sep_frame; exact Entails.rfl) ?_
  refine reaches_half_uninit (ptr + 0x18#64) 32 b.signedPreKeyPublic.bytes.toList b.signedPreKeyPublic.bytes.toList b.signedPreKeyPublic.bytes.2 b.signedPreKeyPublic.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_half_uninit (ptr + 0x38#64) 4 (leBytes32 b.signedPreKeyId) (leBytes32 b.signedPreKeyId) (by simp [leBytes32]) (by simp [leBytes32]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_half_uninit (ptr + 0x3c#64) 4 padSpk4' padSpk4 hps4' hps4 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_half_uninit (ptr + 0x68#64) 4 (leBytes32 b.kyberPreKeyId) (leBytes32 b.kyberPreKeyId) (by simp [leBytes32]) (by simp [leBytes32]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_half_uninit (ptr + 0x6c#64) 4 padKpk4' padKpk4 hpk4' hpk4 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_half_uninit (ptr + 0x78#64) 32 b.identityKey.publicKey.bytes.toList b.identityKey.publicKey.bytes.toList b.identityKey.publicKey.bytes.2 b.identityKey.publicKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_half_uninit (ptr + 0x98#64) 4 (leBytes32 b.registrationId) (leBytes32 b.registrationId) (by simp [leBytes32]) (by simp [leBytes32]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_half_uninit (ptr + 0xbd#64) 1 [b.deviceId] [b.deviceId] rfl rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_half_uninit (ptr + 0xbe#64) 2 padEnd2' padEnd2 hpe2' hpe2 (by sep_frame; exact Entails.rfl) ?_
  have h_id_u : ∀ Q, Reaches onExit pc (ptsToUninit (ptr + 0x70#64) 8 ∗ Q) post →
      Reaches onExit pc (OptPreKeyIdAt (ptr + 0x70#64) (.own Qp.half) b.preKeyId ∗
        ptsTo (ptr + 0x70#64) (.own Qp.half) (leBytes32 (if b.preKeyId.isSome then 1#32 else 0#32)) ∗
        ptsTo (ptr + 0x74#64) (.own Qp.half) (leBytes32 opkIdWord) ∗ Q) post := by
    intro Q hkQ; cases b.preKeyId with
    | none =>
      dsimp only [OptPreKeyIdAt, Option.isSome, Bool.false_eq_true, ↓reduceIte, ptsToU32]; sym_open_inv as ⟨tail4, _, ht4⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_half_uninit (ptr + 0x70#64) 4 (leBytes32 0#32) (leBytes32 0#32) (by simp [leBytes32]) (by simp [leBytes32]) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_half_uninit (ptr + 0x74#64) 4 tail4 (leBytes32 opkIdWord) ht4 (by simp [leBytes32]) (by sep_frame; exact Entails.rfl) ?_
      exact reaches_merge_uninit (ptr + 0x70#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel) hkQ)
    | some id =>
      dsimp only [OptPreKeyIdAt, Option.isSome, ↓reduceIte, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_half_uninit (ptr + 0x70#64) 4 (leBytes32 1#32) (leBytes32 1#32) (by simp [leBytes32]) (by simp [leBytes32]) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_half_uninit (ptr + 0x74#64) 4 (leBytes32 id) (leBytes32 opkIdWord) (by simp [leBytes32]) (by simp [leBytes32]) (by sep_frame; exact Entails.rfl) ?_
      exact reaches_merge_uninit (ptr + 0x70#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel) hkQ)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (h_id_u _ ?_)
  have h_pk_u : ∀ Q, Reaches onExit pc (ptsToUninit (ptr + 0x9c#64) 33 ∗ Q) post →
      Reaches onExit pc (OptPublicKeyAt (ptr + 0x9c#64) (.own Qp.half) b.preKeyPublic ∗
        ptsTo (ptr + 0x9c#64) (.own Qp.half) [if b.preKeyPublic.isSome then 1#8 else 0#8] ∗
        ptsTo (ptr + 0x9d#64) (.own Qp.half) opkPkBytes ∗ Q) post := by
    intro Q hkQ; cases b.preKeyPublic with
    | none =>
      dsimp only [OptPublicKeyAt, Option.isSome, Bool.false_eq_true, ↓reduceIte, ptsToU8]; sym_open_inv as ⟨tail32, _, ht32⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_half_uninit (ptr + 0x9c#64) 1 [0#8] [0#8] rfl rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_half_uninit (ptr + 0x9d#64) 32 tail32 opkPkBytes ht32 hopk32 (by sep_frame; exact Entails.rfl) ?_
      exact reaches_merge_uninit (ptr + 0x9c#64) 1 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel) hkQ)
    | some pk =>
      dsimp only [OptPublicKeyAt, PublicKeyAt, Option.isSome, ↓reduceIte, ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_half_uninit (ptr + 0x9c#64) 1 [1#8] [1#8] rfl rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_half_uninit (ptr + 0x9d#64) 32 pk.bytes.toList opkPkBytes pk.bytes.2 hopk32 (by sep_frame; exact Entails.rfl) ?_
      exact reaches_merge_uninit (ptr + 0x9c#64) 1 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel) hkQ)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (h_pk_u _ ?_)
  refine reaches_merge_uninit ptr 24 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 56 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 60 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 64 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 88 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 104 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 108 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 112 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 120 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 152 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 156 33 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 189 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 190 2 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]; exact Reaches.mono_pre (by sep_cancel) hk

/-! ## 2. Stage C Part 1 (`+0x2744..+0x28f0`): Deallocations & `PreKeyBundleOwn` Assembly -/

private theorem ptsToU32_pair_eq (p : BitVec 64) (a b : BitVec 32) :
    (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) = ptsTo p .full (leBytes32 a ++ leBytes32 b) := by
  dsimp only [ptsToU32]; rw [ptsTo_append (addr := p) (by simp)]; rfl

@[local simp] private theorem readSlice_leBytes32_pair (a b : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8 = leBytes32 a ++ leBytes32 b := by
  simp [AtomSep.Pure.readSlice, leBytes32]

@[local simp] private theorem w32_pair_0 (a b : BitVec 32) : word32OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = a := by
  have h := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := leBytes32 a ++ leBytes32 b) (off := 0) (by simp)
  simp only [List.drop_zero, List.take_append_of_le_length (by simp : 4 ≤ (leBytes32 a).length), List.take_of_length_le (by simp : (leBytes32 a).length ≤ 4)] at h
  have h2 := congrArg (fun xs => word32OfBytesLE xs 0) h
  rwa [AtomSep.Pure.word32OfBytesLE_leBytes32, AtomSep.Pure.word32OfBytesLE_leBytes32] at h2

@[local simp] private theorem w32_pair_4 (a b : BitVec 32) : word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 = b :=
  AtomSep.Pure.word32OfBytesLE_leBytes32 b

private abbrev Bundle192Carved (p : BitVec 64) : SepProp :=
  ptsToUninit p 8 ∗ ptsToUninit (p + 0x08#64) 8 ∗ ptsToUninit (p + 0x10#64) 8 ∗
  ptsToUninit (p + 0x18#64) 8 ∗ ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit (p + 0x28#64) 8 ∗ ptsToUninit (p + 0x30#64) 8 ∗
  ptsToUninit (p + 0x38#64) 4 ∗ ptsToUninit (p + 0x3c#64) 4 ∗
  ptsToUninit (p + 0x40#64) 8 ∗ ptsToUninit (p + 0x48#64) 8 ∗ ptsToUninit (p + 0x50#64) 8 ∗
  ptsToUninit (p + 0x58#64) 8 ∗ ptsToUninit (p + 0x60#64) 8 ∗
  ptsToUninit (p + 0x68#64) 4 ∗ ptsToUninit (p + 0x6c#64) 4 ∗
  ptsToUninit (p + 0x70#64) 4 ∗ ptsToUninit (p + 0x74#64) 4 ∗
  ptsToUninit (p + 0x78#64) 8 ∗ ptsToUninit (p + 0x80#64) 8 ∗ ptsToUninit (p + 0x88#64) 8 ∗ ptsToUninit (p + 0x90#64) 8 ∗
  ptsToUninit (p + 0x98#64) 4 ∗ ptsToUninit (p + 0x9c#64) 1 ∗ ptsToUninit (p + 0x9d#64) 3 ∗ ptsToUninit (p + 0xa0#64) 4 ∗
  ptsToUninit (p + 0xa4#64) 1 ∗ ptsToUninit (p + 0xa5#64) 1 ∗ ptsToUninit (p + 0xa6#64) 4 ∗ ptsToUninit (p + 0xaa#64) 2 ∗
  ptsToUninit (p + 0xac#64) 8 ∗ ptsToUninit (p + 0xb4#64) 8 ∗ ptsToUninit (p + 0xbc#64) 1 ∗
  ptsToUninit (p + 0xbd#64) 1 ∗ ptsToUninit (p + 0xbe#64) 2

private theorem carve_bundle192 (p : BitVec 64) : ptsToUninit p 192 = Bundle192Carved p := by
  dsimp only [Bundle192Carved]
  rw [ptsToUninit_add (addr := p) (m := 96) (n := 96) (by decide),
      ptsToUninit_add (addr := p) (m := 48) (n := 48) (by decide),
      ptsToUninit_add (addr := p) (m := 24) (n := 24) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := p + 24#64) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := p + 48#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := (p + 48#64) + 8#64) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := (p + 48#64) + 8#64) (m := 4) (n := 4) (by decide),
      ptsToUninit_add (addr := ((p + 48#64) + 8#64) + 8#64) (m := 24) (n := 8) (by decide),
      ptsToUninit_add (addr := ((p + 48#64) + 8#64) + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := (((p + 48#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := p + 0x60#64) (m := 8) (n := 88) (by decide),
      ptsToUninit_add (addr := (p + 0x60#64) + 8#64) (m := 16) (n := 72) (by decide),
      ptsToUninit_add (addr := (p + 0x60#64) + 8#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := (p + 0x60#64) + 8#64) (m := 4) (n := 4) (by decide),
      ptsToUninit_add (addr := ((p + 0x60#64) + 8#64) + 8#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := p + 0x78#64) (m := 32) (n := 40) (by decide),
      ptsToUninit_add (addr := p + 0x78#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := p + 0x78#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := (p + 0x78#64) + 16#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := p + 0x98#64) (m := 4) (n := 36) (by decide),
      ptsToUninit_add (addr := (p + 0x98#64) + 4#64) (m := 1) (n := 35) (by decide),
      ptsToUninit_add (addr := ((p + 0x98#64) + 4#64) + 1#64) (m := 3) (n := 32) (by decide),
      ptsToUninit_add (addr := (((p + 0x98#64) + 4#64) + 1#64) + 3#64) (m := 4) (n := 28) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := p + 0xa4#64) (m := 1) (n := 27) (by decide),
      ptsToUninit_add (addr := (p + 0xa4#64) + 1#64) (m := 1) (n := 26) (by decide),
      ptsToUninit_add (addr := ((p + 0xa4#64) + 1#64) + 1#64) (m := 4) (n := 22) (by decide),
      ptsToUninit_add (addr := (((p + 0xa4#64) + 1#64) + 1#64) + 4#64) (m := 2) (n := 20) (by decide),
      ptsToUninit_add (addr := ((((p + 0xa4#64) + 1#64) + 1#64) + 4#64) + 2#64) (m := 8) (n := 12) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := p + 0xb4#64) (m := 8) (n := 4) (by decide),
      ptsToUninit_add (addr := (p + 0xb4#64) + 8#64) (m := 1) (n := 3) (by decide),
      ptsToUninit_add (addr := ((p + 0xb4#64) + 8#64) + 1#64) (m := 1) (n := 2) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

abbrev StageCInitPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx abortEnv : SepProp) (m : MallocngIface onExit pl) (pan : Bool) (rbI : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr spkSigPtr kpkSigPtr kpkBoxPtr : BitVec 64)
    (lCap bCap : Nat) (qTail : BitVec 128) (padMe7 opkPkBytes padSpk4 padKpk4 padEnd2 : List (BitVec 8))
    (opkIdWord : BitVec 32) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName lName input tape : List (BitVec 8)) (rDev lDev : BitVec 8)
    (b : PreKeyBundleData) (st : StoresState) (pa7 sa7 remCap : Nat) : SepProp :=
  ctx ∗ CodeAtomLoaded cliRunSub2740Atom (shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740) ∗ CodeAtomLoaded cliRunAtom pl ∗
  regsOwn rbI ∗ StackBelow spF remCap ∗
  ptsToUninit (spF + 0x23b0#64) 48 ∗ ptsToU32 spF .full 0#32 ∗
  CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
  CliAddressOwn m.Block (spF + 0x320#64) (.own Qp.half) lName lDev ∗
  DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
  DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
  DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full st.sessions ∗
  PreKeyBundleOwn m.Block (spF + 0x4d0#64) (.own Qp.half) b ∗
  CoinsState pl dqTape nextPtr tape ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa7 sa7 ∗ (if pan then abortEnv else emp) ∗
  CliAddrHalfWitness m.Block (spF + 0x320#64) lCap lPtr lName lDev padMe7 ∗
  PreKeyBundleHalfWitness m.Block (spF + 0x4d0#64) spkSigPtr kpkSigPtr kpkBoxPtr b opkIdWord opkPkBytes padSpk4 padKpk4 padEnd2 ∗
  StoresRest5 pl m.Block storesPtr st ∗
  ptsToU64 (spF + 0x110#64) .full spkSigPtr ∗ ptsToUninit (spF + 0x118#64) 8 ∗ ptsToU64 (spF + 0x120#64) .full 64#64 ∗ ptsToUninit (spF + 0x128#64) 8 ∗
  ptsToUninit (spF + 0x130#64) 8 ∗ ptsToU64 (spF + 0x138#64) .full kpkSigPtr ∗
  ptsToU64 (spF + 0x140#64) .full (BitVec.ofNat 64 b.kyberPreKeyPublicRaw.length) ∗ ptsToUninit (spF + 0x148#64) 16 ∗
  ptsToU64 (spF + 0x158#64) .full 64#64 ∗ ptsToUninit (spF + 0x160#64) 24 ∗ ptsToU64 (spF + 0x178#64) .full kpkBoxPtr ∗
  ptsToUninit (spF + 0x180#64) 56 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗
  ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
  ptsToUninit (spF + 0x0e0#64) 16 ∗ ptsToUninit (spF + 0x0f0#64) 32 ∗ ptsToUninit (spF + 0x1e8#64) 8 ∗ ptsToUninit (spF + 0x1f0#64) 1 ∗
  ptsToUninit (spF + 0x1f8#64) 4 ∗ ptsToUninit (spF + 0x1fc#64) 2 ∗ ptsToUninit (spF + 0x200#64) 7 ∗ ptsToUninit (spF + 0x208#64) 24 ∗
  ptsToUninit (spF + 0x220#64) 9 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗ ptsToUninit (spF + 0x300#64) 6 ∗ ptsToUninit (spF + 0x380#64) 7 ∗
  ptsToUninit (spF + 0x3b8#64) 7 ∗ ptsToUninit (spF + 0x3d8#64) 6 ∗ ptsToUninit (spF + 0x590#64) 152 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ InitGapRest spF ∗
  RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗ CliHwStorageInv pl

private theorem reaches_sep_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ R) (hab : A ⊢ B) (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono hab Entails.rfl)) hk

set_option maxHeartbeats 400000 in
private theorem run_init_27bc_to_1b0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (pan : Bool) (rb0 rbR : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr : BitVec 64)
    (lCap bCap rCap sCap kCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName lName kpkKeyRaw input tape : List (BitVec 8)) (rDev lDev : BitVec 8)
    (b : PreKeyBundleData) (opkIdWord e0 e4 pw9 : BitVec 32) (ph13 : BitVec 16) (pq15 pq23 : BitVec 64)
    (pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pb31 : BitVec 8) (st : StoresState) (pa7 sa7 remCap : Nat)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hdev_eq : b.deviceId = rDev) (hspk64 : b.signedPreKeySig.length = 64) (hkpk64 : b.kyberPreKeySig.length = 64) (hkraw : b.kyberPreKeyPublicRaw.length = 1568)
    (hspk_ne : spkSigPtr ≠ 0#64) (hspk_bnd : spkSigPtr.toNat + 64 ≤ 2 ^ 64)
    (hkpk_ne : kpkSigPtr ≠ 0#64) (hkpk_bnd : kpkSigPtr.toNat + 64 ≤ 2 ^ 64)
    (hkbox_ne : kpkBoxPtr ≠ 0#64) (hkbox_bnd : kpkBoxPtr.toNat + b.kyberPreKeyPublicRaw.length ≤ 2 ^ 64)
    (he0 : e0.truncate 8 = pb8) (he4 : e4.truncate 8 = pb7)
    (hid_eq : ∀ id, b.preKeyId = some id → opkIdWord = id)
    (hpk_eq : ∀ pk, b.preKeyPublic = some pk → [pb0, pb1, pb2, pb3, pb4, pb5, pb6] ++ [pb7] ++ [pb8] ++ leBytes32 pw9 ++ leBytes16 ph13 ++ leBytes64 pq15 ++ leBytes64 pq23 ++ [pb31] = pk.bytes.toList)
    (hspR : rbR.sp = spF) (h19R : rbR.x19 = storesPtr) (h20R : rbR.x20 = sretPtr) (h21R : rbR.x21 = BitVec.ofNat 64 lCap)
    (h22R : rbR.x22 = word64OfBytesLE b.identityKey.publicKey.bytes.toList 16) (h23R : rbR.x23 = b.kyberPreKeyId.zeroExtend 64)
    (h24R : rbR.x24 = (BitVec.zeroExtend 64 ((word64OfBytesLE b.signedPreKeyPublic.bytes.toList 8 >>> 32).truncate 32)) <<< 32)
    (h25R : rbR.x25 = (if b.preKeyPublic.isSome then 1#64 else 0#64)) (h26R : rbR.x26 = (if b.preKeyId.isSome then 1#64 else 0#64))
    (h28R : rbR.x28 = 64#64) (hsimdR : RunSimdSaved rb0 rbR)
    (hk : ∀ (opkPkBytes padSpk4 padKpk4 padEnd2 : List (BitVec 8)) (rbI : MachineRegs),
      rbI.sp = spF → rbI.x8 = spF + 0x23b0#64 → rbI.x0 = spF + 0x2a0#64 → rbI.x1 = spF + 0x320#64 →
      rbI.x2 = storesPtr + 240#64 → rbI.x3 = pl.atomAddr sessionStoreVtAtom.id →
      rbI.x4 = storesPtr → rbI.x5 = pl.atomAddr identityStoreVtAtom.id →
      rbI.x6 = spF + 0x4d0#64 → rbI.x7 = 0#64 →
      rbI.x19 = storesPtr → rbI.x20 = sretPtr → rbI.x21 = BitVec.ofNat 64 lCap → RunSimdSaved rb0 rbI →
      Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr cliRunSub2740Atom.id + 0x1b0#64)
        (StageCInitPre ctx abortEnv m pan rbI spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr spkSigPtr kpkSigPtr kpkBoxPtr lCap bCap qTail padMe7 opkPkBytes padSpk4 padKpk4 padEnd2 opkIdWord dqIn dqFs dqTape entries rName lName input tape rDev lDev b st pa7 sa7 remCap) post) :
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr cliRunSub2740Atom.id + 0x07c#64)
      (ctx ∗ CodeAtomLoaded cliRunSub2740Atom (shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740) ∗ CodeAtomLoaded cliRunAtom pl ∗
        regsOwn rbR ∗ StackBelow spF remCap ∗ ptsToUninit spF 4 ∗
        ptsToU32 (spF + 0x0e0#64) .full e0 ∗ ptsToU32 (spF + 0x0e4#64) .full e4 ∗ ptsToU64 (spF + 0x0e8#64) .full pq15 ∗
        ptsToU64 (spF + 0x0f0#64) .full (BitVec.zeroExtend 64 ((word64OfBytesLE b.signedPreKeyPublic.bytes.toList 8).truncate 32)) ∗
        ptsToU64 (spF + 0x0f8#64) .full (word64OfBytesLE b.signedPreKeyPublic.bytes.toList 24) ∗
        ptsToU64 (spF + 0x100#64) .full (word64OfBytesLE b.signedPreKeyPublic.bytes.toList 16) ∗
        ptsToU64 (spF + 0x108#64) .full (word64OfBytesLE b.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU64 (spF + 0x110#64) .full spkSigPtr ∗ ptsToUninit (spF + 0x118#64) 4 ∗ ptsToU32 (spF + 0x11c#64) .full opkIdWord ∗
        ptsToU64 (spF + 0x120#64) .full 64#64 ∗ ptsToU64 (spF + 0x128#64) .full kPtr ∗
        ptsToU64 (spF + 0x130#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗ ptsToU64 (spF + 0x138#64) .full kpkSigPtr ∗
        ptsToU64 (spF + 0x140#64) .full (BitVec.ofNat 64 b.kyberPreKeyPublicRaw.length) ∗ ptsToU64 (spF + 0x148#64) .full 64#64 ∗
        ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (spF + 0x158#64) .full 64#64 ∗
        ptsToUninit (spF + 0x160#64) 4 ∗ ptsToU32 (spF + 0x164#64) .full b.registrationId ∗
        ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 0x178#64) .full kpkBoxPtr ∗
        ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE b.identityKey.publicKey.bytes.toList 0) ∗
        ptsToU64 (spF + 0x188#64) .full (b.signedPreKeyId.zeroExtend 64) ∗
        ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE b.identityKey.publicKey.bytes.toList 24) ∗
        ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗
        ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE b.identityKey.publicKey.bytes.toList 8) ∗
        ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗
        ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToU64 (spF + 0x1e8#64) .full pq23 ∗ ptsToU8 (spF + 0x1f0#64) .full pb31 ∗
        ptsToU32 (spF + 0x1f8#64) .full pw9 ∗ ptsToU16 (spF + 0x1fc#64) .full ph13 ∗ ptsTo (spF + 0x200#64) .full [pb0, pb1, pb2, pb3, pb4, pb5, pb6] ∗
        ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 9 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x300#64) 6 ∗ ptsToUninit (spF + 0x320#64) 8 ∗ ptsToUninit (spF + 0x328#64) 8 ∗ ptsToUninit (spF + 0x330#64) 16 ∗
        ptsToUninit (spF + 0x380#64) 7 ∗ ptsToUninit (spF + 0x3b8#64) 7 ∗ ptsToUninit (spF + 0x3d8#64) 6 ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x500#64) 296 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ InitGapRest spF ∗
        ptsTo spkSigPtr .full b.signedPreKeySig ∗ VecU8Tail m.Block 64 spkSigPtr .full b.signedPreKeySig ∗
        ptsTo kpkSigPtr .full b.kyberPreKeySig ∗ VecU8Tail m.Block 64 kpkSigPtr .full b.kyberPreKeySig ∗
        ptsTo kpkBoxPtr .full b.kyberPreKeyPublicRaw ∗ m.Block kpkBoxPtr b.kyberPreKeyPublicRaw.length ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ RawHeapBuf m.Block bCap bPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa7 sa7 ∗ (if pan then abortEnv else emp)) post := by
  rcases sp_off_props 0x320 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h320_bnd⟩
  rcases sp_off_props 0x4d0 192 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  have hvt34 : (shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr sessionStoreVtAtom.id = pl.atomAddr sessionStoreVtAtom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub2740Atom.id sessionStoreVtAtom.id 0x2740
  have hvt35 : (shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr identityStoreVtAtom.id = pl.atomAddr identityStoreVtAtom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub2740Atom.id identityStoreVtAtom.id 0x2740
  have hrbR : rbR = { rbR with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x22 := word64OfBytesLE b.identityKey.publicKey.bytes.toList 16, x23 := b.kyberPreKeyId.zeroExtend 64, x24 := (BitVec.zeroExtend 64 ((word64OfBytesLE b.signedPreKeyPublic.bytes.toList 8 >>> 32).truncate 32)) <<< 32, x25 := (if b.preKeyPublic.isSome then 1#64 else 0#64), x26 := (if b.preKeyId.isSome then 1#64 else 0#64), x28 := 64#64 } := by
    cases rbR; dsimp only at *; rw [hspR, h19R, h20R, h21R, h22R, h23R, h24R, h25R, h26R, h28R]
  rw [hrbR]
  refine reaches_merge_uninit (spF + 0x4d0#64) 48 296 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]; rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 192) (n := 152) (by decide)]
  sep_rw [Entails.of_eq (carve_bundle192 (spF + 0x4d0#64))]; dsimp only [Bundle192Carved]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hp108 := ptsToU64_pair_eq (spF + 0x108#64) (word64OfBytesLE b.signedPreKeyPublic.bytes.toList 0) spkSigPtr; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp108; sep_rw [Entails.of_eq hp108]
  have hp0f8 := ptsToU64_pair_eq (spF + 0x0f8#64) (word64OfBytesLE b.signedPreKeyPublic.bytes.toList 24) (word64OfBytesLE b.signedPreKeyPublic.bytes.toList 16); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp0f8; sep_rw [Entails.of_eq hp0f8]
  have hp0e0 := ptsToU32_pair_eq (spF + 0x0e0#64) e0 e4; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp0e0; sep_rw [Entails.of_eq hp0e0]
  sep_rw [Entails.of_eq (ptsTo7_lo (spF + 0x200#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x158
  sep_rw [Entails.of_eq (ptsTo7_lo (spF + 0x200#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]
  sep_rw [Entails.of_eq (ptsTo7_hi (spF + 0x200#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x164
  refine reaches_prep_overlap7_rev (spF + 0x56d#64) pb3 pb4 pb5 pb6 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1b0
  have htr_e4 : BitVec.truncate 8 (BitVec.zeroExtend 64 e4) = pb7 := by rw [← he4]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 32 by omega]
  have htr_e0 : BitVec.truncate 8 (BitVec.zeroExtend 64 e0) = pb8 := by rw [← he0]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 32 by omega]
  have htr_0 : BitVec.truncate 32 0#64 = 0#32 := rfl
  simp only [BitVec.add_assoc, BitVec.reduceAdd, tr8_ze64_b8, tr16_ze64_h16, htr_e4, htr_e0, htr_0]
  sep_rw [Entails.of_eq (ptsTo7_hi (spF + 0x200#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]
  sep_rw [Entails.of_eq hp108.symm]; sep_rw [Entails.of_eq hp0f8.symm]; sep_rw [Entails.of_eq hp0e0.symm]
  sep_rw [Entails.of_eq (ptsTo7_lo (spF + 0x56d#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]
  rw [sw1_recombine (word64OfBytesLE b.signedPreKeyPublic.bytes.toList 8)]
  have hopk_re := (ptsTo_pk32_split (spF + 0x56d#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pw9 ph13 pq15 pq23 pb31).symm
  dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64] at hopk_re
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_re; sep_rw [Entails.of_eq hopk_re]
  have hspk_re := (ptsTo_32_to_4u64 (spF + 0x4e8#64) (bs := b.signedPreKeyPublic.bytes.toList) b.signedPreKeyPublic.bytes.2).symm
  dsimp only [ptsToU64] at hspk_re
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hspk_re; sep_rw [Entails.of_eq hspk_re]
  have hik_re := (ptsTo_32_to_4u64 (spF + 0x548#64) (bs := b.identityKey.publicKey.bytes.toList) b.identityKey.publicKey.bytes.2).symm
  dsimp only [ptsToU64] at hik_re
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hik_re; sep_rw [Entails.of_eq hik_re]
  have hb25 : BitVec.truncate 8 (if b.preKeyPublic.isSome then 1#64 else 0#64) = (if b.preKeyPublic.isSome then 1#8 else 0#8) := by cases b.preKeyPublic <;> rfl
  simp only [hb25]
  refine reaches_mat_uninit (spF + 0x50c#64) 4 (by sep_frame; exact Entails.rfl) fun padSpk4 hps4 => ?_
  refine reaches_mat_uninit (spF + 0x53c#64) 4 (by sep_frame; exact Entails.rfl) fun padKpk4 hpk4 => ?_
  refine reaches_mat_uninit (spF + 0x58e#64) 2 (by sep_frame; exact Entails.rfl) fun padEnd2 hpe2 => ?_
  set opkPkBytes := [pb0, pb1, pb2, pb3, pb4, pb5, pb6] ++ [pb7] ++ [pb8] ++ leBytes32 pw9 ++ leBytes16 ph13 ++ leBytes64 pq15 ++ leBytes64 pq23 ++ [pb31]
  have hb_bor := preKeyBundle_borrow_half m.Block (ptr := spF + 0x4d0#64) (spkSigPtr := spkSigPtr) (kpkSigPtr := kpkSigPtr) (kpkBoxPtr := kpkBoxPtr) (b := b) (opkIdWord := opkIdWord) (opkPkBytes := opkPkBytes) (padSpk4 := padSpk4) (padKpk4 := padKpk4) (padEnd2 := padEnd2) h4d0_bnd hspk64 hkpk64 hkraw hspk_ne hspk_bnd hkpk_ne hkpk_bnd hkbox_ne hkbox_bnd (by simp [opkPkBytes]) hps4 hpk4 hpe2 hid_eq hpk_eq
  dsimp only [ptsToU8, ptsToU32, ptsToU64] at hb_bor
  rw [hdev_eq] at hb_bor
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb_bor
  refine reaches_sep_entails (by sep_frame; exact Entails.rfl) hb_bor ?_
  have hl_bor := cliAddr_borrow_half m.Block (ptr := spF + 0x320#64) (lPtr := lPtr) (lCap := lCap) (qTail := qTail) (lName := lName) (lDev := lDev) (pad7 := padMe7) h320_bnd hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
  dsimp only [ptsToU64, ptsToU128] at hl_bor
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hl_bor
  refine reaches_sep_entails (by sep_frame; exact Entails.rfl) hl_bor ?_
  sep_rw [storesOwn_split3 pl m.Block storesPtr st]
  refine reaches_forget_u32 (spF + 0x0e0#64) e0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x0e4#64) e4 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x0e8#64) pq15 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x0e0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x0e0#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x0f0#64) _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x100#64) _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x0f0#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x11c#64) opkIdWord (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x118#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x128#64) kPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x130#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x148#64) 64#64 (BitVec.ofNat 64 kCap) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x164#64) b.registrationId (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x168#64) sPtr (BitVec.ofNat 64 sCap) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x160#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x160#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x180#64) _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x190#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x198#64) (BitVec.ofNat 64 rCap) rPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x1a8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x1b0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x180#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x180#64) 24 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x180#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x180#64) 48 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x180#64) 52 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x1e8#64) pq23 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x1f0#64) 1 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u32 (spF + 0x1f8#64) pw9 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x1fc#64) 2 (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x200#64) 7 (by sep_frame; exact Entails.rfl) rfl ?_
  dsimp only [Nat.reduceAdd]; sym_bind_regs rbI
  have hx3I : rbI.x3 = pl.atomAddr sessionStoreVtAtom.id := by dsimp only [rbI]; exact hvt34
  have hx5I : rbI.x5 = pl.atomAddr identityStoreVtAtom.id := by dsimp only [rbI]; exact hvt35
  exact Reaches.mono_pre (by dsimp only [StageCInitPre, Nat.reduceAdd, ptsToU8, ptsToU16, ptsToU32, ptsToU64, ptsToU128]; sep_cancel)
    (hk opkPkBytes padSpk4 padKpk4 padEnd2 rbI rfl rfl rfl rfl rfl hx3I rfl hx5I rfl rfl rfl rfl rfl hsimdR)

set_option maxHeartbeats 400000 in
theorem run_init_2744_to_1b0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (pan : Bool) (rb0 rb7 : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr : BitVec 64)
    (lCap bCap rCap sCap kCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName lName kpkKeyRaw input tape : List (BitVec 8)) (rDev lDev : BitVec 8)
    (b : PreKeyBundleData) (opkIdWord e0 e4 pw9 : BitVec 32) (ph13 : BitVec 16) (pq15 pq23 : BitVec 64)
    (pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pb31 : BitVec 8) (st : StoresState) (pa7 sa7 remCap : Nat)
    (hpl : CliAllPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hr63 : rCap < 2 ^ 63) (hs_pos : 0 < sCap) (hs63 : sCap < 2 ^ 63) (hk_pos : 0 < kCap) (hk63 : kCap < 2 ^ 63)
    (hdev_eq : b.deviceId = rDev) (hspk64 : b.signedPreKeySig.length = 64) (hkpk64 : b.kyberPreKeySig.length = 64) (hkraw : b.kyberPreKeyPublicRaw.length = 1568)
    (hspk_ne : spkSigPtr ≠ 0#64) (hspk_bnd : spkSigPtr.toNat + 64 ≤ 2 ^ 64)
    (hkpk_ne : kpkSigPtr ≠ 0#64) (hkpk_bnd : kpkSigPtr.toNat + 64 ≤ 2 ^ 64)
    (hkbox_ne : kpkBoxPtr ≠ 0#64) (hkbox_bnd : kpkBoxPtr.toNat + b.kyberPreKeyPublicRaw.length ≤ 2 ^ 64)
    (he0 : e0.truncate 8 = pb8) (he4 : e4.truncate 8 = pb7)
    (hid_eq : ∀ id, b.preKeyId = some id → opkIdWord = id)
    (hpk_eq : ∀ pk, b.preKeyPublic = some pk → [pb0, pb1, pb2, pb3, pb4, pb5, pb6] ++ [pb7] ++ [pb8] ++ leBytes32 pw9 ++ leBytes16 ph13 ++ leBytes64 pq15 ++ leBytes64 pq23 ++ [pb31] = pk.bytes.toList)
    (hfree : m.freeStackNeed ≤ remCap)
    (hsp : rb7.sp = spF) (hx19 : rb7.x19 = storesPtr) (hx20 : rb7.x20 = sretPtr) (hx21 : rb7.x21 = BitVec.ofNat 64 lCap)
    (hx22 : rb7.x22 = word64OfBytesLE b.identityKey.publicKey.bytes.toList 16) (hx23 : rb7.x23 = b.kyberPreKeyId.zeroExtend 64)
    (hx24 : rb7.x24 = spF + 0x380#64) (hx25 : rb7.x25 = (if b.preKeyPublic.isSome then 1#64 else 0#64))
    (hx26 : rb7.x26 = (if b.preKeyId.isSome then 1#64 else 0#64))
    (hx27 : rb7.x27 = BitVec.zeroExtend 64 ((word64OfBytesLE b.signedPreKeyPublic.bytes.toList 8 >>> 32).truncate 32))
    (hx28 : rb7.x28 = 64#64) (hsimd : RunSimdSaved rb0 rb7)
    (hk : ∀ (opkPkBytes padSpk4 padKpk4 padEnd2 : List (BitVec 8)) (rbI : MachineRegs),
      rbI.sp = spF → rbI.x8 = spF + 0x23b0#64 → rbI.x0 = spF + 0x2a0#64 → rbI.x1 = spF + 0x320#64 →
      rbI.x2 = storesPtr + 240#64 → rbI.x3 = pl.atomAddr sessionStoreVtAtom.id →
      rbI.x4 = storesPtr → rbI.x5 = pl.atomAddr identityStoreVtAtom.id →
      rbI.x6 = spF + 0x4d0#64 → rbI.x7 = 0#64 →
      rbI.x19 = storesPtr → rbI.x20 = sretPtr → rbI.x21 = BitVec.ofNat 64 lCap → RunSimdSaved rb0 rbI →
      Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr cliRunSub2740Atom.id + 0x1b0#64)
        (StageCInitPre ctx abortEnv m pan rbI spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr spkSigPtr kpkSigPtr kpkBoxPtr lCap bCap qTail padMe7 opkPkBytes padSpk4 padKpk4 padEnd2 opkIdWord dqIn dqFs dqTape entries rName lName input tape rDev lDev b st pa7 sa7 remCap) post) :
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr cliRunSub2740Atom.id + 0x004#64)
      (StageCPre ctx abortEnv m pan rb7 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr lCap bCap rCap sCap kCap qTail dqIn dqFs dqTape entries rName lName b.signedPreKeySig kpkKeyRaw b.kyberPreKeySig b.kyberPreKeyPublicRaw input tape rDev b.identityKey b.signedPreKeyPublic b.registrationId b.signedPreKeyId opkIdWord e0 e4 pw9 ph13 pq15 pq23 pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb31 st pa7 sa7 remCap) post := by
  have _ := hfree
  have hpl_d := hpl.storesDrop
  have v27 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub2740Atom.id) (startOff := 0x2740) hpl.hrm.no_veneers
  have v04c := v27 cliRunSub2740Atom.id 0x04c; have v060 := v27 cliRunSub2740Atom.id 0x060; have v078 := v27 cliRunSub2740Atom.id 0x078
  have hrb7 : rb7 = { rb7 with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x22 := word64OfBytesLE b.identityKey.publicKey.bytes.toList 16, x23 := b.kyberPreKeyId.zeroExtend 64, x24 := spF + 0x380#64, x25 := (if b.preKeyPublic.isSome then 1#64 else 0#64), x26 := (if b.preKeyId.isSome then 1#64 else 0#64), x27 := BitVec.zeroExtend 64 ((word64OfBytesLE b.signedPreKeyPublic.bytes.toList 8 >>> 32).truncate 32), x28 := 64#64 } := by
    cases rb7; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28]
  dsimp only [StageCPre]; rw [hrb7]
  rw [ptsToUninit_add (addr := spF + 0x200#64) (m := 4) (n := 3) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq (ptsTo7_lo (spF + 0x380#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_step
  sep_rw [Entails.of_eq (ptsTo7_lo (spF + 0x380#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]
  sep_rw [Entails.of_eq (ptsTo7_hi (spF + 0x380#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x01c
  refine reaches_prep_overlap7_fwd (spF + 0x200#64) pb0 pb1 pb2 pb3 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x03c
  sep_rw [Entails.of_eq (ptsTo7_hi (spF + 0x200#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]
  sep_rw [Entails.of_eq (ptsTo7_hi (spF + 0x380#64) pb0 pb1 pb2 pb3 pb4 pb5 pb6).symm]
  refine reaches_forget_u32 (spF + 0x300#64) pw9 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x304#64) 2 (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (spF + 0x300#64) 4 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x380#64) 7 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u64 (spF + 0x320#64) pq23 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x328#64) 1 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (spF + 0x328#64) 1 23 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := spF + 0x328#64) (m := 8) (n := 16) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hk_ne0 : BitVec.ofNat 64 kCap ≠ 0#64 := by clear * - hk_pos hk63; bv_omega
  have hs_ne0 : BitVec.ofNat 64 sCap ≠ 0#64 := by clear * - hs_pos hs63; bv_omega
  refine reaches_raw_ne_zero m.Block kPtr (by omega : kCap ≠ 0) (by sep_frame; exact Entails.rfl) fun _ => ?_
  sym_branch hcbzK
  · exfalso; exact hk_ne0 (beq_iff_eq.mp hcbzK)
  · sym_steps to 0x04c
    sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m kPtr kCap pa7 sa7 hpl_d hrt hm))
    have hcsK := ‹CalleeSavedPreserved _ _›; have hsimdK := runSimdSaved_step hcsK hsimd
    refine reaches_raw_ne_zero m.Block sPtr (by omega : sCap ≠ 0) (by sep_frame; exact Entails.rfl) fun _ => ?_
    sym_steps to 0x054; sym_branch hcbzS
    · exfalso; exact hs_ne0 (beq_iff_eq.mp hcbzS)
    · have hp168 := ptsToU64_pair_eq (spF + 0x168#64) sPtr (BitVec.ofNat 64 sCap); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp168; sep_rw [Entails.of_eq hp168]
      sym_steps to 0x060; sep_rw [Entails.of_eq hp168.symm]
      sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m sPtr sCap pa7 sa7 hpl_d hrt hm))
      have hcsS := ‹CalleeSavedPreserved _ _›; have hsimdS := runSimdSaved_step hcsS hsimdK; sym_steps to 0x06c
      sym_branch hcbzR
      · have hr0 : rCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzR; subst hr0; rw [rawHeapBuf_zero, emp_sepConj]
        sym_bind_regs rbR
        exact Reaches.mono_pre (by dsimp only [ptsToU8, ptsToU16, ptsToU32]; simp only [BitVec.add_assoc, tr8_ze64_b8, tr16_ze64_h16]; sep_cancel)
          (run_init_27bc_to_1b0_at m pan rb0 rbR spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr lCap bCap 0 sCap kCap qTail padMe7 dqIn dqFs dqTape entries rName lName kpkKeyRaw input tape rDev lDev b opkIdWord e0 e4 pw9 ph13 pq15 pq23 pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pb31 st pa7 sa7 remCap hsp_nz hsp_al hsp_bnd hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail hdev_eq hspk64 hkpk64 hkraw hspk_ne hspk_bnd hkpk_ne hkpk_bnd hkbox_ne hkbox_bnd he0 he4 hid_eq hpk_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdS hk)
      · have hr_nz : rCap ≠ 0 := fun h0 => by subst h0; simp at hcbzR
        refine reaches_raw_ne_zero m.Block rPtr hr_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
        have hp198 := ptsToU64_pair_eq (spF + 0x198#64) (BitVec.ofNat 64 rCap) rPtr; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp198; sep_rw [Entails.of_eq hp198]
        sym_steps to 0x078; sep_rw [Entails.of_eq hp198.symm]
        sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m rPtr rCap pa7 sa7 hpl_d hrt hm))
        have hcsR := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbR
        exact Reaches.mono_pre (by dsimp only [ptsToU8, ptsToU16, ptsToU32]; simp only [BitVec.add_assoc, tr8_ze64_b8, tr16_ze64_h16]; sep_cancel)
          (run_init_27bc_to_1b0_at m pan rb0 rbR spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr lCap bCap rCap sCap kCap qTail padMe7 dqIn dqFs dqTape entries rName lName kpkKeyRaw input tape rDev lDev b opkIdWord e0 e4 pw9 ph13 pq15 pq23 pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pb31 st pa7 sa7 remCap hsp_nz hsp_al hsp_bnd hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail hdev_eq hspk64 hkpk64 hkraw hspk_ne hspk_bnd hkpk_ne hkpk_bnd hkbox_ne hkbox_bnd he0 he4 hid_eq hpk_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcsR hsimdS) hk)

end LibsignalBinary.Proofs.Cli.MainRun1a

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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys3a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.VDec
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.RatchetKeys2
import GeneratedLean.VDec.ProtoMsgKeyGenDecomp

/-! # `MessageKeyGenerator::generate_keys` VDec Proof (`Protocol.RatchetKeys3`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent
  Entails Reaches Reaches_ptsTo_va_bound emp ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add pers_dup sepExists_intro pure_sepConj_elim_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open CryptoGames.HKDF (Salt hkdf hkdfExtract hkdfExpand whisperMessageKeys deriveMessageKeys)
open CryptoGames.LibsignalSession (ShaCompress MessageKeyGenerator)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCryptoCtx ProtocolRatchetPqxdhCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolMkgGenCtx protocolRatchetPqxdhCtx_to_mkgGen)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own OptVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (hkdfExpandMultiInfoSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Bytes hmacSha256Bytes_length HmacSha256At)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractRawBytes hkdfExtractRawBytes_eq_hkdfExtract HkdfSaltRegs HkdfSaltMem
  hkdfExtractSpec hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  mkgGenerateKeysAtom mkgGenerateKeysSym messageKeyGenGenerateKeysSym
  MessageKeyGeneratorOwn MessageKeysAt keyToBytes32_bytesToKey32_of_len32 blockToBytesLE_bytesToBlock_of_len16
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys2 (dealloc_no_refund_ok ptsTo_bytes32_split16 ptsTo_split144_u128)
open LibsignalBinary.Proofs.Protocol.RatchetKeys3a (
  messageKeyGenGenerateKeysCallSpec messageKeyGenGenerateKeysCallSpec_frameX16
  messageKeyGenGenerateKeysCallSpec_frameX30
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom)
open GeneratedLean.VDec.ProtoMsgKeyGenDecomp (
  protoMsgKeyGenMachCFG protoMsgKeyGenHints protoMsgKeyGenIR
  protoMsgKeyGen_decompiled protoMsgKeyGen_all64
)
open VDec.IR (IRReaches)
open VDec.Lift (
  abiCallSpec abiCallOk_conseq_ctx calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)

export LibsignalBinary.Proofs.Protocol.RatchetKeys3a (
  messageKeyGenGenerateKeysCallSpec messageKeyGenGenerateKeysCallSpec_frameX16
  messageKeyGenGenerateKeysCallSpec_frameX30
)

private theorem whisperMessageKeys_ro_bytes :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.bytes = whisperMessageKeys := by decide

private theorem intro_ro_whisperMessageKeys {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id).toNat + 18 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id) .discarded whisperMessageKeys) := by
  let a := lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom
  have hro : ctx ⊢ RODataAtomLoaded a pl := Entails.trans hmkg (by unfold ProtocolMkgGenCtx; sep_cancel)
  have hpure : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 18 ≤ 2 ^ 64⌝ :=
    Entails.trans (roDataAtomLoaded_bounds a pl) (by rw [← AtomSep.sepConj_emp ⌜_⌝]; exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by rw [pure_eq_emp (by have : a.size = 18 := rfl; omega)]; exact Entails.rfl)
  have hpts : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded whisperMessageKeys := by
    rw [← whisperMessageKeys_ro_bytes]; exact roDataAtomLoaded_noRelocs (atom := a) (pl := pl) rfl rfl
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (Entails.trans (AtomSep.assert_pure_left hpure) (sepConj_mono_right _ hpts))))

private theorem hkdfExpand_length_80 (F : ShaCompress) (prk info : List (BitVec 8)) :
    (hkdfExpand F prk info 80).length = 80 := by
  unfold hkdfExpand
  have hfl : (CryptoGames.HKDF.hkdfBlocks F prk info 3).flatten.length = 96 := by simp [CryptoGames.HKDF.hkdfBlocks]
  rw [show (80 + 31) / 32 = 3 by decide, List.length_take, hfl]; omega

private theorem hkdfExtractRawBytes_some_nil_eq_none (F : ShaCompress) (ikm : List (BitVec 8)) :
    hkdfExtractRawBytes F (some []) ikm = hkdfExtractRawBytes F none ikm := by
  rw [hkdfExtractRawBytes_eq_hkdfExtract F (some []) (by intro s hs; cases hs; decide) ikm,
      hkdfExtractRawBytes_eq_hkdfExtract F none (by intro s hs; cases hs) ikm]; rfl

private theorem cap_add1_ne_zero {cap : Nat} (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq
  have ht := congrArg BitVec.toNat heq; bv_omega

private theorem ptsTo_okm80_split (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 80) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE (bs.take 32) 0) ∗ ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.take 32) 16) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE ((bs.drop 32).take 32) 0) ∗
       ptsToU128 (p + 48#64) .full (word128OfBytesLE ((bs.drop 32).take 32) 16) ∗
       ptsToU128 (p + 64#64) .full (word128OfBytesLE ((bs.drop 64).take 16) 0)) := by
  have hc32 : (bs.take 32).length = 32 := by simp [h]
  have hm32 : ((bs.drop 32).take 32).length = 32 := by simp [h]
  have hiv16 : ((bs.drop 64).take 16).length = 16 := by simp [h]
  have h64 : (bs.drop 64).take 16 = bs.drop 64 := List.take_of_length_le (by simp [h])
  have hspl : bs = bs.take 32 ++ ((bs.drop 32).take 32 ++ (bs.drop 64).take 16) := by
    rw [h64, show (bs.drop 32).take 32 ++ bs.drop 64 = bs.drop 32 by
      conv_rhs => rw [← List.take_append_drop 32 (bs.drop 32), List.drop_drop]]
    exact (List.take_append_drop 32 bs).symm
  have hiv : (bs.drop 64).take 16 = leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega : ((bs.drop 64).take 16).length ≤ 16)]
  conv_lhs => rw [hspl, ptsTo_append (by simp [hc32, hm32, hiv16]), hc32, ptsTo_append (by simp [hm32, hiv16]), hm32]
  rw [ptsTo_bytes32_split16 p _ hc32, ptsTo_bytes32_split16 (p + 32#64) _ hm32]
  conv_lhs => rw [hiv]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128]; sep_perm

private theorem ptsTo_u128_4_bupd (a : BitVec 64) (w0 w1 w2 w3 : BitVec 128) :
    (ptsTo a .full (leBytes128 w0) ∗ ptsTo (a + 16#64) .full (leBytes128 w1) ∗
     ptsTo (a + 32#64) .full (leBytes128 w2) ∗ ptsTo (a + 48#64) .full (leBytes128 w3)) ⊢ |==> ptsToUninit a 64 := by
  sep_rw [AtomSep.ptsTo_uninit_of_full a (leBytes128 w0), AtomSep.ptsTo_uninit_of_full (a + 16#64) (leBytes128 w1),
    AtomSep.ptsTo_uninit_of_full (a + 32#64) (leBytes128 w2), AtomSep.ptsTo_uninit_of_full (a + 48#64) (leBytes128 w3)]
  simp only [AtomSep.Pure.leBytes128_length]
  rw [ptsToUninit_add (addr := a) (m := 16) (n := 48) (by decide), ptsToUninit_add (addr := a + 16#64) (m := 16) (n := 32) (by decide),
    ptsToUninit_add (addr := a + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)

private theorem ptsTo_u128_5_bupd (a : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 128) :
    (ptsTo a .full (leBytes128 w0) ∗ ptsTo (a + 16#64) .full (leBytes128 w1) ∗
     ptsTo (a + 32#64) .full (leBytes128 w2) ∗ ptsTo (a + 48#64) .full (leBytes128 w3) ∗
     ptsTo (a + 64#64) .full (leBytes128 w4)) ⊢ |==> ptsToUninit a 80 := by
  sep_rw [ptsTo_u128_4_bupd a w0 w1 w2 w3, AtomSep.ptsTo_uninit_of_full (a + 64#64) (leBytes128 w4)]
  simp only [AtomSep.Pure.leBytes128_length]
  rw [ptsToUninit_add (addr := a) (m := 64) (n := 16) (by decide)]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)

/-- `AbiSpec` for `MessageKeyGenerator::generate_keys` when `pqKeyOpt` is `Some(vec![])`
(`some []`, which HKDF-Extracts identically to `salt = none`, DEV-SPQR2). -/
@[expose] def messageKeyGenGenerateKeysSomeNilCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = mkgPtr ∧ rb.x1 = optKeyPtr ∧ rb.x8 = sretPtr ∧
      optKeyPtr.toNat % 8 = 0 ∧ optKeyPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x54 ∗ MessageKeyGeneratorOwn block mkgPtr .full mkg ∗
    OptVecU8Own block optKeyPtr .full (some []) ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat, ⌜physAvail ≤ physAfter ∧ slotsAvail ≤ slotsAfter⌝ ∗
      MessageKeysAt sretPtr .full (mkg.generateKeys F none) ∗
      ptsToUninit mkgPtr 0x58 ∗ ptsToUninit optKeyPtr 24 ∗ heap physAfter slotsAfter

private def mkgGenCoreSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator)
    (saltOpt : Option (List (BitVec 8))) (saltOut : Salt) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = mkgPtr ∧ rb.x1 = optKeyPtr ∧ rb.x8 = sretPtr ∧
      optKeyPtr.toNat % 8 = 0 ∧ optKeyPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x54 ∗ MessageKeyGeneratorOwn block mkgPtr .full mkg ∗
    OptVecU8Own block optKeyPtr .full saltOpt ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat, ⌜physAvail ≤ physAfter ∧ slotsAvail ≤ slotsAfter⌝ ∗
      MessageKeysAt sretPtr .full (mkg.generateKeys F saltOut) ∗
      ptsToUninit mkgPtr 0x58 ∗ ptsToUninit optKeyPtr 24 ∗ heap physAfter slotsAfter

attribute [local irreducible] hmacSha256Bytes hkdfExtractRawBytes hkdfExpand

set_option maxHeartbeats 800000 in
private theorem mkg_generate_keys_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator)
    (saltOpt : Option (List (BitVec 8))) (saltOut : Salt)
    (hsalt_spec : (saltOpt = none ∧ saltOut = none) ∨ (saltOpt = some [] ∧ saltOut = none) ∨
      (∃ s32 : List.Vector (BitVec 8) 32, saltOpt = some s32.toList ∧ saltOut = some s32))
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (mkgGenCoreSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg saltOpt saltOut physAvail slotsAvail stackNeed) := by
  by_cases hseed59 : mkg.seed.length < 2 ^ 59
  · let mcs := max 5120 m.freeStackNeed
    let roAddr := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id
    let roMem : SepProp := ⌜roAddr.toNat + 18 ≤ 2 ^ 64⌝ ∗ ptsTo roAddr .discarded whisperMessageKeys
    let baseSpec := mkgGenCoreSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg saltOpt saltOut physAvail slotsAvail (496 + mcs)
    let spec0 : AbiSpec := { stackNeed := 496 + mcs, pre := fun rb => roMem ∗ baseSpec.pre rb, post := baseSpec.post }
    refine abiCallOk_conseq_ctx (spec := spec0) hstack
      (fun rb => Entails.trans (AtomSep.sepConj_mono_left _ (intro_ro_whisperMessageKeys hmkg))
        (by dsimp only [spec0, roMem, baseSpec]; sep_cancel))
      (fun _ _ => by dsimp only [spec0, baseSpec, mkgGenCoreSpec]; exact Entails.rfl) ?_
    have hcode : ctx ⊢ CodeAtomLoaded mkgGenerateKeysAtom pl := Entails.trans hmkg (by unfold ProtocolMkgGenCtx; sep_cancel)
    have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
    let callees := calleeEnvOfList pl protoMsgKeyGenMachCFG.symSigs [
      fun s => ∃ ptr sz, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr sz physAvail slotsAvail m.freeStackNeed),
      fun s => ∃ hp icp op prk, s = abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap physAvail slotsAvail) hp icp roAddr op .full .full .discarded prk whisperMessageKeys 80),
      fun s => ∃ dp sp ikp, s = abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap physAvail slotsAvail) dp sp ikp .full .full saltOpt mkg.seed),
      fun _ => False ]
    have hsym3 : callees.symAddr 3 = roAddr := by
      simp only [callees, roAddr, calleeEnvOfList, protoMsgKeyGenMachCFG, VDec.Lift.symAddrOfSigs,
        List.getElem?_cons_succ, List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl
    refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
      mkgGenerateKeysAtom protoMsgKeyGenMachCFG protoMsgKeyGenHints protoMsgKeyGenIR
      callees spec0 2 0 mcs hcode protoMsgKeyGen_decompiled protoMsgKeyGen_all64 rfl rfl rfl (hstack := rfl)
      ⟨fun _ => rfl, fun _ _ => rfl⟩
      (calleeAbiEnv_ofList fun i _ h => match i with
        | 0 => by
          cases h
          exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers mkgGenerateKeysAtom.id r.offset)
            fun _ ⟨ptr, sz, hs⟩ => ⟨_, hs, {}, by dsimp [freeBlockNoRefundSpec, mcs]; omega, dealloc_no_refund_ok m ptr sz physAvail slotsAvail hpl hrt hm⟩
        | 1 => by
          cases h
          exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers mkgGenerateKeysAtom.id r.offset)
            fun _ ⟨hp, icp, op, prk, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [hkdfExpandMultiInfoSpec, mcs]; omega,
              hkdf_expand_multi_info_atom_ok F (m.Heap physAvail slotsAvail) hp icp roAddr op .full .full .discarded
                prk whisperMessageKeys 80 hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok physAvail slotsAvail) hmemcpy hmemset⟩
        | 2 => by
          cases h
          exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers mkgGenerateKeysAtom.id r.offset)
            fun _ ⟨dp, sp, ikp, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [hkdfExtractSpec, mcs]; omega,
              hkdf_extract_atom_ok F (m.Heap physAvail slotsAvail) dp sp ikp .full .full saltOpt mkg.seed
                hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok physAvail slotsAvail) hmemcpy hmemset⟩
        | 3 => by cases h; exact calleeEntryOk_data
        | _ + 4 => by cases h)
      ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp [mcs]; omega))
    intro ab args hab
    have hmain : ∀ sret a1 a2 : BitVec 64,
        IRReaches protoMsgKeyGenIR callees ab
          (fun rv => VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 a1, .i64 a2] 0 rv ∗
            VDec.IR.allocasUninit ab protoMsgKeyGenIR.allocas 0)
          0 [.i64 sret, .i64 a1, .i64 a2]
          (spec0.pre { x8 := sret, x0 := a1, x1 := a2 } ∗ VDec.IR.allocasUninit ab protoMsgKeyGenIR.allocas 0)
          (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 a1, .i64 a2] 0) := by
      intro sret a1 a2
      rw [show protoMsgKeyGenIR.allocas = [400] from rfl]
      let tPost := VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 a1, .i64 a2] 0
      let post := fun rv => tPost rv ∗ (ptsToUninit (ab 0) 400 ∗ emp)
      change IRReaches protoMsgKeyGenIR callees ab post 0 [.i64 sret, .i64 a1, .i64 a2]
        (spec0.pre { x8 := sret, x0 := a1, x1 := a2 } ∗ (ptsToUninit (ab 0) 400 ∗ emp))
        (tailPost := tPost)
      dsimp only [spec0, roMem, baseSpec, mkgGenCoreSpec, MessageKeyGeneratorOwn, RustVecU8Own]
      have ⟨_, hab0_bnd⟩ := hab.1 0 400 rfl
      have hab0_m16 : (ab 0).toNat % 16 = 0 := by have := hab.2 0 0 (by decide); omega
      have hUSER : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hab0_400 : (ab 0).toNat + 400 ≤ 2 ^ 64 := by omega
      ir_pure_left hroBnd; ir_pure_left ⟨h0, h1, h8, hoptAl, hopt24, hsret84⟩; subst h0 h1 h8
      ir_exists pad4; ir_exists tail52; ir_pure_left ⟨hmAl, hm88, hp4, ht52⟩
      ir_exists seedCap; ir_exists seedPtr; ir_pure_left ⟨_, hsLe, hs63, hsNe, hsBnd⟩
      simp only [↓reduceIte, show (a1 + 8#64) + 16#64 = a1 + 24#64 by bv_omega]
      have hseed_pts :
          (if seedCap = 0 then emp else ptsTo seedPtr .full mkg.seed ∗
             ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length) (seedCap - mkg.seed.length) ∗ m.Block seedPtr seedCap) =
          (ptsTo seedPtr .full mkg.seed ∗ if seedCap = 0 then emp else
             ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length) (seedCap - mkg.seed.length) ∗ m.Block seedPtr seedCap) := by
        by_cases h0 : seedCap = 0
        · subst h0; have hnil : mkg.seed = [] := List.eq_nil_of_length_eq_zero (by omega); simp [hnil, AtomSep.ptsTo_nil]
        · simp [h0]
      rw [hseed_pts]
      have hsp400 : ptsToUninit (ab 0) 400 = (ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 144 ∗ ptsToUninit (ab 0 + 224#64) 176) := by
        rw [ptsToUninit_add (addr := ab 0) (m := 80) (n := 320) (by omega), ptsToUninit_add (addr := ab 0 + 80#64) (m := 144) (n := 176) (by bv_omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_sep_apply (Entails.of_eq hsp400)
      have hrun : ∀ (optW0 optW1 optW2 saltPtr : BitVec 64) (saltDropRest : SepProp),
          (if (optW0 + 1#64 == 0#64) = true then 0#64 else optW1) = saltPtr →
          HkdfSaltRegs saltPtr optW2 saltPtr saltOpt →
          hkdfExtractRawBytes F saltOpt mkg.seed = hkdfExtractRawBytes F (saltOut.map List.Vector.toList) mkg.seed →
          ((saltOut = none ∧ (optW0 = vecNoneNicheWord ∨ optW0 = 0#64) ∧ (HkdfSaltMem saltPtr .full saltOpt ∗ saltDropRest) = emp) ∨
            (∃ saltBs : List (BitVec 8), ∃ saltCap : Nat,
              ((saltBs = [] ∧ saltOut = none) ∨ ∃ s32 : List.Vector (BitVec 8) 32, saltBs = s32.toList ∧ saltOut = some s32) ∧
              1 ≤ saltCap ∧ saltBs.length ≤ saltCap ∧ saltCap < 2 ^ 63 ∧ optW1 ≠ 0#64 ∧ optW0 = BitVec.ofNat 64 saltCap ∧
              (HkdfSaltMem saltPtr .full saltOpt ∗ saltDropRest) =
                (ptsTo optW1 .full saltBs ∗ ptsToUninit (optW1 + BitVec.ofNat 64 saltBs.length) (saltCap - saltBs.length) ∗ m.Block optW1 saltCap))) →
          IRReaches protoMsgKeyGenIR callees ab post 0 [.i64 sret, .i64 a1, .i64 a2]
            (ptsToUninit sret 0x54 ∗ ptsToU32 a1 .full 1#32 ∗ ptsTo (a1 + 4#64) .full pad4 ∗
             ptsToU64 (a1 + 8#64) .full (BitVec.ofNat 64 seedCap) ∗ ptsToU64 (a1 + 16#64) .full seedPtr ∗
             ptsToU64 (a1 + 24#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗ ptsTo seedPtr .full mkg.seed ∗
             (if seedCap = 0 then emp else ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length) (seedCap - mkg.seed.length) ∗ m.Block seedPtr seedCap) ∗
             ptsToU32 (a1 + 0x20#64) .full mkg.counter ∗ ptsTo (a1 + 0x24#64) .full tail52 ∗
             ptsToU64 a2 .full optW0 ∗ ptsToU64 (a2 + 8#64) .full optW1 ∗ ptsToU64 (a2 + 16#64) .full optW2 ∗
             HkdfSaltMem saltPtr .full saltOpt ∗ saltDropRest ∗ m.Heap physAvail slotsAvail ∗
             ptsTo roAddr .discarded whisperMessageKeys ∗ ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 144 ∗ ptsToUninit (ab 0 + 224#64) 176)
            (tailPost := tPost) := by
        intro optW0 optW1 optW2 saltPtr saltDropRest harg0 hsaltRegs hprkEq hsaltDrop
        ir_enter; ir_steps
        ir_branch htag; · exfalso; revert htag; decide
        ir_enter; ir_steps
        have hcsel : (if ConditionHolds CondCode.EQ (AtomSep.addPState optW0 1#64) = true then 0#64 else optW1) = saltPtr := by
          have hz : ConditionHolds CondCode.EQ (AtomSep.addPState optW0 1#64) = (optW0 + 1#64 == 0#64) := by
            simp only [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true, ↓reduceIte]
            congr 1; bv_solve
          rw [hz]; exact harg0
        rw [hcsel]
        ir_call (abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap physAvail slotsAvail) (ab 0 + 224#64) saltPtr seedPtr .full .full saltOpt mkg.seed))
        · rw [hprkEq]
          set prk := hkdfExtractRawBytes F (saltOut.map List.Vector.toList) mkg.seed
          dsimp only [CryptoHmac.HmacSha256Own, HmacSha256At]; ir_exists bufPad1; ir_pure_left ⟨_, _, hbp1⟩
          have hbp1_144 : (hmacSha256Bytes F prk [] bufPad1).length = 144 := hmacSha256Bytes_length F prk [] bufPad1 hbp1
          have hprk32 : prk.length = 32 := CryptoHkdf1.hkdfExtractRawBytes_length F _ mkg.seed
          ir_sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 224#64) prk]
          rw [hprk32]
          ir_sep_apply (Entails.of_eq (ptsToUninit_add (addr := ab 0 + 224#64) (m := 16) (n := 16) (by decide)))
          have hhmac_in : ptsTo (ab 0 + 224#64 + 32#64) .full (hmacSha256Bytes F prk [] bufPad1) ⊢
              (ptsToU128 (ab 0 + 256#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 0) ∗
               ptsToU128 (ab 0 + 272#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 16) ∗
               ptsToU128 (ab 0 + 288#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 32) ∗
               ptsToU128 (ab 0 + 304#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 48) ∗
               ptsToU128 (ab 0 + 320#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 64) ∗
               ptsToU128 (ab 0 + 336#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 80) ∗
               ptsToU128 (ab 0 + 352#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 96) ∗
               ptsToU128 (ab 0 + 368#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 112) ∗
               ptsToU128 (ab 0 + 384#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 128)) := by
            rw [show ab 0 + 224#64 + 32#64 = ab 0 + 256#64 by bv_omega, ptsTo_split144_u128 (ab 0 + 256#64) _ hbp1_144]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
          ir_sep_apply hhmac_in
          ir_steps; rw [hsym3]
          have hhmac_dst :
              (ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 0)) ∗
               ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 16)) ∗
               ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 32)) ∗
               ptsTo (ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 48)) ∗
               ptsTo (ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 64)) ∗
               ptsTo (ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 80)) ∗
               ptsTo (ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 96)) ∗
               ptsTo (ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 112)) ∗
               ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 128))) ⊢
              HmacSha256At F (ab 0 + 80#64) .full prk [] := by
            dsimp only [HmacSha256At]
            refine Entails.trans ?_ (sepExists_intro _ bufPad1)
            rw [pure_eq_emp ⟨by bv_omega, by bv_omega, hbp1⟩, AtomSep.emp_sepConj,
              ptsTo_split144_u128 (ab 0 + 80#64) _ hbp1_144]
            simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128]; sep_perm
          ir_sep_apply hhmac_dst
          ir_sep_rw [ptsTo_u128_5_bupd (ab 0) 0#128 0#128 0#128 0#128 0#128]
          rw [show BitVec.zeroExtend 64 18#32 = BitVec.ofNat 64 whisperMessageKeys.length from rfl]
          ir_call (abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap physAvail slotsAvail) (ab 0 + 80#64) (ab 0 + 224#64) roAddr (ab 0) .full .full .discarded prk whisperMessageKeys 80))
          · dsimp only [HmacSha256At]; ir_exists bufPad2; ir_pure_left ⟨_, _, hbp2⟩
            have hbp2_144 : (hmacSha256Bytes F prk [] bufPad2).length = 144 := hmacSha256Bytes_length F prk [] bufPad2 hbp2
            have hforget_224 :
                (ptsTo (ab 0 + 224#64) .full (leBytes64 roAddr) ∗ ptsTo (ab 0 + 232#64) .full (leBytes64 18#64) ∗
                 ptsToUninit (ab 0 + 240#64) 16 ∗
                 ptsToU128 (ab 0 + 256#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 0) ∗
                 ptsToU128 (ab 0 + 272#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 16) ∗
                 ptsToU128 (ab 0 + 288#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 32) ∗
                 ptsToU128 (ab 0 + 304#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 48) ∗
                 ptsToU128 (ab 0 + 320#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 64) ∗
                 ptsToU128 (ab 0 + 336#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 80) ∗
                 ptsToU128 (ab 0 + 352#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 96) ∗
                 ptsToU128 (ab 0 + 368#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 112) ∗
                 ptsToU128 (ab 0 + 384#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 128)) ⊢
                |==> ptsToUninit (ab 0 + 224#64) 176 := by
              have h144 : (ptsToU128 (ab 0 + 256#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 0) ∗
                  ptsToU128 (ab 0 + 272#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 16) ∗
                  ptsToU128 (ab 0 + 288#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 32) ∗
                  ptsToU128 (ab 0 + 304#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 48) ∗
                  ptsToU128 (ab 0 + 320#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 64) ∗
                  ptsToU128 (ab 0 + 336#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 80) ∗
                  ptsToU128 (ab 0 + 352#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 96) ∗
                  ptsToU128 (ab 0 + 368#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 112) ∗
                  ptsToU128 (ab 0 + 384#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 128)) ⊢
                  |==> ptsToUninit (ab 0 + 256#64) 144 := by
                have heq := ptsTo_split144_u128 (ab 0 + 256#64) _ hbp1_144
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at heq
                rw [← heq]; exact Entails.trans (AtomSep.ptsTo_uninit_of_full _ _) (by rw [hbp1_144]; exact Entails.rfl)
              sep_rw [h144, AtomSep.ptsTo_uninit_of_full (ab 0 + 224#64) (leBytes64 roAddr),
                AtomSep.ptsTo_uninit_of_full (ab 0 + 232#64) (leBytes64 18#64)]
              simp only [AtomSep.Pure.leBytes64_length]
              rw [ptsToUninit_add (addr := ab 0 + 224#64) (m := 8) (n := 168) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 224#64 + 8#64) (m := 8) (n := 160) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 224#64 + 8#64 + 8#64) (m := 16) (n := 144) (by bv_omega)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
            ir_sep_rw [hforget_224, AtomSep.ptsTo_uninit_of_full (ab 0 + 80#64) (hmacSha256Bytes F prk [] bufPad2)]
            rw [hbp2_144]
            set okm := hkdfExpand F prk whisperMessageKeys 80
            have hokm80 : okm.length = 80 := hkdfExpand_length_80 F prk whisperMessageKeys
            have hc32 : (okm.take 32).length = 32 := by simp [hokm80]
            have hm32 : ((okm.drop 32).take 32).length = 32 := by simp [hokm80]
            have hiv16 : ((okm.drop 64).take 16).length = 16 := by simp [hokm80]
            rw [ptsTo_okm80_split (ab 0) okm hokm80]
            ir_steps
            have hsret_pack :
                (ptsTo (sret + 80#64) .full (leBytes32 mkg.counter) ∗
                 ptsTo sret .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
                 ptsTo (sret + 16#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
                 ptsTo (sret + 32#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
                 ptsTo (sret + 48#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
                 ptsTo (sret + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 16) 0))) ⊢
                MessageKeysAt sret .full (mkg.generateKeys F saltOut) := by
              dsimp only [MessageKeysAt, MessageKeyGenerator.generateKeys, deriveMessageKeys, hkdf]
              have hprk_rfl : prk = hkdfExtract F saltOut mkg.seed := by
                cases saltOut with
                | none => exact hkdfExtractRawBytes_eq_hkdfExtract F none (by intro s hs; cases hs) mkg.seed
                | some s32 =>
                  have hfit : CryptoGames.fit32 s32.toList = s32 := by
                    apply Subtype.ext; dsimp only [CryptoGames.fit32]
                    have h32 : s32.toList.length = 32 := s32.2
                    rw [List.take_of_length_le (by omega), show 32 - s32.toList.length = 0 by omega,
                      List.replicate_zero, List.append_nil]; rfl
                  have := hkdfExtractRawBytes_eq_hkdfExtract F (some s32.toList)
                    (by intro s hs; cases hs; have := s32.toList_length; omega) mkg.seed
                  simpa [prk, CryptoGames.HKDF.hkdfExtract, CryptoGames.effectiveHkdfSalt, hfit] using this
              rw [← hprk_rfl, keyToBytes32_bytesToKey32_of_len32 hc32, keyToBytes32_bytesToKey32_of_len32 hm32,
                blockToBytesLE_bytesToBlock_of_len16 hiv16, ptsTo_bytes32_split16 sret _ hc32,
                ptsTo_bytes32_split16 (sret + 0x20#64) _ hm32,
                show (okm.drop 64).take 16 = leBytes128 (word128OfBytesLE ((okm.drop 64).take 16) 0) by
                  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
                    List.take_of_length_le (by omega : ((okm.drop 64).take 16).length ≤ 16)],
                pure_eq_emp hsret84]
              simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc, BitVec.reduceAdd, ptsToU32]; sep_perm
            have hclean_a1 : (ptsToU32 a1 .full 1#32 ∗ ptsTo (a1 + 4#64) .full pad4 ∗
                ptsToU64 (a1 + 8#64) .full (BitVec.ofNat 64 seedCap) ∗ ptsToU64 (a1 + 16#64) .full seedPtr ∗
                ptsToU64 (a1 + 24#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
                ptsToU32 (a1 + 0x20#64) .full mkg.counter ∗ ptsTo (a1 + 0x24#64) .full tail52) ⊢ |==> ptsToUninit a1 0x58 := by
              dsimp only [ptsToU32, ptsToU64]
              sep_rw [AtomSep.ptsTo_uninit_of_full a1 (leBytes32 1#32), AtomSep.ptsTo_uninit_of_full (a1 + 4#64) pad4,
                AtomSep.ptsTo_uninit_of_full (a1 + 8#64) (leBytes64 (BitVec.ofNat 64 seedCap)),
                AtomSep.ptsTo_uninit_of_full (a1 + 16#64) (leBytes64 seedPtr),
                AtomSep.ptsTo_uninit_of_full (a1 + 24#64) (leBytes64 (BitVec.ofNat 64 mkg.seed.length)),
                AtomSep.ptsTo_uninit_of_full (a1 + 0x20#64) (leBytes32 mkg.counter),
                AtomSep.ptsTo_uninit_of_full (a1 + 0x24#64) tail52]
              simp only [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length, hp4, ht52]
              rw [ptsToUninit_add (addr := a1) (m := 4) (n := 84) (by decide),
                ptsToUninit_add (addr := a1 + 4#64) (m := 4) (n := 80) (by decide),
                ptsToUninit_add (addr := a1 + 4#64 + 4#64) (m := 8) (n := 72) (by decide),
                ptsToUninit_add (addr := a1 + 4#64 + 4#64 + 8#64) (m := 8) (n := 64) (by decide),
                ptsToUninit_add (addr := a1 + 4#64 + 4#64 + 8#64 + 8#64) (m := 8) (n := 56) (by decide),
                ptsToUninit_add (addr := a1 + 4#64 + 4#64 + 8#64 + 8#64 + 8#64) (m := 4) (n := 52) (by decide)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
            have hclean_a2 : (ptsToU64 a2 .full optW0 ∗ ptsToU64 (a2 + 8#64) .full optW1 ∗
                ptsToU64 (a2 + 16#64) .full optW2) ⊢ |==> ptsToUninit a2 24 := by
              dsimp only [ptsToU64]
              sep_rw [AtomSep.ptsTo_uninit_of_full a2 (leBytes64 optW0),
                AtomSep.ptsTo_uninit_of_full (a2 + 8#64) (leBytes64 optW1),
                AtomSep.ptsTo_uninit_of_full (a2 + 16#64) (leBytes64 optW2)]
              simp only [AtomSep.Pure.leBytes64_length]
              rw [ptsToUninit_add (addr := a2) (m := 8) (n := 16) (by decide), ptsToUninit_add (addr := a2 + 8#64) (m := 8) (n := 8) (by decide)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
            have hclean_ab :
                (ptsToU128 (ab 0) .full (word128OfBytesLE (okm.take 32) 0) ∗ ptsToU128 (ab 0 + 16#64) .full (word128OfBytesLE (okm.take 32) 16) ∗
                 ptsToU128 (ab 0 + 32#64) .full (word128OfBytesLE ((okm.drop 32).take 32) 0) ∗
                 ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE ((okm.drop 32).take 32) 16) ∗
                 ptsToU128 (ab 0 + 64#64) .full (word128OfBytesLE ((okm.drop 64).take 16) 0) ∗
                 ptsTo (ab 0 + 80#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 96#64) .full (leBytes128 0#128) ∗
                 ptsTo (ab 0 + 112#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 128#64) .full (leBytes128 0#128) ∗
                 ptsToUninit (ab 0 + 144#64) 80 ∗
                 ptsTo (ab 0 + 224#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
                 ptsTo (ab 0 + 240#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
                 ptsTo (ab 0 + 256#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
                 ptsTo (ab 0 + 272#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
                 ptsTo (ab 0 + 288#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 16) 0)) ∗
                 ptsToUninit (ab 0 + 304#64) 96) ⊢ |==> ptsToUninit (ab 0) 400 := by
              dsimp only [ptsToU128]
              have h1 := ptsTo_u128_5_bupd (ab 0) (word128OfBytesLE (okm.take 32) 0) (word128OfBytesLE (okm.take 32) 16)
                (word128OfBytesLE ((okm.drop 32).take 32) 0) (word128OfBytesLE ((okm.drop 32).take 32) 16)
                (word128OfBytesLE ((okm.drop 64).take 16) 0)
              have h2 := ptsTo_u128_4_bupd (ab 0 + 80#64) 0#128 0#128 0#128 0#128
              have h3 := ptsTo_u128_5_bupd (ab 0 + 224#64) (word128OfBytesLE (okm.take 32) 0) (word128OfBytesLE (okm.take 32) 16)
                (word128OfBytesLE ((okm.drop 32).take 32) 0) (word128OfBytesLE ((okm.drop 32).take 32) 16)
                (word128OfBytesLE ((okm.drop 64).take 16) 0)
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2 h3
              sep_rw [h1, h2, h3]
              rw [ptsToUninit_add (addr := ab 0) (m := 80) (n := 320) (by omega),
                ptsToUninit_add (addr := ab 0 + 80#64) (m := 64) (n := 256) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 80#64 + 64#64) (m := 80) (n := 176) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 80#64 + 64#64 + 80#64) (m := 80) (n := 96) (by bv_omega)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
            let DoneMem : SepProp :=
              MessageKeysAt sret .full (mkg.generateKeys F saltOut) ∗ ptsToUninit a1 0x58 ∗ ptsToUninit a2 24 ∗
              ptsToUninit (ab 0) 400 ∗ ptsTo roAddr .discarded whisperMessageKeys
            have hblk6 : IRReaches protoMsgKeyGenIR callees ab post 6 [] (DoneMem ∗ m.Heap physAvail slotsAvail)
                (tailPost := tPost) := by
              refine IRReaches.bupd_post ?_; ir_enter
              simp only [post, tPost, VDec.Lift.abiCallPostSret, spec0, baseSpec, mkgGenCoreSpec, DoneMem]
              refine Entails.trans ?_ (AtomSep.bupd_intro _)
              refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ physAvail))
              refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ slotsAvail))
              rw [pure_eq_emp ⟨Nat.le_refl _, Nat.le_refl _⟩]; sep_cancel
            have hblk3 : IRReaches protoMsgKeyGenIR callees ab post 3 [.i64 optW0, .i64 optW1]
                (DoneMem ∗ HkdfSaltMem saltPtr .full saltOpt ∗ saltDropRest ∗ m.Heap physAvail slotsAvail)
                (tailPost := tPost) := by
              rcases hsaltDrop with ⟨_, hw0, hsd⟩ | ⟨saltBs, saltCap, _, hsc1, hscLen, hsc63, hw1Ne, hw0, hsd⟩
              · ir_sep_apply (Entails.of_eq hsd)
                rcases hw0 with rfl | rfl <;>
                · ir_enter; ir_branch hlt
                  · exact IRReaches.conseq (by sep_perm) hblk6
                  · exfalso; revert hlt; decide
              · subst hw0
                ir_sep_apply (Entails.of_eq hsd)
                ir_enter; ir_branch hlt
                · exfalso
                  have hlt_eq : ((AtomSep.subPState (BitVec.ofNat 64 saltCap) 1#64).n !=
                      (AtomSep.subPState (BitVec.ofNat 64 saltCap) 1#64).v) = false := by
                    have hgen : ∀ x : BitVec 64, 1#64 ≤ x → x < 0x8000000000000000#64 →
                        ((AtomSep.subPState x 1#64).n != (AtomSep.subPState x 1#64).v) = false := by
                      intro x h1 h2; simp only [AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte]; bv_solve
                    exact hgen _ (by simp [BitVec.le_def]; omega) (by simp [BitVec.lt_def]; omega)
                  rw [hlt_eq] at hlt; exact Bool.noConfusion hlt
                · ir_enter
                  ir_sep_rw [AtomSep.ptsTo_uninit_of_full optW1 saltBs]
                  have hms : (ptsToUninit optW1 saltBs.length ∗ ptsToUninit (optW1 + BitVec.ofNat 64 saltBs.length) (saltCap - saltBs.length)) ⊢ ptsToUninit optW1 saltCap := by
                    conv_rhs => rw [show saltCap = saltBs.length + (saltCap - saltBs.length) by omega, ptsToUninit_add (by omega)]
                    exact Entails.rfl
                  ir_sep_apply hms
                  ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block optW1 saltCap physAvail slotsAvail m.freeStackNeed))
                  · ir_steps; exact IRReaches.conseq (by sep_perm) hblk6
                  · exact ⟨optW1, saltCap, rfl⟩
            ir_branch hsc0_br
            · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc, BitVec.reduceAdd, ptsToU32]
              ir_sep_apply hsret_pack; ir_sep_rw [hclean_a1, hclean_a2, hclean_ab]
              have hsc0 : seedCap = 0 := by simp only [beq_iff_eq] at hsc0_br; have := congrArg BitVec.toNat hsc0_br; bv_omega
              subst hsc0; have hnil : mkg.seed = [] := List.eq_nil_of_length_eq_zero (by omega)
              simp only [↓reduceIte, hnil, AtomSep.ptsTo_nil]
              exact IRReaches.conseq (by dsimp only [DoneMem]; sep_cancel) hblk3
            · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc, BitVec.reduceAdd, ptsToU32]
              ir_sep_apply hsret_pack; ir_sep_rw [hclean_a1, hclean_a2, hclean_ab]
              have hscNe : seedCap ≠ 0 := by intro h; subst h; simp at hsc0_br
              simp only [hscNe, ↓reduceIte]; ir_enter
              ir_sep_rw [AtomSep.ptsTo_uninit_of_full seedPtr mkg.seed]
              have hms : (ptsToUninit seedPtr mkg.seed.length ∗ ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length) (seedCap - mkg.seed.length)) ⊢ ptsToUninit seedPtr seedCap := by
                conv_rhs => rw [show seedCap = mkg.seed.length + (seedCap - mkg.seed.length) by omega, ptsToUninit_add (by omega)]
                exact Entails.rfl
              ir_sep_apply hms
              ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block seedPtr seedCap physAvail slotsAvail m.freeStackNeed))
              · ir_steps; exact IRReaches.conseq (by dsimp only [DoneMem]; sep_cancel) hblk3
              · exact ⟨seedPtr, seedCap, rfl⟩
          · exact ⟨ab 0 + 80#64, ab 0 + 224#64, ab 0, prk, rfl⟩
          · exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, by bv_omega, by bv_omega, by bv_omega, hroBnd, by decide, by omega⟩
        · exact ⟨ab 0 + 224#64, saltPtr, seedPtr, rfl⟩
        · exact ⟨rfl, hsaltRegs, rfl, rfl, by bv_omega, by bv_omega, by omega, hseed59⟩
      rcases hsalt_spec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨s32, rfl, rfl⟩
      · dsimp only [OptVecU8Own]; ir_exists optTail16; ir_pure_left ⟨_, ht16⟩
        have hsplit16 : optTail16 = leBytes64 (word64OfBytesLE optTail16 0) ++ leBytes64 (word64OfBytesLE optTail16 8) := by
          have h0 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := optTail16) (off := 0) (by omega)
          have h8 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := optTail16) (off := 8) (by omega)
          simp only [List.drop_zero] at h0
          rw [h0, h8, List.take_of_length_le (by simp [ht16] : (optTail16.drop 8).length ≤ 8), List.take_append_drop]
        conv in ptsTo (a2 + 8#64) .full optTail16 =>
          rw [hsplit16, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, show (a2 + 8#64) + 8#64 = a2 + 16#64 by bv_omega]
        exact IRReaches.conseq (by dsimp only [HkdfSaltMem, ptsToU64]; simp only [BitVec.add_assoc]; sep_perm)
          (hrun vecNoneNicheWord (word64OfBytesLE optTail16 0) (word64OfBytesLE optTail16 8) 0#64 emp
            (by rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide]; rfl) rfl
            (by rw [Option.map_none])
            (Or.inl ⟨rfl, Or.inl rfl, by simp [HkdfSaltMem]⟩))
      · dsimp only [OptVecU8Own, RustVecU8Own]; ir_exists saltCap; ir_exists saltPtr
        ir_pure_left ⟨_, hsaltLe, hsalt63, hsaltNe, hsaltBnd⟩
        simp only [↓reduceIte, List.length_nil, Nat.sub_zero, AtomSep.ptsTo_nil, BitVec.add_zero] at hsaltLe ⊢
        have harg0 : (if (BitVec.ofNat 64 saltCap + 1#64 == 0#64) = true then 0#64 else saltPtr) = saltPtr := by rw [cap_add1_ne_zero hsalt63]; rfl
        have hregs : HkdfSaltRegs saltPtr 0#64 saltPtr (some []) := ⟨rfl, hsaltNe, rfl, by simp; omega, by decide⟩
        by_cases hsc0 : saltCap = 0
        · subst hsc0; simp only [↓reduceIte]
          exact IRReaches.conseq (by dsimp only [HkdfSaltMem]; rw [AtomSep.ptsTo_nil]; simp only [BitVec.add_assoc]; sep_perm)
            (hrun 0#64 saltPtr 0#64 saltPtr emp harg0 hregs
              (by rw [Option.map_none]; exact hkdfExtractRawBytes_some_nil_eq_none F mkg.seed)
              (Or.inl ⟨rfl, Or.inr rfl, by simp [HkdfSaltMem, AtomSep.ptsTo_nil]⟩))
        · simp only [hsc0, ↓reduceIte]
          exact IRReaches.conseq (by dsimp only [HkdfSaltMem]; rw [AtomSep.ptsTo_nil]; simp only [BitVec.add_assoc]; sep_perm)
            (hrun (BitVec.ofNat 64 saltCap) saltPtr 0#64 saltPtr (ptsToUninit saltPtr saltCap ∗ m.Block saltPtr saltCap)
              harg0 hregs
              (by rw [Option.map_none]; exact hkdfExtractRawBytes_some_nil_eq_none F mkg.seed)
              (Or.inr ⟨[], saltCap, Or.inl ⟨rfl, rfl⟩, by omega, Nat.zero_le _, hsalt63, hsaltNe, rfl, by simp [HkdfSaltMem, AtomSep.ptsTo_nil]⟩))
      · dsimp only [OptVecU8Own, RustVecU8Own]; have hs32_len : s32.toList.length = 32 := s32.2
        ir_exists saltCap; ir_exists saltPtr; ir_pure_left ⟨_, hsalt32, hsalt63, hsaltNe, hsaltBnd⟩
        rw [hs32_len] at hsalt32 ⊢; have hne0 : saltCap ≠ 0 := by omega
        have harg0 : (if (BitVec.ofNat 64 saltCap + 1#64 == 0#64) = true then 0#64 else saltPtr) = saltPtr := by rw [cap_add1_ne_zero hsalt63]; rfl
        have hregs : HkdfSaltRegs saltPtr 32#64 saltPtr (some s32.toList) :=
          ⟨rfl, hsaltNe, by simp [hs32_len], by rw [hs32_len]; omega, by rw [hs32_len]; decide⟩
        exact IRReaches.conseq (by simp only [hne0, ↓reduceIte, HkdfSaltMem, BitVec.add_assoc]; sep_perm)
          (hrun (BitVec.ofNat 64 saltCap) saltPtr 32#64 saltPtr (ptsToUninit (saltPtr + 32#64) (saltCap - 32) ∗ m.Block saltPtr saltCap)
            harg0 hregs (by rw [Option.map_some])
            (Or.inr ⟨s32.toList, saltCap, Or.inr ⟨s32, rfl, rfl⟩, by omega, by rw [hs32_len]; exact hsalt32,
              hsalt63, hsaltNe, rfl, by dsimp only [HkdfSaltMem]; rw [hs32_len]⟩))
    cases hpack : VDec.Lift.packArgsSret 2 args with
    | none =>
      change IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsSret 2 args) ⌜False⌝ _ ∗ _) _
      rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
    | some _ =>
      rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsSret] at hpack
      cases v0 <;> try simp [VDec.Lift.packArgsSret] at hpack
      rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r1 with _ | ⟨v2, r2⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v2 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r2 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
      exact hmain _ _ _
  · apply AbiCallOk.of_exact_stack; intro rb0 _
    dsimp only [mkgGenCoreSpec, MessageKeyGeneratorOwn, RustVecU8Own]
    refine SessionClone0.reaches_pure_4th fun _ => ?_
    sym_open_inv as ⟨_, _, seedCap, seedPtr, _, _, _, _, _, hsLe, _, _, _⟩
    have hne : mkg.seed ≠ [] := fun h => hseed59 (by simp [h])
    have hsc0 : seedCap ≠ 0 := by intro h; subst h; exact hne (List.eq_nil_of_length_eq_zero (by omega))
    simp only [hsc0, ↓reduceIte]
    refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.rfl) (Reaches_ptsTo_va_bound hne fun hva => ?_)
    exfalso; have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega

/-- Core `.seed g` proof for `MessageKeyGenerator::generate_keys` from `ProtocolMkgGenCtx` (`0-sorry`). -/
theorem message_key_gen_generate_keys_atom_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt physAvail slotsAvail stackNeed) :=
  mkg_generate_keys_core m F mkgPtr optKeyPtr sretPtr mkg (salt.map List.Vector.toList) salt
    (match salt with | none => Or.inl ⟨rfl, rfl⟩ | some s32 => Or.inr (Or.inr ⟨s32, rfl, rfl⟩))
    physAvail slotsAvail stackNeed hstack hpl hmkg hcrypto hrt hm hextCrypto hmemset

/-- Core `.seed g` proof for `MessageKeyGenerator::generate_keys` (`0-sorry`). -/
theorem message_key_gen_generate_keys_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt physAvail slotsAvail stackNeed) :=
  message_key_gen_generate_keys_atom_of_ctx_ok m F mkgPtr optKeyPtr sretPtr mkg salt
    physAvail slotsAvail stackNeed hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen)
    hcrypto hrt hm hextCrypto hmemset

/-- `MessageKeyGenerator::generate_keys` when `pqKeyOpt = some []` from `ProtocolMkgGenCtx` (`0-sorry`). -/
theorem message_key_gen_generate_keys_some_nil_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysSomeNilCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg physAvail slotsAvail stackNeed) := by
  unfold mkgGenerateKeysSym; rw [hpl.sym_45]
  exact mkg_generate_keys_core m F mkgPtr optKeyPtr sretPtr mkg (some []) none
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) physAvail slotsAvail stackNeed hstack hpl hmkg hcrypto hrt hm hextCrypto hmemset

/-- `MessageKeyGenerator::generate_keys` when `pqKeyOpt = some []` (`0-sorry`). -/
theorem message_key_gen_generate_keys_some_nil_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysSomeNilCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg physAvail slotsAvail stackNeed) :=
  message_key_gen_generate_keys_some_nil_sym_of_ctx_ok m F mkgPtr optKeyPtr sretPtr mkg
    physAvail slotsAvail stackNeed hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen)
    hcrypto hrt hm hextCrypto hmemset

theorem message_key_gen_generate_keys_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt physAvail slotsAvail stackNeed) := by
  unfold messageKeyGenGenerateKeysSym mkgGenerateKeysSym; rw [hpl.sym_45]
  exact message_key_gen_generate_keys_atom_of_ctx_ok m F mkgPtr optKeyPtr sretPtr mkg salt
    physAvail slotsAvail stackNeed hstack hpl hmkg hcrypto hrt hm hextCrypto hmemset

theorem message_key_gen_generate_keys_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt physAvail slotsAvail stackNeed) :=
  message_key_gen_generate_keys_sym_of_ctx_ok m F mkgPtr optKeyPtr sretPtr mkg salt
    physAvail slotsAvail stackNeed hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen)
    hcrypto hrt hm hextCrypto hmemset

end LibsignalBinary.Proofs.Protocol.RatchetKeys3

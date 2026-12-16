/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e

/-!
# Mutant `Synthetic/Bug04` (`synthetic-keep-opk`) Stage 2 (`process_prekey_impl`)

Verifies the happy-path `process_prekey_impl` execution (`+0x0d9c -> +0x152c`) for
`Synthetic/Bug04` (`synthetic-keep-opk`): `get_signed_pre_key`, `get_kyber_pre_key`,
dummy `"missing pq ciphertext"` error alloc+drop, `get_pre_key`, `get_identity_key_pair`,
`IdentityKey::is_same_account`, `initialize_bob_session`, `get_local_registration_id`,
`SessionRecord::promote_state`, `drop_glue<process_prekey_impl>`, and `pko20` staging.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Qp Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_elim sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left
  pure_sepConj_intro_left sepImp_intro ptsTo_append ptsTo_split_own ptsTo_agree extract_pers
)
open AtomSep.ObjLink (CodeAtomLoaded RODataAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey IdentityKey KeyPair)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure PreKeyRecord)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimePlacement RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord RustBoxSliceOwn RustVecU8Own
  PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt IdentityKeyPairAt KemKeyPairOwn
  PreKeyRecordOwn ProtoSessionData SessionStructureOwn SessionRecordRawOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes CliAddressOwn SignedPreKeyRecordStructureOwn OptPreKeyIdAt OptKeyPairAt
  OptKyberPayloadOwn PreKeySignalMessageOwn RecipientParamsOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  signedPreKeyStoreVtAtom getSignedPreKeyFutVtAtom getKyberPreKeyFutVtAtom
  getPreKeyFutVtAtom getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  StoresTraitVtablesLoaded noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30
  DirValidRead SpkFileBounded signedPreKeysDirBytes oneTimePreKeysDirBytes
  oneTimeKyberDirBytes lastResortKyberDirBytes idKeyPairFileBytes regIdFileBytes
  evalGetSignedPreKey evalGetKyberPreKey evalGetPreKey evalGetIdentityKeyPair
  evalGetLocalRegId PollReadySignedPreKeyResultOwn PollReadyPreKeyResultOwn
  PollReadyIdentityKeyPairResultOwn PollReadyU32ResultOwn
  BoxedFuture16SelfOwn BoxedFuture16IdOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed16IdTraitSpec
  getSignedPreKeySpec getKyberPreKeySpec getPreKeySpec
  getIdentityKeyPairSpec getLocalRegistrationIdSpec
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  getSignedPreKeyPollSpec getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  getKyberPreKeyPollSpec getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
  getPreKeyPollSpec getPreKeyPollSpec_frameX16 getPreKeyPollSpec_frameX30
  getIdentityKeyPairPollSpec getIdentityKeyPairPollSpec_frameX16
  getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdPollSpec getLocalRegistrationIdPollSpec_frameX16
  getLocalRegistrationIdPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  curveKeyPairDecode CurveKeyPairSerdeResultOwn SessionStructureResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemKeyPairOpt isSameAccountBool
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  preKeyRecordKeyPairSpec_frameX16 preKeyRecordKeyPairSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  pure_eq_emp ptsToU64_pair_eq reloc_sessionStructure reaches_forget_reloc
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reloc_idKey reloc_keyPair relocHead_sessionStructure
  reaches_materialize_uninit reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn
  boxedFut16Self_to_raw boxedFut16Id_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs simdV10To15Eq_upd)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (reaches_forget_at)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields sepImp_mp_swap
  reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt
  neg1_add1_ne_zero neg2_add2_ne_zero
  evalBitfield_bfi_8_56 evalBitfield_bfi_32_32 orr_lo32_hi32
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  MdpPko20Match pair32_word64_bytes pko20_words reaches_bind_framed
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 obtain_bytes7 cap64_not_niche VecTailOwn OptBlockOwn
  unpack_vecU8_full reaches_forget_vec_to_opt rustBoxSlice_ptr_lens split_kp_sret_1
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e (
  split_ptsTo32_dq leBytes128_pair32_eq leBytes128_drop16_eq readSlice_0_32
  reloc_kemKeyPair reloc_optKeyPair split_ptsTo65_qwords4_u8
  pksm_lens_bob reaches_forget_recipientParams_keep_kem
  word128_leBytes128_pair_0 word128_leBytes128_pair_16
)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  memcpy_uninit_of_code reaches_with_sub liftSubSymOk liftSubAtomOk
)
open BugInjection.Proofs.Computational.PrekeyReject.MdpKit (
  mdp_vt_get_spk mdp_vt_get_kpk mdp_vt_get_opk mdp_vt_get_id_kp mdp_vt_get_local_reg
  mdp_with_maxLog mdp_rodata_sub_ent pack_dummy_spe_21 mdp_simd_after_call
  kemKeyPairHeapAfter_eq_some sessionStructure_regIds_lens split_tail36
  readSlice8_u32_pair word32_u32_pair_0 word32_u32_pair_4 zero_or_zext64_trunc32
  repack_pksm_own split_ptsTo32_u64s split_ptsTo336_head48
  pack_curveKeyPairSerde_ok pack_optKyberPayload_some mdp_dup_sub
  reaches_cond_dealloc_sub reaches_cond_dealloc_slot
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Atoms (
  bug04MdpAtom bug04DropSpeAtom bug04DropSpeJtAtom bug04DropPpiAtom
  bug04Cst16Off30Atom bug04Lanon89Atom
  b04Win0680Atom b04Win0680Atom_ok b04Win0840Atom b04Win0840Atom_ok
  b04Win0928Atom b04Win0928Atom_ok b04Win0aa0Atom b04Win0aa0Atom_ok
  b04Win0c7cAtom b04Win0c7cAtom_ok b04Win0c9cAtom b04Win0c9cAtom_ok
  b04Win0d9cAtom b04Win0d9cAtom_ok b04Win0f6cAtom b04Win0f6cAtom_ok
  b04Win11f8Atom b04Win11f8Atom_ok b04Win1364Atom b04Win1364Atom_ok
  b04Win1488Atom b04Win1488Atom_ok b04Win350cAtom b04Win350cAtom_ok
)
open BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey1 (
  B04MdpArgsValid B04PpiEnv b04_drop_ppi_ok b04_drop_spe_val_ok
  b04_cst16_off30_bytes_eq b04_lanon89_bytes_len
)

attribute [local irreducible] mallocPhysCost mallocSlotsCost RuntimeLoadedCtx

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
  getPreKeyPollSpec_frameX16 getPreKeyPollSpec_frameX30
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  preKeyRecordKeyPairSpec_frameX16 preKeyRecordKeyPairSpec_frameX30
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 word128_leBytes128_pair_0 word128_leBytes128_pair_16
  readSlice8_u32_pair word32_u32_pair_0 word32_u32_pair_4

/-! ## 1. Bug04-Specific Borrow, Packing, & Lens Helpers -/

private theorem b04_own_half_ne_full : Dfrac.own Qp.half ≠ Dfrac.full := by
  intro h
  have hq : Qp.half.val = Qp.full.val :=
    congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
  dsimp only [Qp.half, Qp.full] at hq; grind

private theorem b04_ptsTo_half_split (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) := by
  change ptsTo addr (.own Qp.full) bs = _; rw [Qp.full_eq_half_add_half, ptsTo_split_own]

private theorem b04_ptsTo_half_merge_agree {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length = bs2.length) :
    (ptsTo addr (.own Qp.half) bs1 ∗ ptsTo addr (.own Qp.half) bs2) ⊢
      ⌜bs1 = bs2⌝ ∗ ptsTo addr .full bs2 := by
  refine Entails.trans (extract_pers (ptsTo_agree hlen)) (pure_sepConj_elim_left fun heq => ?_)
  subst heq; refine pure_sepConj_intro_left rfl ?_; rw [b04_ptsTo_half_split]; exact Entails.rfl

private theorem b04_ptsToU64_half_merge_agree {addr w1 w2 : BitVec 64} :
    (ptsToU64 addr (.own Qp.half) w1 ∗ ptsToU64 addr (.own Qp.half) w2) ⊢
      ⌜w1 = w2⌝ ∗ ptsToU64 addr .full w2 := by
  unfold ptsToU64
  refine Entails.trans (b04_ptsTo_half_merge_agree (by simp)) (pure_sepConj_elim_left fun heq => ?_)
  exact pure_sepConj_intro_left
    (by simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
      congrArg (fun bs => word64OfBytesLE bs 0) heq) Entails.rfl

private def B04PreKeyRecHalf (block : BitVec 64 → Nat → SepProp) (recPtr : BitVec 64)
    (capPub : Nat) (pubPtr : BitVec 64) (pubBs : List (BitVec 8))
    (capPriv : Nat) (privPtr : BitVec 64) (privBs : List (BitVec 8))
    (opkId : BitVec 32) (pad4 : List (BitVec 8)) : SepProp :=
  ptsToU64 recPtr (.own Qp.half) (BitVec.ofNat 64 capPub) ∗
  ptsToU64 (recPtr + 8#64) (.own Qp.half) pubPtr ∗
  ptsToU64 (recPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 pubBs.length) ∗
  ptsTo pubPtr (.own Qp.half) pubBs ∗ VecTailOwn block pubPtr pubBs.length capPub ∗
  ptsToU64 (recPtr + 24#64) (.own Qp.half) (BitVec.ofNat 64 capPriv) ∗
  ptsToU64 (recPtr + 32#64) (.own Qp.half) privPtr ∗
  ptsToU64 (recPtr + 40#64) (.own Qp.half) (BitVec.ofNat 64 privBs.length) ∗
  ptsTo privPtr (.own Qp.half) privBs ∗ VecTailOwn block privPtr privBs.length capPriv ∗
  ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4)

private theorem b04_vec_borrow_half (block : BitVec 64 → Nat → SepProp)
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs) ⊢
      RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
      ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr (.own Qp.half) bs := by
  dsimp only [ptsToU64]
  rw [b04_ptsTo_half_split hdrPtr, b04_ptsTo_half_split (hdrPtr + 8#64),
      b04_ptsTo_half_split (hdrPtr + 16#64), b04_ptsTo_half_split bufPtr]
  have hbody : ptsTo bufPtr (.own Qp.half) bs =
      (if cap = 0 then emp else ptsTo bufPtr (.own Qp.half) bs ∗
        (if Dfrac.own Qp.half = Dfrac.full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp)) := by
    cases cap with
    | zero =>
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, AtomSep.ptsTo_nil]
    | succ c => simp only [Nat.succ_ne_zero, ↓reduceIte, b04_own_half_ne_full, sepConj_emp]
  have hpack : (ptsTo hdrPtr (.own Qp.half) (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (hdrPtr + 8#64) (.own Qp.half) (leBytes64 bufPtr) ∗
      ptsTo (hdrPtr + 16#64) (.own Qp.half) (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr (.own Qp.half) bs) ⊢ RustVecU8Own block hdrPtr (.own Qp.half) bs := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    rw [pure_eq_emp ⟨hhdr, hle, hc63, hne, hbnd⟩, emp_sepConj, ← hbody]
    dsimp only [ptsToU64]; sep_perm
  exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack)

private theorem b04_reaches_vec_unborrow_to_opt {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    {post : BitVec 64 → SepProp} (hle : bs.length ≤ cap) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hperm : P ⊢ (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
      ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr (.own Qp.half) bs ∗ VecTailOwn block bufPtr bs.length cap) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit hdrPtr 24 ∗ OptBlockOwn block bufPtr cap ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [RustVecU8Own]
  sym_open_inv as ⟨cap', bufPtr', _, hle', _, _, _⟩
  have hbody : (if cap' = 0 then emp else ptsTo bufPtr' (.own Qp.half) bs ∗
      (if Dfrac.own Qp.half = Dfrac.full then
        ptsToUninit (bufPtr' + BitVec.ofNat 64 bs.length) (cap' - bs.length) ∗ block bufPtr' cap'
      else emp)) = ptsTo bufPtr' (.own Qp.half) bs := by
    cases cap' with
    | zero =>
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, AtomSep.ptsTo_nil]
    | succ c => simp only [Nat.succ_ne_zero, ↓reduceIte, b04_own_half_ne_full, sepConj_emp]
  rw [hbody]
  sep_rw [b04_ptsToU64_half_merge_agree (addr := hdrPtr) (w1 := BitVec.ofNat 64 cap')
    (w2 := BitVec.ofNat 64 cap)]
  sep_rw [b04_ptsToU64_half_merge_agree (addr := hdrPtr + 8#64) (w1 := bufPtr') (w2 := bufPtr)]
  sep_rw [b04_ptsToU64_half_merge_agree (addr := hdrPtr + 16#64)
    (w1 := BitVec.ofNat 64 bs.length) (w2 := BitVec.ofNat 64 bs.length)]
  refine Reaches.assert_pure (φ := bufPtr' = bufPtr) (by sep_cancel) fun hptr => ?_; subst hptr
  sep_rw [b04_ptsTo_half_merge_agree (addr := bufPtr') (bs1 := bs) (bs2 := bs) rfl]
  mdp_forget_u64s hdrPtr [_, _, _]
  exact reaches_forget_vec_to_opt block bufPtr' bs cap hle hbnd
    (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_cancel) hk)

private theorem b04_preKeyRecord_borrow_half (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) {capPub capPriv : Nat} {pubPtr privPtr : BitVec 64}
    {pubBs privBs pad4 : List (BitVec 8)} {opkId : BitVec 32}
    (hrec : recPtr.toNat + 56 ≤ 2 ^ 64) (hl4 : pad4.length = 4)
    (hpub_le : pubBs.length ≤ capPub) (hcapPub63 : capPub < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpub_bnd : pubPtr.toNat + capPub ≤ 2 ^ 64)
    (hpriv_le : privBs.length ≤ capPriv) (hcapPriv63 : capPriv < 2 ^ 63)
    (hpriv_ne : privPtr ≠ 0#64) (hpriv_bnd : privPtr.toNat + capPriv ≤ 2 ^ 64) :
    (ptsToU64 recPtr .full (BitVec.ofNat 64 capPub) ∗ ptsToU64 (recPtr + 8#64) .full pubPtr ∗
      ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 pubBs.length) ∗
      ptsTo pubPtr .full pubBs ∗ VecTailOwn block pubPtr pubBs.length capPub ∗
      ptsToU64 (recPtr + 24#64) .full (BitVec.ofNat 64 capPriv) ∗
      ptsToU64 (recPtr + 32#64) .full privPtr ∗
      ptsToU64 (recPtr + 40#64) .full (BitVec.ofNat 64 privBs.length) ∗
      ptsTo privPtr .full privBs ∗ VecTailOwn block privPtr privBs.length capPriv ∗
      ptsTo (recPtr + 48#64) .full (leBytes32 opkId ++ pad4)) ⊢
      PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId ∗
      B04PreKeyRecHalf block recPtr capPub pubPtr pubBs capPriv privPtr privBs opkId pad4 := by
  have hv1 := b04_vec_borrow_half block (hdrPtr := recPtr) (by omega) hpub_le hcapPub63
    hpub_ne hpub_bnd
  have hv2 := b04_vec_borrow_half block (hdrPtr := recPtr + 24#64) (by bv_omega) hpriv_le
    hcapPriv63 hpriv_ne hpriv_bnd
  rw [b04_ptsTo_half_split (recPtr + 48#64) (leBytes32 opkId ++ pad4)]
  have hid_sp : ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4) =
      (ptsToU32 (recPtr + 48#64) (.own Qp.half) opkId ∗ ptsTo (recPtr + 52#64) (.own Qp.half) pad4) := by
    have hp := ptsTo_append (addr := recPtr + 48#64) (dq := .own Qp.half)
      (bs1 := leBytes32 opkId) (bs2 := pad4) (by simp [hl4])
    dsimp only [ptsToU32]
    simpa only [show (leBytes32 opkId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using hp
  have hpack : (RustVecU8Own block recPtr (.own Qp.half) pubBs ∗
      RustVecU8Own block (recPtr + 24#64) (.own Qp.half) privBs ∗
      ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4)) ⊢
      PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId := by
    rw [hid_sp]; unfold PreKeyRecordOwn; refine Entails.trans ?_ (sepExists_intro _ pad4)
    rw [pure_eq_emp ⟨hrec, hl4⟩, emp_sepConj]; sep_perm
  unfold B04PreKeyRecHalf; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv2 ⊢
  sep_rw [hv1]; sep_rw [hv2]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack)

private theorem b04_reaches_preKeyRecord_unborrow {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} (block : BitVec 64 → Nat → SepProp) (recPtr : BitVec 64)
    {capPub capPriv : Nat} {pubPtr privPtr : BitVec 64}
    {pubBs privBs pad4 : List (BitVec 8)} {opkId : BitVec 32} {post : BitVec 64 → SepProp}
    (hl4 : pad4.length = 4) (hpub_le : pubBs.length ≤ capPub)
    (hpub_bnd : pubPtr.toNat + capPub ≤ 2 ^ 64) (hpriv_le : privBs.length ≤ capPriv)
    (hpriv_bnd : privPtr.toNat + capPriv ≤ 2 ^ 64)
    (hperm : P ⊢ (PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId ∗
      B04PreKeyRecHalf block recPtr capPub pubPtr pubBs capPriv privPtr privBs opkId pad4) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit recPtr 56 ∗ OptBlockOwn block pubPtr capPub ∗
      OptBlockOwn block privPtr capPriv ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [PreKeyRecordOwn, B04PreKeyRecHalf]
  sym_open_inv as ⟨pad4', _, hl4'⟩
  have hid_jn : (ptsToU32 (recPtr + 48#64) (.own Qp.half) opkId ∗
      ptsTo (recPtr + 52#64) (.own Qp.half) pad4') =
      ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4') := by
    have hp := (ptsTo_append (addr := recPtr + 48#64) (dq := .own Qp.half)
      (bs1 := leBytes32 opkId) (bs2 := pad4') (by simp [hl4'])).symm
    dsimp only [ptsToU32]
    simpa only [show (leBytes32 opkId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using hp
  sep_rw [Entails.of_eq hid_jn]
  sep_rw [b04_ptsTo_half_merge_agree (addr := recPtr + 48#64) (bs1 := leBytes32 opkId ++ pad4')
    (bs2 := leBytes32 opkId ++ pad4) (by simp [hl4, hl4'])]
  refine b04_reaches_vec_unborrow_to_opt block recPtr pubPtr capPub pubBs hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine b04_reaches_vec_unborrow_to_opt block (recPtr + 24#64) privPtr capPriv privBs
    hpriv_le hpriv_bnd (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (recPtr + 48#64) 8 ?_ (hlen := by simp [hl4])
  mdp_merge_uninit recPtr [24, 24, 8]
  exact Reaches.mono_pre (by sep_cancel) hk

private theorem b04_pack_recipientParams (block : BitVec 64 → Nat → SepProp)
    (futPtr ctPtr : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (ourSpkKp : KeyPair) (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec : List (BitVec 8)) (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (pad6 : List (BitVec 8)) (hfut_lt : futPtr.toNat + 0x7c0 ≤ 2 ^ 64) (hl6 : pad6.length = 6) :
    (ptsTo (futPtr + 0x640#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo (futPtr + 0x660#64) .full ourIdSk.bytes.toList ∗
      ptsTo (futPtr + 0x680#64) .full ourSpkKp.publicKey.bytes.toList ∗
      ptsTo (futPtr + 0x6a0#64) .full ourSpkKp.privateKey.bytes.toList ∗
      ptsTo (futPtr + 0x6c0#64) .full theirIk.publicKey.bytes.toList ∗
      ptsTo (futPtr + 0x6e0#64) .full theirEk.bytes.toList ∗
      KemKeyPairOwn block (futPtr + 0x700#64) .full kpkPub kpkSec ∗
      ptsToU64 (futPtr + 0x720#64) .full (ctPtr + 0x90#64) ∗
      OptKeyPairAt (futPtr + 0x728#64) .full ourOpkKp ∗
      ptsTo (futPtr + 0x769#64) .full [BitVec.truncate 8 (if selfSess then 1#64 else 0#64)] ∗
      ptsTo (futPtr + 0x76a#64) .full pad6) ⊢
      RecipientParamsOwn block (futPtr + 0x640#64) (ctPtr + 0x90#64) .full
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
  have hsb : BitVec.truncate 8 (if selfSess then 1#64 else 0#64) = if selfSess then 1#8 else 0#8 := by
    cases selfSess <;> rfl
  rw [hsb]; unfold RecipientParamsOwn; refine Entails.trans ?_ (sepExists_intro _ pad6)
  dsimp only [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt, ptsToU8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  repeat rw [pure_eq_emp (by first | exact ⟨by bv_omega, hl6⟩ | bv_omega)]
  simp only [emp_sepConj]; sep_perm

private theorem b04_pksm_pko_some_lens (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64)
    (dqCt : Dfrac) (pm : PreKeySignalMessage) (kp : KyberPayload) (opkId : BitVec 32)
    (innerAddrs : Option (List (BitVec 8)))
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = some opkId) :
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ kpCtPtr : BitVec 64, ⌜kpCtPtr ≠ 0#64⌝ ∗
        ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 1#32 ++ leBytes32 opkId) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ((ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 1#32 ++ leBytes32 opkId) ∗
          ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
          ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
          ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId) -∗
          PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs) := by
  unfold PreKeySignalMessageOwn; rw [hkp, hopk]
  dsimp only [OptPreKeyIdAt, OptKyberPayloadOwn]
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h248, hl7⟩ => ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun pad4 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ctPtr + 0x78#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
      (⌜(ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
      (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗ _))) ?_
  refine pure_sepConj_elim_left fun h78 => pure_sepConj_elim_left fun ⟨h24, hl4⟩ => ?_
  refine Entails.trans (sepConj_mono_left _ (rustBoxSlice_ptr_lens block (ctPtr + 0x90#64) dqCt
    kp.ciphertext)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun kpCtPtr => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hne => ?_
  have hm78 := (ptsTo_append (addr := ctPtr + 0x78#64) (dq := dqCt)
    (bs1 := leBytes32 1#32) (bs2 := leBytes32 opkId) (by simp)).symm
  have h78_eq : (ptsToU32 (ctPtr + 0x78#64) dqCt 1#32 ∗ ptsToU32 ((ctPtr + 0x78#64) + 4#64) dqCt opkId) =
      ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 1#32 ++ leBytes32 opkId) := by
    dsimp only [ptsToU32]; simpa only [show (leBytes32 1#32).length = 4 from rfl] using hm78
  refine Entails.trans ?_ (sepExists_intro _ kpCtPtr)
  rw [pure_eq_emp hne, emp_sepConj, show (ctPtr + 0x90#64) + 16#64 = ctPtr + 0xa0#64 by bv_omega]
  let Rest := SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
    (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗ RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ∗
    ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
    PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
    IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
    ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dqCt pad7
  refine Entails.trans (by dsimp only [Rest]; rw [← h78_eq]; sep_perm :
      _ ⊢ ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 1#32 ++ leBytes32 opkId) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))))
  dsimp only [Rest]; rw [← h78_eq]
  sep_rw [sepImp_mp_swap (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr)
    (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext)]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨h248, hl7⟩, emp_sepConj, pure_eq_emp h78, emp_sepConj,
      pure_eq_emp ⟨h24, hl4⟩, emp_sepConj]; sep_perm

private theorem b04_pack_pko20_some (p : BitVec 64) (opkId kpPreKeyId spkId : BitVec 32)
    (w28 : BitVec 64) (hw28 : w28 = (1#32).zeroExtend 64 ||| (opkId.zeroExtend 64 <<< 32)) :
    let pko20 : List (BitVec 8) :=
      leBytes32 1#32 ++ (leBytes32 opkId ++ (leBytes32 1#32 ++
        (leBytes32 kpPreKeyId ++ leBytes32 spkId)))
    MdpPko20Match (some (kpPreKeyId, spkId)) (some opkId) pko20 ∧
    (ptsTo p .full (leBytes64 w28) ∗
      ptsTo (p + 8#64) .full (leBytes64 ((1#32).zeroExtend 64 ||| (kpPreKeyId.zeroExtend 64 <<< 32))) ∗
      ptsTo (p + 16#64) .full (leBytes32 spkId)) = ptsTo p .full pko20 := by
  intro pko20
  have ⟨hl, hw0, hw1, hw2, hw3, hw4⟩ := pko20_words 1#32 opkId 1#32 kpPreKeyId spkId
  have hp0 := pair32_word64_bytes 1#32 opkId
  have hp1 := pair32_word64_bytes 1#32 kpPreKeyId
  refine ⟨⟨hl, ⟨hw0, hw1⟩, hw2, hw3, hw4⟩, ?_⟩
  rw [hw28, hp0.2.2, hp1.2.2]
  have h12 := ptsTo_append (addr := p + 8#64) (dq := .full)
    (bs1 := leBytes32 1#32 ++ leBytes32 kpPreKeyId) (bs2 := leBytes32 spkId) (by simp)
  rw [show (leBytes32 1#32 ++ leBytes32 kpPreKeyId).length = 8 by simp,
      show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega] at h12
  have h01 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 1#32 ++ leBytes32 opkId)
    (bs2 := (leBytes32 1#32 ++ leBytes32 kpPreKeyId) ++ leBytes32 spkId) (by simp)
  rw [show (leBytes32 1#32 ++ leBytes32 opkId).length = 8 by simp,
      show p + BitVec.ofNat 64 8 = p + 8#64 by bv_omega] at h01
  rw [← h12, ← h01]; simp only [pko20, List.append_assoc]

/-! ## 2. Stage 2a: `get_signed_pre_key` & `get_kyber_pre_key` Launch (`+0x0d9c -> +0x0840`) -/

/-- Copies `ourSpkKp` from `spF + 0xa81` (`CurveKeyPairSerdeResultOwn`) to `a.futPtr + 0x380`
(`b04Win11f8Atom + 0x00..0x6c`). -/
private theorem b04_copy_spk_11f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded b04Win11f8Atom
      (shiftAtomPl pl bug04MdpAtom.id b04Win11f8Atom.id 0x11f8) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 r : MachineRegs) (spF : BitVec 64)
    (ourSpkKp : KeyPair) (ha : B04MdpArgsValid a) (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_27 : r.x27 = spF + 0x920#64)
    (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug04MdpAtom.id b04Win11f8Atom.id 0x11f8
    Reaches onExit (plS.atomAddr b04Win11f8Atom.id)
      ((CodeAtomLoaded b04Win11f8Atom plS ∗ ctx) ∗ regsOwn r ∗
        CurveKeyPairSerdeResultOwn m.Block (spF + 0xa80#64) .full (.ok ourSpkKp) ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 1 ∗
        ptsToUninit (spF + 0x920#64) 7 ∗ ptsToUninit (a.futPtr + 0x380#64) 64)
      (fun pc' => ⌜pc' = plS.atomAddr b04Win11f8Atom.id + 0x6c#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = a.futPtr + 0x380#64 ∧
          r'.x21 = r.x21 ∧ r'.x22 = r.x22 ∧ r'.x25 = r.x25 ∧ r'.x26 = r.x26 ∧
          r'.x27 = spF + 0x920#64 ∧ r'.x28 = r.x28 ∧ r'.x29 = r.x29 ∧
          SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 1 ∗
        ptsToUninit (spF + 0x920#64) 7 ∗ ptsToUninit (spF + 0xa80#64) 72) := by
  dsimp only
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have _ := hspF_al
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ :=
    split_kp_sret_1 (spF + 0xa80#64) (a.futPtr + 0x380#64) ourSpkKp (by bv_omega)
  refine reaches_apply_sub hsp_kp (by sep_frame; exact Entails.rfl) ?_
  mdp_split_uninit (a.futPtr + 0x380#64) [7, 16, 16, 16, 8, 1]
  refine reaches_materialize_uninit (spF + 0x920#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (a.futPtr + 0x380#64) 7 (by sep_frame; exact Entails.rfl) fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr, x27 := spF + 0x920#64 }
    (hsp := hr_sp) (h19 := hr_19) (h27 := hr_27)]
  sym_steps to 0x6c
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64,
    leBytes32_word32_4, List.take, List.drop]
  have hsp397 := (ptsToU64_pair_eq (a.futPtr + 0x397#64) wMid2 wMid3).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp397; sep_rw [Entails.of_eq hsp397]
  refine reaches_apply_sub hfold_kp
    (by dsimp only [ptsToU8, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  mdp_forget [(spF + 0x3d0#64, 8), (spF + 0x3d8#64, 1), (spF + 0x920#64, 7),
    (spF + 0xa80#64, 8), (spF + 0xa88#64, 16), (spF + 0xa98#64, 8), (spF + 0xaa0#64, 8),
    (spF + 0xaa8#64, 16), (spF + 0xab8#64, 8), (spF + 0xac0#64, 1)]
  refine reaches_forget_at (spF + 0xac1#64) 7 ?_ (hlen := hl7K)
  mdp_merge_uninit (spF + 0xa80#64) [8, 16, 8, 8, 16, 8, 1, 7]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-- Stage 2a (`+0x0d9c -> +0x0840`): `get_signed_pre_key`, `curve::KeyPair::from_public_and_private`,
copies SPK to `a.futPtr + 0x380`, frees SPK record buffers, and launches `get_kyber_pre_key`. -/
theorem b04_stage2a_spk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rD9c : MachineRegs} {rem pa sa : Nat} {dqCt dqSpk dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chSpk : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa : mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16 ≤ pa)
    (hsa : mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16 ≤ sa)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hr_sp : rD9c.sp = rb0.sp - 0xcd0#64) (hr_8 : rD9c.x8 = a.ctPtr) (hr_19 : rD9c.x19 = a.futPtr)
    (hr_20 : rD9c.x20 = pl.atomAddr signedPreKeyStoreVtAtom.id)
    (hr_22 : rD9c.x22 = a.signedPreKeyStorePtr)
    (hr_27 : rD9c.x27 = (rb0.sp - 0xcd0#64) + 0x920#64)
    (hr_29 : rD9c.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rD9c)
    (hcont : ∀ (kpkFut : BitVec 64) (r840 : MachineRegs) (pa' sa' : Nat),
      r840.sp = rb0.sp - 0xcd0#64 → r840.x0 = kpkFut →
      r840.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id → r840.x19 = a.futPtr →
      r840.x20 = a.futPtr + 0x380#64 → r840.x23 = a.futPtr + 0x4da#64 →
      r840.x25 = a.pollSretPtr → r840.x26 = a.futPtr + 0x378#64 →
      r840.x28 = a.cxPtr → r840.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r840 →
      pa - (mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16) ≤ pa' →
      sa - (mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0840#64)
        (ctx ∗ regsOwn r840 ∗ StackBelow spF rem ∗ B04PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
          ptsToUninit (a.futPtr + 0x3c0#64) 0x20 ∗
          ptsToUninit (a.futPtr + 0x470#64) 0x69 ∗
          ptsToU8 (a.futPtr + 0x4d9#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4db#64) 5 ∗
          ptsToU64 (a.futPtr + 0x4e0#64) .full kpkFut ∗
          ptsToU64 (a.futPtr + 0x4e8#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x4f0#64) 0x2d0 ∗
          BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          openatCap ∗ fsEntries dqFs entries ∗
          ptsToUninit (spF + 8#64) 0x98 ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
          ptsToUninit (spF + 0xa8#64) 0x10 ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x378#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0d9c#64)
      (ctx ∗ regsOwn rD9c ∗ StackBelow spF rem ∗ B04PpiEnv pl a ∗
        ptsToUninit (a.futPtr + 0x380#64) 0x60 ∗
        ptsToUninit (a.futPtr + 0x470#64) 0x69 ∗
        ptsToU8 (a.futPtr + 0x4d9#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4db#64) 0x2e5 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        openatCap ∗ fsEntries dqFs entries ∗
        ptsToUninit (spF + 8#64) 0x98 ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
        ptsToUninit (spF + 0xa8#64) 0x10 ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x378#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_88 : (spF + 0x3d0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have ha80_72 : (spF + 0xa80#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  mdp_split_uninit (a.futPtr + 0x380#64) [64, 0x20]
  mdp_split_uninit (a.futPtr + 0x4db#64) [5, 8, 8, 0x2d0]
  mdp_split_uninit (spF + 8#64) [0x90, 8]
  mdp_split_uninit (spF + 0xd8#64) [16, 0x2e8, 88, 0x4f8, 7, 0x159, 72, 0x198]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  refine reaches_pers_extract (mdp_vt_get_spk hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_get_spk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win0d9cAtom 0x0d9c 0 hmdp hno_ven b04Win0d9cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 b04Win0d9cAtom.id 0xa4; have _ := hven1 b04Win0d9cAtom.id 0xc8
  rw [regs_eq_of_fields rD9c
    { rD9c with sp := spF, x8 := a.ctPtr, x19 := a.futPtr,
                x20 := pl.atomAddr signedPreKeyStoreVtAtom.id,
                x22 := a.signedPreKeyStorePtr, x27 := spF + 0x920#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h8 := hr_8) (h19 := hr_19) (h20 := hr_20) (h22 := hr_22)
    (h27 := hr_27) (h29 := hr_29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rCallSpk
  have hsimdCS : SimdV10To15Eq rb0 rCallSpk := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallSpk) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0d9cAtom.id 0x0d9c).atomAddr
      b04Win0d9cAtom.id + 0x10#64)
    (liftSubSymOk bug04MdpAtom.id b04Win0d9cAtom 0x0d9c
      (sdeps.get_spk_ok a.signedPreKeyStorePtr pm.signedPreKeyId pa sa))
    hspF_al rfl (by dsimp [getSignedPreKeySpec, boxed16IdTraitSpec]; omega)
    (by dsimp only [rCallSpk, getSignedPreKeySpec, boxed16IdTraitSpec]
        rw [pure_eq_emp ⟨rfl, by simp, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rSpk1 hcsSpk1 => ?_
  dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_spk⟩
  have hsimdSpk1 : SimdV10To15Eq rb0 rSpk1 := simdV10To15Eq_step hsimdCS hcsSpk1
  rw [regs_eq_of_fields rSpk1
    { rSpk1 with sp := spF, x1 := pl.atomAddr getSignedPreKeyFutVtAtom.id,
                 x19 := a.futPtr, x27 := spF + 0x920#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsSpk1.sp_eq) (h1 := hvt_spk) (h19 := hcsSpk1.x19_eq)
    (h27 := hcsSpk1.x27_eq) (h29 := hcsSpk1.x29_eq)]
  sep_rw [ptsToU64_pair_eq (spF + 0xc8#64) (a.futPtr + 0x380#64) a.pollSretPtr,
          ptsToU64_pair_eq (spF + 0xb8#64) (a.futPtr + 0x378#64) a.cxPtr]
  sym_steps to 0x34; sym_step; sym_bind_regs rPollSpk
  have hsimdPS : SimdV10To15Eq rb0 rPollSpk := simdV10To15Eq_upd hsimdSpk1
  refine reaches_blr_call (rb := rPollSpk) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0d9cAtom.id 0x0d9c).atomAddr
      b04Win0d9cAtom.id + 0x38#64)
    (liftSubAtomOk bug04MdpAtom.id b04Win0d9cAtom 0x0d9c
      (sdeps.poll_get_spk_ok (spF + 0x3d0#64) rSpk1.x0 a.signedPreKeyStorePtr pm.signedPreKeyId
        dqSpk dqFs entries chSpk (pa - mallocPhysCost 16) (sa - mallocSlotsCost 16)))
    hspF_al rfl (by dsimp [getSignedPreKeyPollSpec]; omega)
    (by dsimp only [rPollSpk, getSignedPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_88, hv_spk, hb_spk, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rSpk2 hcsSpk2 => ?_
  dsimp only [getSignedPreKeyPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  have hsimdSpk2 : SimdV10To15Eq rb0 rSpk2 := simdV10To15Eq_step hsimdPS hcsSpk2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block rSpk1.x0 a.signedPreKeyStorePtr pm.signedPreKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hspk]; dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Spk, _, hpad4Spk⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x3d0#64) spkRec.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3d0#64) + 24#64) spkRec.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3d0#64) + 48#64) spkRec.signature)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
  rw [regs_eq_of_fields rSpk2
    { rSpk2 with sp := spF, x19 := a.futPtr, x20 := a.futPtr + 0x380#64,
                 x23 := a.futPtr + 0x4da#64, x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64,
                 x27 := spF + 0x920#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsSpk2.sp_eq) (h19 := hcsSpk2.x19_eq) (h20 := hcsSpk2.x20_eq)
    (h23 := hcsSpk2.x23_eq) (h25 := hcsSpk2.x25_eq) (h26 := hcsSpk2.x26_eq)
    (h27 := hcsSpk2.x27_eq) (h28 := hcsSpk2.x28_eq) (h29 := hcsSpk2.x29_eq)]
  sym_steps 2; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  sym_steps to 0x88; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimdSpk2
  mdp_drop_noop pl bug04MdpAtom.id ctx b04Win0d9cAtom 0x0d9c rPreD spF rem 0x94#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := pl.atomAddr getSignedPreKeyFutVtAtom.id,
              x21 := rSpk1.x0, x22 := pubPtr, x23 := BitVec.ofNat 64 spkRec.publicKey.length,
              x24 := BitVec.ofNat 64 spkRec.privateKey.length, x25 := BitVec.ofNat 64 capSig,
              x26 := a.futPtr + 0x378#64, x27 := spF + 0x920#64,
              x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0d9cAtom 0x0d9c (hdealloc_ok rSpk1.x0 16 paS saS))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_branch hbr1
  · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
  have hp_d8 := (ptsToU64_pair_eq (spF + 0xd8#64) (BitVec.ofNat 64 capPriv) privPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_d8; sep_rw [hp_d8]
  sym_steps to 0xc8
  have hpub63 : spkRec.publicKey.length < 2 ^ 63 := by omega
  have hpriv63 : spkRec.privateKey.length < 2 ^ 63 := by omega
  have hpub_b : pubPtr.toNat + spkRec.publicKey.length ≤ 2 ^ 64 := by omega
  have hpriv_b : privPtr.toNat + spkRec.privateKey.length ≤ 2 ^ 64 := by omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0d9cAtom 0x0d9c
    (pext.curve_kp_serde_ok (spF + 0xa80#64) pubPtr privPtr .full .full
      spkRec.publicKey spkRec.privateKey))
  have hcsSerde := ‹CalleeSavedPreserved _ _›
  rw [hspk_kp]
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, ha80_b, hl7K⟩
  sym_steps 3; sym_bind_regs r11f8
  have hsimd11f8 : SimdV10To15Eq rb0 r11f8 :=
    mdp_simd_after_call (mdp_simd_after_call hsimdD hcsDeF) hcsSerde
  mdp_exit_to bug04MdpAtom.id ctx 0x11f8#64
  refine reaches_apply_sub (pack_curveKeyPairSerde_ok m.Block (spF + 0xa80#64) ourSpkKp ha80_b hl7K)
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block pubPtr spkRec.publicKey capPub hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block privPtr spkRec.privateKey capPriv hpriv_le hpriv_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block sigPtr spkRec.signature capSig hsig_le hsig_bnd
    (by sep_frame; exact Entails.rfl) ?_
  mdp_forget_u64s (spF + 0x3d0#64) [_, _, _, _, _, _, _, _, _, _]
  mdp_forget [(spF + 0x420#64, 4)]
  refine reaches_forget_at (spF + 0x424#64) 4 ?_ (hlen := hpad4Spk)
  mdp_split_uninit (spF + 0x3d0#64) [8, 1, 71]
  mdp_merge_uninit (spF + 0x3d9#64) [71, 4, 4]
  have hp_c8 := (ptsToU64_pair_eq (spF + 0xc8#64) (a.futPtr + 0x380#64) a.pollSretPtr).symm
  have hp_b8 := (ptsToU64_pair_eq (spF + 0xb8#64) (a.futPtr + 0x378#64) a.cxPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_c8 hp_b8; sep_rw [hp_c8, hp_b8]
  refine reaches_pers_extract (mdp_vt_get_kpk hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win11f8Atom 0x11f8 0 hmdp hno_ven b04Win11f8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode2 hven2 => ?_
  have _ := hcode2; have _ := hven2 b04Win11f8Atom.id 0x7c
  have _ := hven2 b04Win11f8Atom.id 0x94; have _ := hven2 b04Win11f8Atom.id 0xac
  refine reaches_apply_sub (mdp_dup_sub (CodeAtomLoaded b04Win11f8Atom
      (shiftAtomPl pl bug04MdpAtom.id b04Win11f8Atom.id 0x11f8) ∗ ctx))
    (by sep_frame; exact Entails.rfl) ?_
  rw [BitVec.add_zero]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b04_copy_spk_11f8 ctx m a rb0 r11f8 spF ourSpkKp ha hspF_al rfl rfl rfl hsimd11f8)
    fun pc' => ?_
  sym_open_inv as ⟨rD1Pre, hpc', hspK, h19K, h20K, h21K, h22K, h25K, h26K, h27K, h28K, h29K, hsimdK⟩
  rw [hpc']
  rw [regs_eq_of_fields rD1Pre
    { rD1Pre with sp := spF, x19 := a.futPtr, x20 := a.futPtr + 0x380#64, x21 := privPtr,
                  x22 := pubPtr, x25 := BitVec.ofNat 64 capSig, x26 := a.futPtr + 0x378#64,
                  x27 := spF + 0x920#64, x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 }
    (hsp := hspK) (h19 := h19K) (h20 := h20K) (h21 := h21K) (h22 := h22K) (h25 := h25K)
    (h26 := h26K) (h27 := h27K) (h28 := h28K) (h29 := h29K)]
  sym_bind_regs rD1P
  refine reaches_cond_dealloc_sub bug04MdpAtom.id ctx b04Win11f8Atom 0x11f8 m rD1P spF pubPtr
    capPub paS saS rem
    (pcEnd := (shiftAtomPl pl bug04MdpAtom.id b04Win11f8Atom.id 0x11f8).atomAddr b04Win11f8Atom.id + 0x80#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug04MdpAtom.id m hplR hrt hm b04Win11f8Atom 0x11f8 capPub hcapPub63 pubPtr paS saS)
    fun rD1 hcsD1 => ?_
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdK hcsD1
  rw [regs_eq_of_fields rD1
    { rD1 with sp := spF, x19 := a.futPtr, x20 := a.futPtr + 0x380#64, x21 := privPtr,
               x25 := BitVec.ofNat 64 capSig, x26 := a.futPtr + 0x378#64,
               x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h21 := hcsD1.x21_eq)
    (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq) (h28 := hcsD1.x28_eq) (h29 := hcsD1.x29_eq)]
  sym_steps 2; sym_bind_regs rD2P; have hsimdD2P : SimdV10To15Eq rb0 rD2P := simdV10To15Eq_upd hsimdD1
  refine reaches_cond_dealloc_sub bug04MdpAtom.id ctx b04Win11f8Atom 0x11f8 m rD2P spF privPtr
    capPriv paS saS rem
    (pcEnd := (shiftAtomPl pl bug04MdpAtom.id b04Win11f8Atom.id 0x11f8).atomAddr b04Win11f8Atom.id + 0x98#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug04MdpAtom.id m hplR hrt hm b04Win11f8Atom 0x11f8 capPriv hcapPriv63 privPtr paS saS)
    fun rD2 hcsD2 => ?_
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD2P hcsD2
  rw [regs_eq_of_fields rD2
    { rD2 with sp := spF, x19 := a.futPtr, x20 := a.futPtr + 0x380#64,
               x23 := a.futPtr + 0x4da#64, x25 := BitVec.ofNat 64 capSig,
               x26 := a.futPtr + 0x378#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h20 := hcsD2.x20_eq) (h23 := hcsD2.x23_eq)
    (h25 := hcsD2.x25_eq) (h26 := hcsD2.x26_eq) (h29 := hcsD2.x29_eq)]
  sym_steps 1; sym_bind_regs rD3P; have hsimdD3P : SimdV10To15Eq rb0 rD3P := simdV10To15Eq_upd hsimdD2
  refine reaches_cond_dealloc_slot bug04MdpAtom.id ctx b04Win11f8Atom 0x11f8 m rD3P spF (spF + 0x98#64)
    sigPtr capSig paS saS rem
    (pcEnd := (shiftAtomPl pl bug04MdpAtom.id b04Win11f8Atom.id 0x11f8).atomAddr b04Win11f8Atom.id + 0xb0#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug04MdpAtom.id m hplR hrt hm b04Win11f8Atom 0x11f8 capSig hcapSig63 sigPtr paS saS)
    fun rD3 hcsD3 => ?_
  have hsimdD3 : SimdV10To15Eq rb0 rD3 := simdV10To15Eq_step hsimdD3P hcsD3
  rw [regs_eq_of_fields rD3
    { rD3 with sp := spF, x19 := a.futPtr, x20 := a.futPtr + 0x380#64,
               x23 := a.futPtr + 0x4da#64, x26 := a.futPtr + 0x378#64,
               x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD3.sp_eq) (h19 := hcsD3.x19_eq) (h20 := hcsD3.x20_eq) (h23 := hcsD3.x23_eq)
    (h26 := hcsD3.x26_eq) (h28 := hcsD3.x28_eq) (h29 := hcsD3.x29_eq)]
  rw [hkp]; dsimp only [OptKyberPayloadOwn]; sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
  refine reaches_apply_sub (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ctBoxPtr, hct_ne⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [B04PpiEnv]
  sym_steps 3; sym_branch hbr_kpz
  · exact False.elim (hct_ne (by simpa using hbr_kpz))
  sym_steps 4; sym_step; sym_bind_regs rCallKpk
  have hsimdCK : SimdV10To15Eq rb0 rCallKpk := simdV10To15Eq_upd hsimdD3
  refine reaches_blr_call (rb := rCallKpk) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win11f8Atom.id 0x11f8).atomAddr b04Win11f8Atom.id + 0xd4#64)
    (liftSubSymOk bug04MdpAtom.id b04Win11f8Atom 0x11f8
      (sdeps.get_kpk_ok a.kyberPreKeyStorePtr kp.preKeyId paS saS))
    hspF_al rfl (by dsimp [getKyberPreKeySpec, boxed16IdTraitSpec]; omega)
    (by dsimp only [rCallKpk, getKyberPreKeySpec, boxed16IdTraitSpec]
        rw [pure_eq_emp ⟨rfl, by simp, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK4 hcsK4 => ?_
  dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_kpk⟩
  have hsimdK4 : SimdV10To15Eq rb0 rK4 := simdV10To15Eq_step hsimdCK hcsK4
  rw [regs_eq_of_fields rK4
    { rK4 with sp := spF, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
               x19 := a.futPtr, x20 := a.futPtr + 0x380#64, x23 := a.futPtr + 0x4da#64,
               x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64, x28 := a.cxPtr,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsK4.sp_eq) (h1 := hvt_kpk) (h19 := hcsK4.x19_eq) (h20 := hcsK4.x20_eq)
    (h23 := hcsK4.x23_eq) (h25 := hcsK4.x25_eq) (h26 := hcsK4.x26_eq)
    (h28 := hcsK4.x28_eq) (h29 := hcsK4.x29_eq)]
  sym_steps 3; sym_bind_regs r840
  mdp_exit_to bug04MdpAtom.id ctx 0x0840#64
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
    (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pack_optKyberPayload_some m.Block (a.ctPtr + 0x90#64) dqCt kp hkp24 hl4Kp)
    (by dsimp only [ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (repack_pksm_own hct_248 hpad7Pm)
    (by rw [hkp]; sep_frame; exact Entails.rfl) ?_
  mdp_forget [(spF + 0x98#64, 8)]
  mdp_forget_u64s (spF + 0xd8#64) [_, _]
  mdp_merge_uninit (spF + 8#64) [0x90, 8]
  mdp_merge_uninit (spF + 0xd8#64) [16, 0x2e8, 8, 1, 79, 0x4f8, 7, 0x159, 72, 0x198]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [B04PpiEnv, ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont rK4.x0 r840 (paS - mallocPhysCost 16) (saS - mallocSlotsCost 16)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdK4) (by omega) (by omega))

/-! ## 3. Stage 2b: `get_kyber_pre_key`, Dummy `SPE`, & `get_pre_key` Launch (`+0x0840 -> +0x0870`) -/

/-- Steps `b04Win0aa0Atom + 0xfc..0x160`: allocates and immediately drops the eager
`"missing pq ciphertext"` `SignalProtocolError` because `ctBoxPtr ≠ 0#64`, loading
`x20 := a.ctPtr + 0x90#64` and `x21 := ctBoxPtr`. -/
private theorem b04_dummy_spe_0b9c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded b04Win0aa0Atom
      (shiftAtomPl pl bug04MdpAtom.id b04Win0aa0Atom.id 0x0aa0) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 r : MachineRegs) (spF ctBoxPtr : BitVec 64)
    (dqCt : Dfrac) (pa sa rem : Nat)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug04DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug04DropSpeJtAtom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug04Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug04Lanon89Atom pl)
    (ha : B04MdpArgsValid a) (hspF_al : spF.toNat % 16 = 0) (hspF_bnd : spF.toNat + 0xc60 ≤ 2 ^ 64)
    (hrem : 32 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa21 : mallocPhysCost 21 ≤ pa) (hsa21 : mallocSlotsCost 21 ≤ sa) (hct_ne : ctBoxPtr ≠ 0#64)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_23 : r.x23 = a.futPtr + 0x4da#64)
    (hr_24 : r.x24 = spF + 0x360#64) (hr_26 : r.x26 = a.futPtr + 0x378#64)
    (hr_28 : r.x28 = a.cxPtr) (hr_29 : r.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug04MdpAtom.id b04Win0aa0Atom.id 0x0aa0
    Reaches onExit (plS.atomAddr b04Win0aa0Atom.id + 0xfc#64)
      ((CodeAtomLoaded b04Win0aa0Atom plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x450#64) .full a.ctPtr ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToUninit (spF + 0x3d0#64) 48 ∗ m.Heap pa sa)
      (fun pc' => ⌜pc' = plS.atomAddr b04Win0aa0Atom.id + 0x160#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = a.ctPtr + 0x90#64 ∧
          r'.x23 = a.futPtr + 0x4da#64 ∧ r'.x24 = spF + 0x360#64 ∧
          r'.x26 = a.futPtr + 0x378#64 ∧ r'.x28 = a.cxPtr ∧ r'.x29 = rb0.sp - 0x60#64 ∧
          SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x450#64) .full a.ctPtr ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToUninit (spF + 0x3d0#64) 48 ∗
        m.Heap (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21)) := by
  dsimp only; let plS := shiftAtomPl pl bug04MdpAtom.id b04Win0aa0Atom.id 0x0aa0
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.2.2.2.2.2.2.2.2.2.2.2.1
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  refine reaches_pers_extract (mdp_rodata_sub_ent bug04MdpAtom.id b04Win0aa0Atom 0x0aa0
    bug04Lanon89Atom hlan89) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pers_extract (mdp_rodata_sub_ent bug04MdpAtom.id b04Win0aa0Atom 0x0aa0
    bug04Cst16Off30Atom hcst30) (by sep_frame; exact Entails.rfl) ?_
  mdp_split_uninit (spF + 0x3d0#64) [16, 8, 8, 1, 15]
  refine reaches_materialize_uninit (spF + 0x3f1#64) 15 (by sep_frame; exact Entails.rfl)
    fun pad15 hl15 => ?_
  have hcode : CodeAtomLoaded b04Win0aa0Atom plS ∗ ctx ⊢ CodeAtomLoaded b04Win0aa0Atom plS :=
    sepConj_elim_left _ _
  have hven := LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_no_veneers
    (parentId := bug04MdpAtom.id) (subId := b04Win0aa0Atom.id) (startOff := 0x0aa0) hno_ven
  have _ := hcode; have _ := hven b04Win0aa0Atom.id 0x104
  have _ := hven b04Win0aa0Atom.id 0x110; have _ := hven b04Win0aa0Atom.id 0x15c
  rw [regs_eq_of_fields r
    { r with sp := spF, x19 := a.futPtr, x23 := a.futPtr + 0x4da#64, x24 := spF + 0x360#64,
             x26 := a.futPtr + 0x378#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h23 := hr_23) (h24 := hr_24) (h26 := hr_26)
    (h28 := hr_28) (h29 := hr_29)]
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hdrop_rem : 32 + m.freeStackNeed ≤ rem := by omega
  sym_steps 2
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0aa0Atom 0x0aa0 (hrtMod.rust_no_alloc_shim_ok hrt))
  have hcsSh := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  have hpure_alloc : 1 ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
      (BitVec.zeroExtend 64 21#32).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
      mallocPhysCost (BitVec.zeroExtend 64 21#32).toNat ≤ pa ∧
      mallocSlotsCost (BitVec.zeroExtend 64 21#32).toNat ≤ sa := by
    change 1 ≤ 21 ∧ 21 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 21 ∧
      mallocPhysCost 21 ≤ pa ∧ mallocSlotsCost 21 ≤ sa
    dsimp [MAX_MALLOC_REQ]; exact ⟨by omega, by omega, by omega, by omega, hpa21, hsa21⟩
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0aa0Atom 0x0aa0 (hrtMod.rust_alloc_ok m pa sa hrt hm))
  sym_bind_regs rAl; have hcsAl := ‹CalleeSavedPreserved _ _›
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 21#64)).toNat = 21 from rfl]
  refine Reaches.assert_pure
    (φ := rAl.x0 ≠ 0#64 ∧ rAl.x0.toNat % 16 = 0 ∧ rAl.x0.toNat + 21 ≤ USER_VA_LIMIT ∧
      rAl.x0.toNat + 21 ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
  sym_branch hbr_oom
  · exact False.elim (hbuf_nz (beq_iff_eq.mp hbr_oom))
  refine reaches_materialize_uninit rAl.x0 21 (by sep_frame; exact Entails.rfl) fun u21 hu21 => ?_
  dsimp only [rAl] at hbuf_nz hbuf_bnd ⊢
  sym_steps to 0x140
  have hw1_len : (AtomSep.Pure.writeSlice u21 0
      (leBytes128 (word128OfBytesLE
        (AtomSep.Pure.readSlice bug04Lanon89Atom.bytes 0 16) 0))).length = 21 := by
    rw [AtomSep.Pure.writeSlice_length (by simp [hu21]), hu21]
  have _ := hw1_len
  sym_steps to 0x154; sym_branch hbr_ctz
  · exact False.elim (hct_ne (by simpa using hbr_ctz))
  sym_step
  let str21 := AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice u21 0
      (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bug04Lanon89Atom.bytes 0 16) 0)))
    13 (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bug04Lanon89Atom.bytes 13 8) 0))
  have hstr21 : str21.length = 21 := by
    dsimp only [str21]; rw [AtomSep.Pure.writeSlice_length (by simp [hw1_len]), hw1_len]
  have hc30_eq : leBytes128 (word128OfBytesLE bug04Cst16Off30Atom.bytes 0) =
      leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 21#64 := by
    rw [b04_cst16_off30_bytes_eq]; decide
  rw [hc30_eq]
  refine reaches_apply_sub (pack_dummy_spe_21 m.Block (spF + 0x3d0#64) rAl.x0 h3d0_48 hstr21 hl15
      hbuf_nz hbuf_bnd)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_call (liftSubAtomOk bug04MdpAtom.id b04Win0aa0Atom 0x0aa0
    (b04_drop_spe_val_ok m (spF + 0x3d0#64) (.withString 24 str21 (3#8 :: pad15))
      (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21) hplR hno_ven hrt hm hdropSpe hdropSpeJt))
  sym_bind_regs rOut; have hcsOut := ‹CalleeSavedPreserved _ _›
  have hsimdOut : SimdV10To15Eq rb0 rOut :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call hsimd hcsSh) hcsAl) hcsOut
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimdOut⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-- Stage 2b (`+0x0840 -> +0x0870`): polls `get_kyber_pre_key`, runs `kem::KeyPair::from_public_and_private`,
allocates & drops the dummy `SPE`, checks `pm.preKeyId = some opkId`, and launches `get_pre_key`. -/
theorem b04_stage2b_kpk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r840 : MachineRegs} {rem pa sa : Nat} {dqCt dqOt dqLr dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chOt chLr : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {opkId : BitVec 32}
    {innerAddrs : Option (List (BitVec 8))} {kpkFut : BitVec 64}
    {ourSpkKp : KeyPair} {kpkRec : SignedPreKeyRecordStructure}
    {kpkPub kpkSec : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrtMod : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug04DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug04DropSpeJtAtom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug04Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug04Lanon89Atom pl)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa : sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
      mallocPhysCost 21 + mallocPhysCost 16 ≤ pa)
    (hsa : sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
      mallocSlotsCost 21 + mallocSlotsCost 16 ≤ sa)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat))
    (hb_ot : SpkFileBounded entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat))
    (hb_lr : SpkFileBounded entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat))
    (hkpk : evalGetKyberPreKey entries chOt chLr kp.preKeyId = some kpkRec)
    (hkpk_kp : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = some opkId)
    (hr_sp : r840.sp = rb0.sp - 0xcd0#64) (hr_0 : r840.x0 = kpkFut)
    (hr_1 : r840.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id)
    (hr_19 : r840.x19 = a.futPtr) (hr_20 : r840.x20 = a.futPtr + 0x380#64)
    (hr_23 : r840.x23 = a.futPtr + 0x4da#64) (hr_25 : r840.x25 = a.pollSretPtr)
    (hr_26 : r840.x26 = a.futPtr + 0x378#64) (hr_28 : r840.x28 = a.cxPtr)
    (hr_29 : r840.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r840)
    (hcont : ∀ (opkFut : BitVec 64) (r870 : MachineRegs) (pa' sa' : Nat),
      r870.sp = rb0.sp - 0xcd0#64 → r870.x0 = opkFut →
      r870.x1 = pl.atomAddr getPreKeyFutVtAtom.id → r870.x19 = a.futPtr →
      r870.x20 = a.futPtr + 0x380#64 → r870.x23 = a.futPtr + 0x4da#64 →
      r870.x24 = (rb0.sp - 0xcd0#64) + 0x360#64 → r870.x25 = a.pollSretPtr →
      r870.x26 = a.futPtr + 0x378#64 → r870.x28 = a.cxPtr →
      r870.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r870 →
      pa - (sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
        mallocPhysCost 21 + mallocPhysCost 16) ≤ pa' →
      sa - (sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
        mallocSlotsCost 21 + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0870#64)
        (ctx ∗ regsOwn r870 ∗ StackBelow spF rem ∗ B04PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x3c0#64) .full kpkPub kpkSec ∗
          ptsToU64 (a.futPtr + 0x470#64) .full (a.ctPtr + 0x90#64) ∗
          ptsToUninit (a.futPtr + 0x478#64) 0x61 ∗
          ptsToU8 (a.futPtr + 0x4d9#64) .full 1#8 ∗
          ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4db#64) 5 ∗
          ptsToU64 (a.futPtr + 0x4e0#64) .full opkFut ∗
          ptsToU64 (a.futPtr + 0x4e8#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x4f0#64) 0x2d0 ∗
          BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
          openatCap ∗ fsEntries dqFs entries ∗
          ptsToUninit (spF + 8#64) 0x98 ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
          ptsToUninit (spF + 0xa8#64) 0x10 ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x378#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0840#64)
      (ctx ∗ regsOwn r840 ∗ StackBelow spF rem ∗ B04PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3c0#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x470#64) 0x69 ∗
        ptsToU8 (a.futPtr + 0x4d9#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4db#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4e0#64) .full kpkFut ∗
        ptsToU64 (a.futPtr + 0x4e8#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x4f0#64) 0x2d0 ∗
        BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
        openatCap ∗ fsEntries dqFs entries ∗
        ptsToUninit (spF + 8#64) 0x98 ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
        ptsToUninit (spF + 0xa8#64) 0x10 ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x378#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hkpk80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 :=
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_88 : (spF + 0x3d0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have ha80_48 : (spF + 0xa80#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  mdp_split_uninit (a.futPtr + 0x3c0#64) [8, 8, 8, 8]
  mdp_split_uninit (a.futPtr + 0x470#64) [8, 0x61]
  mdp_split_uninit (spF + 8#64) [0x90, 8]
  mdp_split_uninit (spF + 0xd8#64) [16, 0x2e8, 88, 0x658, 48, 0x1b0]
  refine reaches_with_fut_vt sdeps.vt_get_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win0840Atom 0x0840 0 hmdp hno_ven b04Win0840Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r840
    { r840 with sp := spF, x0 := kpkFut, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
                x19 := a.futPtr, x20 := a.futPtr + 0x380#64, x23 := a.futPtr + 0x4da#64,
                x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64, x28 := a.cxPtr,
                x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h0 := hr_0) (h1 := hr_1) (h19 := hr_19) (h20 := hr_20)
    (h23 := hr_23) (h25 := hr_25) (h26 := hr_26) (h28 := hr_28) (h29 := hr_29)]
  sym_steps 4; sym_step; sym_bind_regs rPollK
  have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollK) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0840Atom.id 0x0840).atomAddr
      b04Win0840Atom.id + 0x14#64)
    (liftSubAtomOk bug04MdpAtom.id b04Win0840Atom 0x0840
      (sdeps.poll_get_kpk_ok (spF + 0x3d0#64) kpkFut a.kyberPreKeyStorePtr kp.preKeyId
        dqOt dqLr dqFs entries chOt chLr pa sa))
    hspF_al rfl (by dsimp [getKyberPreKeyPollSpec]; omega)
    (by dsimp only [rPollK, getKyberPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_88, hkpk80, hv_ot, hv_lr, hb_ot, hb_lr,
          by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK2 hcsK2 => ?_
  dsimp only [getKyberPreKeyPollSpec]; sym_open_inv as ⟨paK, saK, hpaK, hsaK⟩
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hkpk]; dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Kpk, _, hpad4Kpk⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x3d0#64) kpkRec.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3d0#64) + 24#64) kpkRec.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3d0#64) + 48#64) kpkRec.signature)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
  rw [regs_eq_of_fields rK2
    { rK2 with sp := spF, x19 := a.futPtr, x20 := a.futPtr + 0x380#64,
               x23 := a.futPtr + 0x4da#64, x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64,
               x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h20 := hcsK2.x20_eq) (h23 := hcsK2.x23_eq)
    (h25 := hcsK2.x25_eq) (h26 := hcsK2.x26_eq) (h28 := hcsK2.x28_eq) (h29 := hcsK2.x29_eq)]
  sym_steps 2; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  sym_bind_regs rAa0; mdp_exit_to bug04MdpAtom.id ctx 0x0aa0#64
  refine reaches_with_fut_vt sdeps.vt_get_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine mdp_with_maxLog bug04MdpAtom.id b04Win0aa0Atom 0x0aa0 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win0aa0Atom 0x0aa0 0 hmdp hno_ven b04Win0aa0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 b04Win0aa0Atom.id 0x50; have _ := hven1 b04Win0aa0Atom.id 0x78
  have _ := hven1 b04Win0aa0Atom.id 0xc0; have _ := hven1 b04Win0aa0Atom.id 0xdc
  have _ := hven1 b04Win0aa0Atom.id 0xf8
  sep_rw [ptsToU64_pair_eq (spF + 0xc8#64) (a.futPtr + 0x380#64) a.pollSretPtr]
  sym_steps to 0x34; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdK2)
  mdp_drop_noop pl bug04MdpAtom.id ctx b04Win0aa0Atom 0x0aa0 rPreD spF rem 0x40#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
              x21 := pubPtr, x22 := BitVec.ofNat 64 kpkRec.publicKey.length,
              x23 := a.futPtr + 0x4da#64, x24 := BitVec.ofNat 64 kpkRec.privateKey.length,
              x25 := BitVec.ofNat 64 capSig, x26 := a.futPtr + 0x378#64, x27 := kpkFut,
              x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0aa0Atom 0x0aa0 (hdealloc_ok kpkFut 16 paK saK))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_branch hbr1
  · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
  have hp_d8 := (ptsToU64_pair_eq (spF + 0xd8#64) (BitVec.ofNat 64 capPriv) privPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_d8; sep_rw [hp_d8]
  sym_steps to 0x78
  have hpub63 : kpkRec.publicKey.length < 2 ^ 63 := by omega
  have hpriv63 : kpkRec.privateKey.length < 2 ^ 63 := by omega
  have hpub_b : pubPtr.toNat + kpkRec.publicKey.length ≤ 2 ^ 64 := by omega
  have hpriv_b : privPtr.toNat + kpkRec.privateKey.length ≤ 2 ^ 64 := by omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0aa0Atom 0x0aa0
    (pext.kem_kp_serde_ok (spF + 0xa80#64) pubPtr privPtr .full .full
      kpkRec.publicKey kpkRec.privateKey paK saK))
  have hcsKem := ‹CalleeSavedPreserved _ _›
  rw [kemKeyPairHeapAfter_eq_some m paK saK hkpk_kp, hkpk_kp]
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn]
  sym_open_inv as ⟨tail8K, _, _, htl8K⟩
  refine reaches_apply_sub (reloc_kemKeyPair m.Block kpkPub kpkSec ((spF + 0xa80#64) + 8#64)
    (a.futPtr + 0x3c0#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kemBs, hlKem⟩
  have hkem_sp := split_ptsTo32_u64s (spF + 0xa88#64) hlKem
  have hkem_dst := (split_ptsTo32_u64s (a.futPtr + 0x3c0#64) hlKem).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkem_sp hkem_dst ⊢
  sep_rw [Entails.of_eq hkem_sp]
  sym_steps 13; sym_bind_regs rD1P
  have hsimdD1P : SimdV10To15Eq rb0 rD1P :=
    mdp_simd_after_call (mdp_simd_after_call hsimdD hcsDeF) hcsKem
  sep_rw [Entails.of_eq hkem_dst]
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x3c0#64) .full kemBs)
    (KemKeyPairOwn m.Block (a.futPtr + 0x3c0#64) .full kpkPub kpkSec))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block pubPtr kpkRec.publicKey capPub hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block privPtr kpkRec.privateKey capPriv hpriv_le hpriv_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block sigPtr kpkRec.signature capSig hsig_le hsig_bnd
    (by sep_frame; exact Entails.rfl) ?_
  let paK2 := paK - mallocPhysCost 1568 - mallocPhysCost 3168
  let saK2 := saK - mallocSlotsCost 1568 - mallocSlotsCost 3168
  refine reaches_cond_dealloc_sub bug04MdpAtom.id ctx b04Win0aa0Atom 0x0aa0 m rD1P spF pubPtr
    capPub paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug04MdpAtom.id b04Win0aa0Atom.id 0x0aa0).atomAddr b04Win0aa0Atom.id + 0xc4#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug04MdpAtom.id m hplR hrt hm b04Win0aa0Atom 0x0aa0 capPub hcapPub63 pubPtr paK2 saK2)
    fun rD1 hcsD1 => ?_
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdD1P hcsD1
  rw [regs_eq_of_fields rD1
    { rD1 with sp := spF, x19 := a.futPtr, x25 := BitVec.ofNat 64 capSig,
               x27 := a.futPtr + 0x378#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h25 := hcsD1.x25_eq)
    (h27 := hcsD1.x27_eq) (h29 := hcsD1.x29_eq)]
  sym_steps 3; sym_bind_regs rD2P; have hsimdD2P : SimdV10To15Eq rb0 rD2P := simdV10To15Eq_upd hsimdD1
  refine reaches_cond_dealloc_slot bug04MdpAtom.id ctx b04Win0aa0Atom 0x0aa0 m rD2P spF (spF + 0xe0#64)
    privPtr capPriv paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug04MdpAtom.id b04Win0aa0Atom.id 0x0aa0).atomAddr b04Win0aa0Atom.id + 0xe0#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug04MdpAtom.id m hplR hrt hm b04Win0aa0Atom 0x0aa0 capPriv hcapPriv63 privPtr paK2 saK2)
    fun rD2 hcsD2 => ?_
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD2P hcsD2
  rw [regs_eq_of_fields rD2
    { rD2 with sp := spF, x19 := a.futPtr, x23 := a.futPtr + 0x4da#64,
               x25 := BitVec.ofNat 64 capSig, x26 := a.futPtr + 0x378#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h23 := hcsD2.x23_eq)
    (h25 := hcsD2.x25_eq) (h26 := hcsD2.x26_eq) (h29 := hcsD2.x29_eq)]
  sym_steps 2; sym_bind_regs rD3P; have hsimdD3P : SimdV10To15Eq rb0 rD3P := simdV10To15Eq_upd hsimdD2
  refine reaches_cond_dealloc_slot bug04MdpAtom.id ctx b04Win0aa0Atom 0x0aa0 m rD3P spF (spF + 0x98#64)
    sigPtr capSig paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug04MdpAtom.id b04Win0aa0Atom.id 0x0aa0).atomAddr b04Win0aa0Atom.id + 0xfc#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug04MdpAtom.id m hplR hrt hm b04Win0aa0Atom 0x0aa0 capSig hcapSig63 sigPtr paK2 saK2)
    fun rD3 hcsD3 => ?_
  have hsimdD3 : SimdV10To15Eq rb0 rD3 := simdV10To15Eq_step hsimdD3P hcsD3
  mdp_forget_u64s (spF + 0x3d0#64) [_, _, _, _, _, _, _, _, _, _]
  mdp_forget [(spF + 0x420#64, 4)]
  refine reaches_forget_at (spF + 0x424#64) 4 ?_ (hlen := hpad4Kpk)
  mdp_split_uninit (spF + 0x3d0#64) [48, 32]
  mdp_merge_uninit (spF + 0x400#64) [32, 4, 4]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  rw [hkp, hopk]; dsimp only [OptKyberPayloadOwn, OptPreKeyIdAt]
  sym_open_inv as ⟨pad4Kp, h78, hkp24, hl4Kp⟩
  refine reaches_apply_sub (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ctBoxPtr, hct_ne⟩; dsimp only [B04PpiEnv]
  refine reaches_apply_sub (mdp_dup_sub (CodeAtomLoaded b04Win0aa0Atom
      (shiftAtomPl pl bug04MdpAtom.id b04Win0aa0Atom.id 0x0aa0) ∗ ctx))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b04_dummy_spe_0b9c ctx m a rb0 rD3 spF ctBoxPtr dqCt paK2 saK2 rem
      hplR hno_ven hrt hm hrtMod hdropSpe hdropSpeJt hcst30 hlan89 ha hspF_al hspF_bnd
      (by omega) (by omega) (by omega) hct_ne hcsD3.sp_eq hcsD3.x19_eq hcsD3.x23_eq
      hcsD3.x24_eq hcsD3.x26_eq hcsD3.x28_eq hcsD3.x29_eq hsimdD3) fun pc' => ?_
  sym_open_inv as ⟨rC00, hpc', hspC, h19C, h20C, h23C, h24C, h26C, h28C, h29C, hsimdC⟩
  rw [hpc']
  have h78_eq : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 1#32 ∗
      ptsToU32 ((a.ctPtr + 0x78#64) + 4#64) dqCt opkId) =
      ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 1#32 ++ leBytes32 opkId) := by
    dsimp only [ptsToU32]
    simpa only [show (leBytes32 1#32).length = 4 from rfl] using
      (ptsTo_append (addr := a.ctPtr + 0x78#64) (dq := dqCt)
        (bs1 := leBytes32 1#32) (bs2 := leBytes32 opkId) (by simp)).symm
  sep_rw [Entails.of_eq h78_eq]
  rw [regs_eq_of_fields rC00
    { rC00 with sp := spF, x19 := a.futPtr, x20 := a.ctPtr + 0x90#64,
                x23 := a.futPtr + 0x4da#64, x24 := spF + 0x360#64, x26 := a.futPtr + 0x378#64,
                x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hspC) (h19 := h19C) (h20 := h20C) (h23 := h23C) (h24 := h24C)
    (h26 := h26C) (h28 := h28C) (h29 := h29C)]
  sym_steps 10; sym_bind_regs rC7c; mdp_exit_to bug04MdpAtom.id ctx 0x0c7c#64
  refine reaches_pers_extract (mdp_vt_get_opk hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win0c7cAtom 0x0c7c 0 hmdp hno_ven b04Win0c7cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcodeC _ => ?_
  have _ := hcodeC
  sym_steps 4; sym_step; sym_bind_regs rCallOpk
  have hsimdCO : SimdV10To15Eq rb0 rCallOpk := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdC)
  let paK3 := paK2 - mallocPhysCost 21; let saK3 := saK2 - mallocSlotsCost 21
  refine reaches_blr_call (rb := rCallOpk) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0c7cAtom.id 0x0c7c).atomAddr
      b04Win0c7cAtom.id + 0x14#64)
    (liftSubSymOk bug04MdpAtom.id b04Win0c7cAtom 0x0c7c
      (sdeps.get_opk_ok a.preKeyStorePtr opkId paK3 saK3))
    hspF_al rfl (by dsimp [getPreKeySpec, boxed16IdTraitSpec]; omega)
    (by dsimp only [rCallOpk, getPreKeySpec, boxed16IdTraitSpec]
        rw [pure_eq_emp ⟨rfl, by simp, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rO1 hcsO1 => ?_
  dsimp only [getPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_opk⟩
  have hsimdO1 : SimdV10To15Eq rb0 rO1 := simdV10To15Eq_step hsimdCO hcsO1
  rw [regs_eq_of_fields rO1
    { rO1 with sp := spF, x1 := pl.atomAddr getPreKeyFutVtAtom.id,
               x19 := a.futPtr, x20 := a.futPtr + 0x380#64, x23 := a.futPtr + 0x4da#64,
               x24 := spF + 0x360#64, x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64,
               x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsO1.sp_eq) (h1 := hvt_opk) (h19 := hcsO1.x19_eq) (h20 := hcsO1.x20_eq)
    (h23 := hcsO1.x23_eq) (h24 := hcsO1.x24_eq) (h25 := hcsO1.x25_eq) (h26 := hcsO1.x26_eq)
    (h28 := hcsO1.x28_eq) (h29 := hcsO1.x29_eq)]
  sym_steps 3; sym_bind_regs r870; mdp_exit_to bug04MdpAtom.id ctx 0x0870#64
  sep_rw [Entails.of_eq h78_eq.symm]
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
    (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pack_optKyberPayload_some m.Block (a.ctPtr + 0x90#64) dqCt kp hkp24 hl4Kp)
    (by sep_frame; exact Entails.rfl) ?_
  have hpk_opk : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 1#32 ∗
      ptsToU32 ((a.ctPtr + 0x78#64) + 4#64) dqCt opkId) ⊢
      OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt (some opkId) := by
    dsimp only [OptPreKeyIdAt]; rw [pure_eq_emp h78, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hpk_opk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (repack_pksm_own hct_248 hpad7Pm)
    (by rw [hkp, hopk]; sep_frame; exact Entails.rfl) ?_
  have hp_c8 := (ptsToU64_pair_eq (spF + 0xc8#64) (a.futPtr + 0x380#64) a.pollSretPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_c8; sep_rw [hp_c8]
  mdp_forget [(spF + 0x98#64, 8)]
  mdp_forget_u64s (spF + 0xd8#64) [_, _]
  mdp_forget_u64s (spF + 0xa80#64) [_, _, _, _, _]
  refine reaches_forget_at (spF + 0xaa8#64) 8 ?_ (hlen := htl8K)
  mdp_merge_uninit (spF + 8#64) [0x90, 8]
  mdp_merge_uninit (spF + 0xd8#64) [16, 0x2e8, 48, 40, 0x658, 40, 8, 0x1b0]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [B04PpiEnv, ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont rO1.x0 r870 (paK3 - mallocPhysCost 16) (saK3 - mallocSlotsCost 16)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdO1)
      (by omega) (by omega))

/-! ## 4. Stage 2c: `get_pre_key`, `PreKeyRecord::key_pair`, & `get_identity_key_pair` Launch (`+0x0870 -> +0x0680`) -/

/-- Copies `ourOpkKp` from `spF + 0x3d1` (`CurveKeyPairSerdeResultOwn`) into
`OptKeyPairAt (a.futPtr + 0x498#64) .full (some ourOpkKp)` (`b04Win1364Atom + 0x00..0x70`). -/
private theorem b04_copy_opk_1364 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded b04Win1364Atom
      (shiftAtomPl pl bug04MdpAtom.id b04Win1364Atom.id 0x1364) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 r : MachineRegs) (spF : BitVec 64)
    (ourOpkKp : KeyPair) (ha : B04MdpArgsValid a) (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug04MdpAtom.id b04Win1364Atom.id 0x1364
    Reaches onExit (plS.atomAddr b04Win1364Atom.id)
      ((CodeAtomLoaded b04Win1364Atom plS ∗ ctx) ∗ regsOwn r ∗
        CurveKeyPairSerdeResultOwn m.Block (spF + 0x3d0#64) .full (.ok ourOpkKp) ∗
        ptsToUninit (spF + 0x290#64) 8 ∗ ptsToUninit (spF + 0x298#64) 1 ∗
        ptsToUninit (spF + 0x3a0#64) 7 ∗ ptsToUninit (a.futPtr + 0x498#64) 65)
      (fun pc' => ⌜pc' = plS.atomAddr b04Win1364Atom.id + 0x70#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = r.x20 ∧ r'.x22 = r.x22 ∧
          r'.x23 = r.x23 ∧ r'.x24 = spF + 0x360#64 ∧ r'.x26 = r.x26 ∧ r'.x27 = r.x27 ∧
          r'.x29 = r.x29 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ OptKeyPairAt (a.futPtr + 0x498#64) .full (some ourOpkKp) ∗
        ptsToUninit (spF + 0x290#64) 8 ∗ ptsToUninit (spF + 0x298#64) 1 ∗
        ptsToUninit (spF + 0x3a0#64) 7 ∗ ptsToUninit (spF + 0x3d0#64) 72) := by
  dsimp only
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have _ := hspF_al
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ :=
    split_kp_sret_1 (spF + 0x3d0#64) (a.futPtr + 0x499#64) ourOpkKp (by bv_omega)
  refine reaches_apply_sub hsp_kp (by sep_frame; exact Entails.rfl) ?_
  mdp_split_uninit (a.futPtr + 0x498#64) [1, 7, 16, 8, 8, 16, 8, 1]
  refine reaches_materialize_uninit (spF + 0x3a0#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (a.futPtr + 0x499#64) 7 (by sep_frame; exact Entails.rfl) fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr } (hsp := hr_sp) (h19 := hr_19)]
  sym_steps to 0x70
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64,
    leBytes32_word32_4, List.take, List.drop]
  have hfold_opt :
      (ptsTo (a.futPtr + 0x498#64) .full [BitVec.truncate 8 1#64] ∗
        ptsTo (a.futPtr + 0x499#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToU128 (a.futPtr + 0x4a0#64) .full qMid0 ∗
        ptsToU64 (a.futPtr + 0x4b0#64) .full wMid2 ∗
        ptsToU64 (a.futPtr + 0x4b8#64) .full wMid3 ∗
        ptsToU128 (a.futPtr + 0x4c0#64) .full qMid4 ∗
        ptsToU64 (a.futPtr + 0x4d0#64) .full w55 ∗
        ptsTo (a.futPtr + 0x4d8#64) .full [a63]) ⊢
      OptKeyPairAt (a.futPtr + 0x498#64) .full (some ourOpkKp) := by
    dsimp only [OptKeyPairAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]
    dsimp only [ptsToU8, ptsToU64, ptsToU128] at hfold_kp ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_kp ⊢
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ hfold_kp)
  refine reaches_apply_sub hfold_opt
    (by dsimp only [ptsToU64, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  mdp_forget [(spF + 0x290#64, 8), (spF + 0x298#64, 1), (spF + 0x3a0#64, 7),
    (spF + 0x3d0#64, 8), (spF + 0x3d8#64, 16), (spF + 0x3e8#64, 8), (spF + 0x3f0#64, 8),
    (spF + 0x3f8#64, 16), (spF + 0x408#64, 8), (spF + 0x410#64, 1)]
  refine reaches_forget_at (spF + 0x411#64) 7 ?_ (hlen := hl7K)
  mdp_merge_uninit (spF + 0x3d0#64) [8, 16, 8, 8, 16, 8, 1, 7]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-- Stage 2c (`+0x0870 -> +0x0680`): polls `get_pre_key`, calls `PreKeyRecord::key_pair`,
copies `ourOpkKp` to `a.futPtr + 0x498`, frees OPK buffers, and launches `get_identity_key_pair`. -/
theorem b04_stage2c_opk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r870 : MachineRegs} {rem pa sa : Nat} {dqOpk dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chOpk : DirChanges}
    {opkId : BitVec 32} {opkFut : BitVec 64} {opkRec : PreKeyRecord} {ourOpkKp : KeyPair}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack +
      sops.pollStack ≤ rem)
    (hpa : sops.keyPollPhys + mallocPhysCost 16 ≤ pa)
    (hsa : sops.keyPollSlots + mallocSlotsCost 16 ≤ sa)
    (hv_opk : DirValidRead entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat))
    (hopk : evalGetPreKey entries chOpk opkId = some opkRec)
    (hopk_kp : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok ourOpkKp)
    (hr_sp : r870.sp = rb0.sp - 0xcd0#64) (hr_0 : r870.x0 = opkFut)
    (hr_1 : r870.x1 = pl.atomAddr getPreKeyFutVtAtom.id)
    (hr_19 : r870.x19 = a.futPtr) (hr_20 : r870.x20 = a.futPtr + 0x380#64)
    (hr_23 : r870.x23 = a.futPtr + 0x4da#64) (hr_24 : r870.x24 = (rb0.sp - 0xcd0#64) + 0x360#64)
    (hr_25 : r870.x25 = a.pollSretPtr) (hr_26 : r870.x26 = a.futPtr + 0x378#64)
    (hr_28 : r870.x28 = a.cxPtr) (hr_29 : r870.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r870)
    (hcont : ∀ (idKpFut : BitVec 64) (r680 : MachineRegs) (pa' sa' : Nat),
      r680.sp = rb0.sp - 0xcd0#64 → r680.x0 = idKpFut →
      r680.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id → r680.x19 = a.futPtr →
      r680.x23 = a.futPtr + 0x4da#64 → r680.x24 = (rb0.sp - 0xcd0#64) + 0x360#64 →
      r680.x25 = a.pollSretPtr → r680.x26 = a.futPtr + 0x378#64 →
      r680.x28 = a.cxPtr → r680.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r680 →
      pa - (sops.keyPollPhys + mallocPhysCost 16) ≤ pa' →
      sa - (sops.keyPollSlots + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0680#64)
        (ctx ∗ regsOwn r680 ∗ StackBelow spF rem ∗ B04PpiEnv pl a ∗
          ptsToUninit (a.futPtr + 0x478#64) 0x20 ∗
          OptKeyPairAt (a.futPtr + 0x498#64) .full (some ourOpkKp) ∗
          ptsToU64 (a.futPtr + 0x4e0#64) .full idKpFut ∗
          ptsToU64 (a.futPtr + 0x4e8#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
          BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
          DirOwn m.Block a.preKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
          openatCap ∗ fsEntries dqFs entries ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
          ptsToUninit (spF + 0xb8#64) 8 ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0870#64)
      (ctx ∗ regsOwn r870 ∗ StackBelow spF rem ∗ B04PpiEnv pl a ∗
        ptsToUninit (a.futPtr + 0x478#64) 0x61 ∗
        ptsToU64 (a.futPtr + 0x4e0#64) .full opkFut ∗
        ptsToU64 (a.futPtr + 0x4e8#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
        BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
        DirOwn m.Block a.preKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
        openatCap ∗ fsEntries dqFs entries ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x378#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have ha80_al : (spF + 0xa80#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have ha80_56 : (spF + 0xa80#64).toNat + 56 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3d0_72 : (spF + 0x3d0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  mdp_split_uninit (a.futPtr + 0x478#64) [0x20, 65]
  mdp_split_uninit (spF + 0xd8#64) [8, 8, 0x1a8, 8, 1, 0x107, 7, 0x29, 72, 0x508, 56, 0x128, 56, 0x1a8]
  refine reaches_with_fut_vt sdeps.vt_get_opk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win0840Atom 0x0840 0x30 hmdp hno_ven b04Win0840Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r870
    { r870 with sp := spF, x0 := opkFut, x1 := pl.atomAddr getPreKeyFutVtAtom.id,
                x19 := a.futPtr, x20 := a.futPtr + 0x380#64, x23 := a.futPtr + 0x4da#64,
                x24 := spF + 0x360#64, x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64,
                x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h0 := hr_0) (h1 := hr_1) (h19 := hr_19) (h20 := hr_20)
    (h23 := hr_23) (h24 := hr_24) (h25 := hr_25) (h26 := hr_26) (h28 := hr_28) (h29 := hr_29)]
  sym_steps 3; sym_step; sym_bind_regs rPollO
  have hsimdPO : SimdV10To15Eq rb0 rPollO := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollO) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0840Atom.id 0x0840).atomAddr
      b04Win0840Atom.id + 0x40#64)
    (liftSubAtomOk bug04MdpAtom.id b04Win0840Atom 0x0840
      (sdeps.poll_get_opk_ok (spF + 0xa80#64) opkFut a.preKeyStorePtr opkId
        dqOpk dqFs entries chOpk pa sa))
    hspF_al rfl (by dsimp [getPreKeyPollSpec]; omega)
    (by dsimp only [rPollO, getPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, ha80_al, ha80_56, hv_opk, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rO2 hcsO2 => ?_
  dsimp only [getPreKeyPollSpec]; sym_open_inv as ⟨paO, saO, hpaO, hsaO⟩
  have hsimdO2 : SimdV10To15Eq rb0 rO2 := simdV10To15Eq_step hsimdPO hcsO2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block opkFut a.preKeyStorePtr opkId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hopk]; dsimp only [PollReadyPreKeyResultOwn, PreKeyRecordOwn]
  sym_open_inv as ⟨pad4Opk, _, hl4Opk⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0xa80#64) opkRec.preKey.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0xa80#64) + 24#64) opkRec.preKey.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  let idBs8 := leBytes32 opkRec.preKey.id ++ pad4Opk
  let wId8 := word64OfBytesLE idBs8 0
  have hid8_eq : leBytes64 wId8 = idBs8 := by
    dsimp only [wId8]
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := idBs8) (off := 0) (by simp [idBs8, hl4Opk])]
    simp [idBs8, hl4Opk]
  have hid8_jn : (ptsToU32 ((spF + 0xa80#64) + 48#64) .full opkRec.preKey.id ∗
      ptsTo ((spF + 0xa80#64) + 52#64) .full pad4Opk) = ptsToU64 (spF + 0xab0#64) .full wId8 := by
    have hp := (ptsTo_append (addr := (spF + 0xa80#64) + 48#64) (dq := .full)
      (bs1 := leBytes32 opkRec.preKey.id) (bs2 := pad4Opk) (by simp [hl4Opk])).symm
    dsimp only [ptsToU32, ptsToU64]; rw [hid8_eq]
    simpa only [show (leBytes32 opkRec.preKey.id).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using hp
  sep_rw [Entails.of_eq hid8_jn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
  rw [regs_eq_of_fields rO2
    { rO2 with sp := spF, x19 := a.futPtr, x20 := a.futPtr + 0x380#64,
               x23 := a.futPtr + 0x4da#64, x24 := spF + 0x360#64, x25 := a.pollSretPtr,
               x26 := a.futPtr + 0x378#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsO2.sp_eq) (h19 := hcsO2.x19_eq) (h20 := hcsO2.x20_eq) (h23 := hcsO2.x23_eq)
    (h24 := hcsO2.x24_eq) (h25 := hcsO2.x25_eq) (h26 := hcsO2.x26_eq)
    (h28 := hcsO2.x28_eq) (h29 := hcsO2.x29_eq)]
  sym_steps 2; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  sym_bind_regs rC9c; mdp_exit_to bug04MdpAtom.id ctx 0x0c9c#64
  refine reaches_with_fut_vt sdeps.vt_get_opk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win0c9cAtom 0x0c9c 0 hmdp hno_ven b04Win0c9cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 b04Win0c9cAtom.id 0x50; have _ := hven1 b04Win0c9cAtom.id 0x88
  sep_rw [ptsToU64_pair_eq (spF + 0xc0#64) a.cxPtr (a.futPtr + 0x380#64)]
  sym_steps to 0x34; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdO2)
  mdp_drop_noop pl bug04MdpAtom.id ctx b04Win0c9cAtom 0x0c9c rPreD spF rem 0x40#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := pl.atomAddr getPreKeyFutVtAtom.id,
              x21 := opkFut, x22 := BitVec.ofNat 64 capPub, x23 := a.futPtr + 0x4da#64,
              x24 := BitVec.ofNat 64 opkRec.preKey.privateKey.length, x25 := wId8,
              x26 := a.futPtr + 0x378#64, x27 := BitVec.ofNat 64 capPriv,
              x28 := BitVec.ofNat 64 opkRec.preKey.publicKey.length, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0c9cAtom 0x0c9c (hdealloc_ok opkFut 16 paO saO))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_branch hbr1
  · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
  mdp_split_uninit (spF + 0x920#64) [8, 8, 8, 8, 8, 8, 8]
  sym_steps to 0x88
  have hwId8_rw : ptsTo (spF + 0x950#64) .full (leBytes64 wId8) =
      ptsTo ((spF + 0x920#64) + 48#64) .full (leBytes32 opkRec.preKey.id ++ pad4Opk) := by
    rw [hid8_eq]; dsimp only [idBs8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hwId8_rw]
  refine reaches_apply_sub
    (b04_preKeyRecord_borrow_half m.Block (spF + 0x920#64) (by bv_omega) hl4Opk
      hpub_le hcapPub63 hpub_ne hpub_bnd hpriv_le hcapPriv63 hpriv_ne hpriv_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hst_pkr : pops.callStack ≤ rem := by omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0c9cAtom 0x0c9c
    (pext.pre_key_record_kp_ok (spF + 0x3d0#64) (spF + 0x920#64) (.own Qp.half)
      opkRec.preKey.publicKey opkRec.preKey.privateKey opkRec.preKey.id))
  have hcsKp := ‹CalleeSavedPreserved _ _›
  refine b04_reaches_preKeyRecord_unborrow m.Block (spF + 0x920#64) hl4Opk
    hpub_le hpub_bnd hpriv_le hpriv_bnd (by sep_frame; exact Entails.rfl) ?_
  rw [hopk_kp]; dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, h3d0_b, hl7K⟩
  sym_steps 3; sym_bind_regs r1364
  have hsimd1364 : SimdV10To15Eq rb0 r1364 :=
    mdp_simd_after_call (mdp_simd_after_call hsimdD hcsDeF) hcsKp
  mdp_exit_to bug04MdpAtom.id ctx 0x1364#64
  refine reaches_apply_sub (pack_curveKeyPairSerde_ok m.Block (spF + 0x3d0#64) ourOpkKp h3d0_b hl7K)
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win1364Atom 0x1364 0 hmdp hno_ven b04Win1364Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode2 hven2 => ?_
  have _ := hcode2; have _ := hven2 b04Win1364Atom.id 0x80; have _ := hven2 b04Win1364Atom.id 0x98
  refine reaches_apply_sub (mdp_dup_sub (CodeAtomLoaded b04Win1364Atom
      (shiftAtomPl pl bug04MdpAtom.id b04Win1364Atom.id 0x1364) ∗ ctx))
    (by sep_frame; exact Entails.rfl) ?_
  rw [BitVec.add_zero]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b04_copy_opk_1364 ctx m a rb0 r1364 spF ourOpkKp ha hspF_al rfl rfl hsimd1364)
    fun pc' => ?_
  sym_open_inv as ⟨rD1Pre, hpc', hspK, h19K, h20K, h22K, h23K, h24K, h26K, h27K, h29K, hsimdK⟩
  rw [hpc']
  rw [regs_eq_of_fields rD1Pre
    { rD1Pre with sp := spF, x19 := a.futPtr, x20 := privPtr, x22 := BitVec.ofNat 64 capPub,
                  x23 := a.futPtr + 0x4da#64, x24 := spF + 0x360#64, x26 := a.futPtr + 0x378#64,
                  x27 := BitVec.ofNat 64 capPriv, x29 := rb0.sp - 0x60#64 }
    (hsp := hspK) (h19 := h19K) (h20 := h20K) (h22 := h22K) (h23 := h23K)
    (h24 := h24K) (h26 := h26K) (h27 := h27K) (h29 := h29K)]
  sym_bind_regs rD1P
  refine reaches_cond_dealloc_slot bug04MdpAtom.id ctx b04Win1364Atom 0x1364 m rD1P spF (spF + 0xb8#64)
    pubPtr capPub paO saO rem
    (pcEnd := (shiftAtomPl pl bug04MdpAtom.id b04Win1364Atom.id 0x1364).atomAddr b04Win1364Atom.id + 0x84#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug04MdpAtom.id m hplR hrt hm b04Win1364Atom 0x1364 capPub hcapPub63 pubPtr paO saO)
    fun rD1 hcsD1 => ?_
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdK hcsD1
  have hp_c0 := (ptsToU64_pair_eq (spF + 0xc0#64) a.cxPtr (a.futPtr + 0x380#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_c0; sep_rw [hp_c0]
  rw [regs_eq_of_fields rD1
    { rD1 with sp := spF, x19 := a.futPtr, x20 := privPtr, x23 := a.futPtr + 0x4da#64,
               x24 := spF + 0x360#64, x26 := a.futPtr + 0x378#64,
               x27 := BitVec.ofNat 64 capPriv, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h23 := hcsD1.x23_eq)
    (h24 := hcsD1.x24_eq) (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq) (h29 := hcsD1.x29_eq)]
  sym_steps 1; sym_bind_regs rD2P; have hsimdD2P : SimdV10To15Eq rb0 rD2P := simdV10To15Eq_upd hsimdD1
  refine reaches_cond_dealloc_sub bug04MdpAtom.id ctx b04Win1364Atom 0x1364 m rD2P spF privPtr
    capPriv paO saO rem
    (pcEnd := (shiftAtomPl pl bug04MdpAtom.id b04Win1364Atom.id 0x1364).atomAddr b04Win1364Atom.id + 0x9c#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug04MdpAtom.id m hplR hrt hm b04Win1364Atom 0x1364 capPriv hcapPriv63 privPtr paO saO)
    fun rD2 hcsD2 => ?_
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD2P hcsD2
  rw [regs_eq_of_fields rD2
    { rD2 with sp := spF, x19 := a.futPtr, x23 := a.futPtr + 0x4da#64,
               x24 := spF + 0x360#64, x26 := a.futPtr + 0x378#64, x28 := a.cxPtr,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h23 := hcsD2.x23_eq) (h24 := hcsD2.x24_eq)
    (h26 := hcsD2.x26_eq) (h28 := hcsD2.x28_eq) (h29 := hcsD2.x29_eq)]
  sym_steps 2; sym_bind_regs r350c; mdp_exit_to bug04MdpAtom.id ctx 0x350c#64
  refine reaches_pers_extract (mdp_vt_get_id_kp hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win350cAtom 0x350c 0 hmdp hno_ven b04Win350cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode3 _ => ?_
  have _ := hcode3; dsimp only [B04PpiEnv]
  sym_steps 3; sym_step; sym_bind_regs rCallId
  have hsimdCI : SimdV10To15Eq rb0 rCallId := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdD2)
  refine reaches_blr_call (rb := rCallId) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win350cAtom.id 0x350c).atomAddr
      b04Win350cAtom.id + 0x10#64)
    (liftSubSymOk bug04MdpAtom.id b04Win350cAtom 0x350c
      (sdeps.get_id_kp_ok a.identityStorePtr paO saO))
    hspF_al rfl (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [rCallId, getIdentityKeyPairSpec, boxed16SelfTraitSpec]
        rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rId1 hcsId1 => ?_
  dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_id⟩
  have hsimdId1 : SimdV10To15Eq rb0 rId1 := simdV10To15Eq_step hsimdCI hcsId1
  rw [regs_eq_of_fields rId1
    { rId1 with sp := spF, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
                x19 := a.futPtr, x23 := a.futPtr + 0x4da#64, x24 := spF + 0x360#64,
                x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64, x28 := a.cxPtr,
                x29 := rb0.sp - 0x60#64 }
    (hsp := hcsId1.sp_eq) (h1 := hvt_id) (h19 := hcsId1.x19_eq) (h23 := hcsId1.x23_eq)
    (h24 := hcsId1.x24_eq) (h25 := hcsId1.x25_eq) (h26 := hcsId1.x26_eq)
    (h28 := hcsId1.x28_eq) (h29 := hcsId1.x29_eq)]
  sym_steps 3; sym_bind_regs r680; mdp_exit_to bug04MdpAtom.id ctx 0x0680#64
  mdp_forget [(spF + 0xb8#64, 8), (spF + 0xe0#64, 8)]
  mdp_forget_u64s (spF + 0xa80#64) [_, _, _, _, _, _, _]
  mdp_merge_uninit (spF + 0xd8#64) [8, 8, 0x1a8, 8, 1, 0x107, 7, 0x29, 72, 0x508, 56, 0x128, 56, 0x1a8]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [B04PpiEnv, ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont rId1.x0 r680 (paO - mallocPhysCost 16) (saO - mallocSlotsCost 16)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdId1)
      (by omega) (by omega))

/-! ## 5. Stage 2d & 2e: `get_identity_key_pair`, `initialize_bob_session`, & `get_local_registration_id` Launch (`+0x0680 -> +0x089c`) -/

private theorem b04_split_id_kp_sret_1 (sret : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : BitVec 8, ∃ skHead7 : List (BitVec 8),
      ∃ wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64, ∃ a63 : BitVec 8,
      ((ptsToU8 sret .full 0#8 ∗ IdentityKeyPairAt (sret + 1#64) .full ourIk ourIdSk) ⊢
        ptsTo sret .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToU64 (sret + 8#64) .full wMid0 ∗ ptsToU64 (sret + 16#64) .full wMid1 ∗
        ptsToU64 (sret + 24#64) .full wMid2 ∗ ptsToU64 (sret + 32#64) .full wMid3 ∗
        ptsToU64 (sret + 40#64) .full wMid4 ∗ ptsToU64 (sret + 48#64) .full wMid5 ∗
        ptsToU64 (sret + 56#64) .full w55 ∗ ptsToU8 (sret + 64#64) .full a63) ∧
      (([a0, a1, a2, a3, a4, a5, a6] ++ leBytes64 wMid0 ++ leBytes64 wMid1 ++
          leBytes64 wMid2 ++ leBytes64 wMid3 = ourIk.publicKey.bytes.toList ++ skHead7) ∧
        skHead7.length = 7) ∧
      (skHead7 ++ leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63] =
        ourIdSk.bytes.toList) := by
  have hpk32 : ourIk.publicKey.bytes.toList.length = 32 := ourIk.publicKey.bytes.2
  have hsk32 : ourIdSk.bytes.toList.length = 32 := ourIdSk.bytes.2
  rcases h_pk : ourIk.publicKey.bytes.toList with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, pkTail25⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; rw [h_pk] at hpk32; simp at hpk32; done)
  have hl25 : pkTail25.length = 25 := by rw [h_pk] at hpk32; simp at hpk32; omega
  let skBs := ourIdSk.bytes.toList
  let skHead7 := skBs.take 7; have hlSk7 : skHead7.length = 7 := by simp [skHead7, skBs, hsk32]
  let mid32 := pkTail25 ++ skHead7; have hlM32 : mid32.length = 32 := by simp [mid32, hl25, hlSk7]
  let skTail25 := skBs.drop 7; have hlSt25 : skTail25.length = 25 := by simp [skTail25, skBs, hsk32]
  let wMid0 := word64OfBytesLE mid32 0; let wMid1 := word64OfBytesLE (mid32.drop 8) 0
  let wMid2 := word64OfBytesLE (mid32.drop 16) 0; let wMid3 := word64OfBytesLE (mid32.drop 24) 0
  let wMid4 := word64OfBytesLE skTail25 0; let wMid5 := word64OfBytesLE (skTail25.drop 8) 0
  let w55 := word64OfBytesLE (skTail25.drop 16) 0
  rcases h_last : skTail25.drop 24 with _ | ⟨a63, rest⟩
  · exfalso; have := congrArg List.length h_last; simp [hlSt25] at this
  have hrest : rest = [] := by have := congrArg List.length h_last; simp [hlSt25] at this; exact this
  subst hrest
  have hchunk : ∀ (xs : List (BitVec 8)) (k : Nat), k + 8 ≤ xs.length →
      leBytes64 (word64OfBytesLE (xs.drop k) 0) = (xs.drop k).take 8 := fun xs k hk => by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp; omega), List.drop_zero]
  have hmid32_eq : leBytes64 wMid0 ++ leBytes64 wMid1 ++ leBytes64 wMid2 ++ leBytes64 wMid3 = mid32 := by
    have h0 := hchunk mid32 0 (by omega); simp only [List.drop_zero] at h0
    have h1 := hchunk mid32 8 (by omega); have h2 := hchunk mid32 16 (by omega)
    have h3 : leBytes64 wMid3 = mid32.drop 24 := by
      rw [hchunk mid32 24 (by omega), List.take_of_length_le (by simp [hlM32])]
    rw [h0, h1, h2, h3, List.append_assoc, List.append_assoc]
    have s2 : (mid32.drop 16).take 8 ++ mid32.drop 24 = mid32.drop 16 := by
      rw [show mid32.drop 24 = (mid32.drop 16).drop 8 by rw [List.drop_drop], List.take_append_drop]
    have s1 : (mid32.drop 8).take 8 ++ mid32.drop 16 = mid32.drop 8 := by
      rw [show mid32.drop 16 = (mid32.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop]
    rw [s2, s1, List.take_append_drop]
  have hsk25_eq : leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63] = skTail25 := by
    have h4 := hchunk skTail25 0 (by omega); simp only [List.drop_zero] at h4
    have h5 := hchunk skTail25 8 (by omega); have h6 := hchunk skTail25 16 (by omega)
    rw [h4, h5, h6, ← h_last, List.append_assoc, List.append_assoc]
    have s2 : (skTail25.drop 16).take 8 ++ skTail25.drop 24 = skTail25.drop 16 := by
      rw [show skTail25.drop 24 = (skTail25.drop 16).drop 8 by simp [skTail25, List.drop_drop],
        List.take_append_drop]
    have s1 : (skTail25.drop 8).take 8 ++ skTail25.drop 16 = skTail25.drop 8 := by
      rw [show skTail25.drop 16 = (skTail25.drop 8).drop 8 by simp [skTail25, List.drop_drop],
        List.take_append_drop]
    rw [s2, s1, List.take_append_drop]
  have hik_eq : [a0, a1, a2, a3, a4, a5, a6] ++ leBytes64 wMid0 ++ leBytes64 wMid1 ++
      leBytes64 wMid2 ++ leBytes64 wMid3 = ourIk.publicKey.bytes.toList ++ skHead7 := by
    rw [h_pk, show [a0, a1, a2, a3, a4, a5, a6] ++ leBytes64 wMid0 ++ leBytes64 wMid1 ++
        leBytes64 wMid2 ++ leBytes64 wMid3 =
      [a0, a1, a2, a3, a4, a5, a6] ++ (leBytes64 wMid0 ++ leBytes64 wMid1 ++
        leBytes64 wMid2 ++ leBytes64 wMid3) by simp [List.append_assoc], hmid32_eq]
    simp [mid32]
  have hsk_eq : skHead7 ++ leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63] =
      ourIdSk.bytes.toList := by
    rw [show skHead7 ++ leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63] =
      skHead7 ++ (leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63]) by
      simp [List.append_assoc], hsk25_eq]
    exact List.take_append_drop 7 skBs
  refine ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4, wMid5, w55, a63,
    ?_, ⟨h_pk ▸ hik_eq, hlSk7⟩, hsk_eq⟩
  dsimp only [IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt, ptsToU8]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜((sret + 1#64) + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ⌜(sret + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ptsTo sret .full [0#8] ∗ ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo ((sret + 1#64) + 32#64) .full ourIdSk.bytes.toList)) ?_
  refine pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_
  have hcat : [0#8] ++ ourIk.publicKey.bytes.toList ++ ourIdSk.bytes.toList =
      [0#8, a0, a1, a2, a3, a4, a5, a6] ++ leBytes64 wMid0 ++ leBytes64 wMid1 ++ leBytes64 wMid2 ++
      leBytes64 wMid3 ++ leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63] := by
    have h1 : ourIk.publicKey.bytes.toList ++ ourIdSk.bytes.toList =
        ([a0, a1, a2, a3, a4, a5, a6] ++ leBytes64 wMid0 ++ leBytes64 wMid1 ++ leBytes64 wMid2 ++
          leBytes64 wMid3) ++ (leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63]) := by
      rw [hik_eq, List.append_assoc, hsk25_eq]; congr 1; exact (List.take_append_drop 7 skBs).symm
    rw [List.append_assoc, h1]; simp [List.append_assoc]
  have hjn1 := (ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8])
    (bs2 := ourIk.publicKey.bytes.toList) (by simp [hpk32])).symm
  have hjn2 := (ptsTo_append (addr := sret) (dq := .full)
    (bs1 := [0#8] ++ ourIk.publicKey.bytes.toList) (bs2 := ourIdSk.bytes.toList)
    (by simp [hpk32, hsk32])).symm
  simp only [List.length_singleton, List.length_append, hpk32, Nat.reduceAdd] at hjn1 hjn2
  rw [show (sret + 1#64) + 32#64 = sret + 33#64 by bv_omega]
  refine Entails.trans (by sep_rw [Entails.of_eq hjn1, Entails.of_eq hjn2]; exact Entails.rfl) ?_
  rw [hcat]
  have hstep8 : ∀ (p : BitVec 64) (w : BitVec 64) (rest : List (BitVec 8)),
      rest.length ≤ 49 →
      ptsTo p .full (leBytes64 w ++ rest) = (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full rest) :=
    fun p w rest h => by
      dsimp only [ptsToU64]
      simpa only [show (leBytes64 w).length = 8 from rfl] using
        ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := rest) (by simp; omega)
  simp only [List.append_assoc]
  rw [ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8, a0, a1, a2, a3, a4, a5, a6]) (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  repeat (rw [hstep8 _ _ _ (by simp)]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
  exact Entails.rfl

private theorem b04_leBytes128_rs32_eq {bs : List (BitVec 8)} (hl : bs.length = 32) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0) = bs := by
  have h1 : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [AtomSep.Pure.readSlice, hl]),
        List.drop_zero, AtomSep.Pure.readSlice, List.drop_zero, List.take_of_length_le (by simp [hl])]
  have h2 : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [AtomSep.Pure.readSlice, hl]),
        List.drop_zero, AtomSep.Pure.readSlice, List.take_of_length_le (by simp [hl]),
        List.take_of_length_le (by simp [hl])]
  rw [h1, h2, List.take_append_drop]

/-- Stage 2d (`+0x0680 -> +0x0f6c`): polls `get_identity_key_pair`, unpacks `(ourIk, ourIdSk)`
into registers + stack scratch, and drops `idKpFut`. -/
theorem b04_stage2d_id_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r680 : MachineRegs} {rem pa sa : Nat} {dqIdOwn dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {idKpFut : BitVec 64} {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (_ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa : sops.keyPollPhys ≤ pa) (hsa : sops.keyPollSlots ≤ sa)
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hid : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hr_sp : r680.sp = rb0.sp - 0xcd0#64) (hr_0 : r680.x0 = idKpFut)
    (hr_1 : r680.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id)
    (hr_19 : r680.x19 = a.futPtr) (hr_23 : r680.x23 = a.futPtr + 0x4da#64)
    (hr_24 : r680.x24 = (rb0.sp - 0xcd0#64) + 0x360#64)
    (hr_25 : r680.x25 = a.pollSretPtr) (hr_26 : r680.x26 = a.futPtr + 0x378#64)
    (hr_28 : r680.x28 = a.cxPtr) (hr_29 : r680.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r680)
    (hcont : ∀ (a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8) (skHead7 : List (BitVec 8))
      (wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64)
      (rF6c : MachineRegs) (pa' sa' : Nat),
      (([a0, a1, a2, a3, a4, a5, a6] ++ leBytes64 wMid0 ++ leBytes64 wMid1 ++
          leBytes64 wMid2 ++ leBytes64 wMid3 = ourIk.publicKey.bytes.toList ++ skHead7) ∧
        skHead7.length = 7) →
      (skHead7 ++ leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63] =
        ourIdSk.bytes.toList) →
      rF6c.sp = rb0.sp - 0xcd0#64 → rF6c.x19 = a.futPtr → rF6c.x23 = a.futPtr + 0x4da#64 →
      rF6c.x24 = wMid4 → rF6c.x25 = wMid5 → rF6c.x26 = a.futPtr + 0x378#64 →
      rF6c.x27 = wMid2 → rF6c.x28 = wMid1 → rF6c.x29 = (rb0.sp - 0xcd0#64) + 0xc70#64 →
      SimdV10To15Eq rb0 rF6c → pa - sops.keyPollPhys ≤ pa' → sa - sops.keyPollSlots ≤ sa' →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0f6c#64)
        (ctx ∗ regsOwn rF6c ∗ StackBelow spF rem ∗
          ptsToUninit (a.futPtr + 0x4e0#64) 16 ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
          ptsToU64 (spF + 0xb8#64) .full wMid0 ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 8 ∗
          ptsToU64 (spF + 0xe0#64) .full wMid3 ∗
          ptsToUninit (spF + 0xe8#64) 0x2d0 ∗
          ptsTo (spF + 0x3b8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
          ptsToUninit (spF + 0x3bf#64) 0x821 ∗
          ptsToU64 (spF + 0xbe0#64) .full w55 ∗
          ptsToU8 (spF + 0xbe8#64) .full a63 ∗
          ptsToUninit (spF + 0xbe9#64) 0x77 ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0680#64)
      (ctx ∗ regsOwn r680 ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x4e0#64) .full idKpFut ∗
        ptsToU64 (a.futPtr + 0x4e8#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
        BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
        ptsToUninit (spF + 0xb8#64) 8 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_72 : (spF + 0x3d0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hx29_spF : rb0.sp - 0x60#64 = spF + 0xc70#64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  mdp_split_uninit (spF + 0xd8#64) [8, 8, 0x2d0, 7, 17, 72, 0x7c8, 8, 1, 0x77]
  refine reaches_with_fut_vt sdeps.vt_get_id_kp (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win0680Atom 0x0680 0 hmdp hno_ven b04Win0680Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r680
    { r680 with sp := spF, x0 := idKpFut, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
                x19 := a.futPtr, x23 := a.futPtr + 0x4da#64, x24 := spF + 0x360#64,
                x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64, x28 := a.cxPtr,
                x29 := spF + 0xc70#64 }
    (hsp := hr_sp) (h0 := hr_0) (h1 := hr_1) (h19 := hr_19) (h23 := hr_23)
    (h24 := hr_24) (h25 := hr_25) (h26 := hr_26) (h28 := hr_28) (h29 := hr_29.trans hx29_spF)]
  sym_steps 3; sym_step; sym_bind_regs rPollI
  have hsimdPI : SimdV10To15Eq rb0 rPollI := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollI) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0680Atom.id 0x0680).atomAddr
      b04Win0680Atom.id + 0x10#64)
    (liftSubAtomOk bug04MdpAtom.id b04Win0680Atom 0x0680
      (sdeps.poll_get_id_kp_ok (spF + 0x3d0#64) idKpFut a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn pa sa))
    hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by dsimp only [rPollI, getIdentityKeyPairPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_72, hv_id, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rI2 hcsI2 => ?_
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paI, saI, hpaI, hsaI⟩
  have hsimdI2 : SimdV10To15Eq rb0 rI2 := simdV10To15Eq_step hsimdPI hcsI2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block idKpFut a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hid]; dsimp only [PollReadyIdentityKeyPairResultOwn]
  sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4, wMid5, w55, a63,
    hsp_id, hfold_ik, hfold_sk⟩ := b04_split_id_kp_sret_1 (spF + 0x3d0#64) ourIk ourIdSk
  refine reaches_apply_sub hsp_id (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields rI2
    { rI2 with sp := spF, x19 := a.futPtr, x23 := a.futPtr + 0x4da#64, x24 := spF + 0x360#64,
               x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64, x28 := a.cxPtr,
               x29 := spF + 0xc70#64 }
    (hsp := hcsI2.sp_eq) (h19 := hcsI2.x19_eq) (h23 := hcsI2.x23_eq) (h24 := hcsI2.x24_eq)
    (h25 := hcsI2.x25_eq) (h26 := hcsI2.x26_eq) (h28 := hcsI2.x28_eq) (h29 := hcsI2.x29_eq)]
  sym_steps 3; sym_bind_regs r928; mdp_exit_to bug04MdpAtom.id ctx 0x0928#64
  refine reaches_materialize_uninit (spF + 0x3b8#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  mdp_forget [(spF + 0xc0#64, 8)]
  mdp_merge_uninit (spF + 0xb8#64) [8, 8]
  refine reaches_with_fut_vt sdeps.vt_get_id_kp (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win0928Atom 0x0928 0 hmdp hno_ven b04Win0928Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 b04Win0928Atom.id 0x6c
  sym_steps to 0x50; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdI2)
  mdp_drop_noop pl bug04MdpAtom.id ctx b04Win0928Atom 0x0928 rPreD spF rem 0x5c#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := 0#64, x21 := idKpFut,
              x22 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x23 := a.futPtr + 0x4da#64,
              x24 := wMid4, x25 := wMid5, x26 := a.futPtr + 0x378#64, x27 := wMid2,
              x28 := wMid1, x29 := spF + 0xc70#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0928Atom 0x0928 (hdealloc_ok idKpFut 16 paI saI))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_bind_regs rF6c
  have hsimdF6c : SimdV10To15Eq rb0 rF6c := mdp_simd_after_call hsimdD hcsDeF
  mdp_exit_to bug04MdpAtom.id ctx 0x0f6c#64
  have hp_b8 := (ptsToU64_pair_eq (spF + 0xb8#64) wMid0 a.cxPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_b8; sep_rw [hp_b8]
  mdp_forget_u64s (a.futPtr + 0x4e0#64) [_, _]
  mdp_forget_u64s (spF + 0x3d8#64) [_, _, _, _, _, _, _]
  mdp_forget [(spF + 0x3d0#64, 8), (spF + 0x410#64, 1)]
  refine reaches_forget_at (spF + 0x411#64) 7 ?_ (hlen := hl7K)
  mdp_merge_uninit (spF + 0x3bf#64) [17, 8, 56, 1, 7, 0x7c8]
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, leBytes32_word32_4,
    trunc8_zext64, List.take, List.drop]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont a0 a1 a2 a3 a4 a5 a6 a63 skHead7 wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55
      rF6c paI saI hfold_ik hfold_sk rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdF6c hpaI hsaI)

/-- First half of Bob staging (`b04Win0f6cAtom + 0x00..0xf0`): reassembles `(ourIk, ourIdSk)`
at `a.futPtr + 0x780`, stages `RecipientParameters` fields onto `spF`, and calls
`IdentityKey::is_same_account`. -/
private theorem b04_bob_stage_pre_0f6c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded b04Win0f6cAtom
      (shiftAtomPl pl bug04MdpAtom.id b04Win0f6cAtom.id 0x0f6c) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    (dqCt dqLoc dqRem : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 8)
    (pm : PreKeySignalMessage) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (kemBs opkBs : List (BitVec 8)) (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8) (skHead7 : List (BitVec 8))
    (wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64)
    (hfold_ik : ([a0, a1, a2, a3, a4, a5, a6] ++ leBytes64 wMid0 ++ leBytes64 wMid1 ++
        leBytes64 wMid2 ++ leBytes64 wMid3 = ourIk.publicKey.bytes.toList ++ skHead7) ∧
      skHead7.length = 7)
    (hfold_sk : skHead7 ++ leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63] =
      ourIdSk.bytes.toList)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (ha : B04MdpArgsValid a) (hspF_al : spF.toNat % 16 = 0) (hrem : 1184 ≤ rem)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_23 : r.x23 = a.futPtr + 0x4da#64)
    (hr_24 : r.x24 = wMid4) (hr_25 : r.x25 = wMid5) (hr_26 : r.x26 = a.futPtr + 0x378#64)
    (hr_27 : r.x27 = wMid2) (hr_28 : r.x28 = wMid1) (hr_29 : r.x29 = spF + 0xc70#64)
    (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug04MdpAtom.id b04Win0f6cAtom.id 0x0f6c
    Reaches onExit (plS.atomAddr b04Win0f6cAtom.id)
      ((CodeAtomLoaded b04Win0f6cAtom plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
        B04PpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
        ptsTo (a.futPtr + 0x3c0#64) .full kemBs ∗
        ptsToU64 (a.futPtr + 0x470#64) .full (a.ctPtr + 0x90#64) ∗
        ptsTo (a.futPtr + 0x498#64) .full opkBs ∗
        ptsToU8 (a.futPtr + 0x4d9#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x780#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
        ptsToU64 (spF + 0xb8#64) .full wMid0 ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToU64 (spF + 0xe0#64) .full wMid3 ∗
        ptsTo (spF + 0x3b8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToUninit (spF + 0x3d0#64) 65 ∗ ptsToUninit (spF + 0x550#64) 32 ∗
        ptsToUninit (spF + 0x690#64) 32 ∗ ptsToUninit (spF + 0x7d0#64) 32 ∗
        ptsToUninit (spF + 0x920#64) 64 ∗ ptsToUninit (spF + 0xa80#64) 64 ∗
        ptsToU64 (spF + 0xbe0#64) .full w55 ∗ ptsToU8 (spF + 0xbe8#64) .full a63)
      (fun pc' => ⌜pc' = plS.atomAddr b04Win0f6cAtom.id + 0xf0#64⌝ ∗
        ∃ₛ rSa, ⌜rSa.sp = spF ∧
          rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64) ∧
          rSa.x19 = a.futPtr ∧ rSa.x20 = a.ctPtr + 0x90#64 ∧
          rSa.x21 = spF + 0x360#64 ∧ rSa.x22 = spF + 0xa80#64 ∧
          rSa.x23 = spF + 0x920#64 ∧ rSa.x24 = a.futPtr + 0x380#64 ∧
          rSa.x26 = a.futPtr + 0x378#64 ∧ rSa.x29 = spF + 0xc70#64 ∧
          SimdV10To15Eq rb0 rSa⌝ ∗
        regsOwn rSa ∗ StackBelow spF rem ∗ B04PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3c0#64) 0x20 ∗
        ptsToU64 (a.futPtr + 0x470#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x498#64) 65 ∗
        ptsToU8 (a.futPtr + 0x4d9#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x780#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
        ptsToUninit (spF + 0xb8#64) 8 ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToUninit (spF + 0xe0#64) 8 ∗
        ptsToUninit (spF + 0x3b8#64) 7 ∗
        ptsToU128 (spF + 0x3d0#64) .full (word128OfBytesLE opkBs 0) ∗
        ptsTo (spF + 0x3e0#64) .full
          (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
            leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
        ptsToU128 (spF + 0x400#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
        ptsToU8 (spF + 0x410#64) .full (opkBs.getD 64 0#8) ∗
        ptsTo (spF + 0x550#64) .full kemBs ∗
        ptsTo (spF + 0x690#64) .full pm.identityKey.publicKey.bytes.toList ∗
        ptsToU128 (spF + 0x7d0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x7e0#64) .full (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
        ptsTo (spF + 0x920#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo (spF + 0x940#64) .full ourIdSk.bytes.toList ∗
        ptsTo (spF + 0xa80#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (spF + 0xaa0#64) .full ourSpkKp.privateKey.bytes.toList ∗
        ptsToUninit (spF + 0xbe0#64) 9) := by
  dsimp only; let plS := shiftAtomPl pl bug04MdpAtom.id b04Win0f6cAtom.id 0x0f6c
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have _ := hspF_al; have _ := hrem
  have hcode : CodeAtomLoaded b04Win0f6cAtom plS ∗ ctx ⊢ CodeAtomLoaded b04Win0f6cAtom plS :=
    sepConj_elim_left _ _
  have hven := LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_no_veneers
    (parentId := bug04MdpAtom.id) (subId := b04Win0f6cAtom.id) (startOff := 0x0f6c) hno_ven
  have _ := hcode; have _ := hven b04Win0f6cAtom.id 0xec
  (conv => arg 3; dsimp only [B04PpiEnv, KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt])
  sym_open_inv as ⟨_, _, _, hb_bk, hb_ik⟩
  refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqLoc lName lDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨lDev32, hlDev⟩
  refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rDev32, hrDev⟩
  mdp_split_uninit (a.futPtr + 0x780#64) [7, 8, 8, 8, 8, 8, 8, 8, 1]
  mdp_split_uninit (spF + 0x3d0#64) [16, 32, 16, 1]
  mdp_split_uninit (spF + 0x7d0#64) [16, 16]
  mdp_split_uninit (spF + 0x920#64) [32, 32]
  mdp_split_uninit (spF + 0xa80#64) [32, 32]
  have hopk_s := split_ptsTo65_qwords4_u8 (a.futPtr + 0x498#64) hlOpk
  have hbk_s := split_ptsTo32_dq (a.ctPtr + 0xa8#64) dqCt (bs := pm.baseKey.bytes.toList) pm.baseKey.bytes.2
  have hik_s := split_ptsTo32_dq (a.ctPtr + 0xc8#64) dqCt
    (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_s hbk_s hik_s
  sep_rw [Entails.of_eq hopk_s, Entails.of_eq hbk_s, Entails.of_eq hik_s]
  refine reaches_materialize_uninit (a.futPtr + 0x780#64) 7 (by sep_frame; exact Entails.rfl)
    fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r
    { r with sp := spF, x19 := a.futPtr, x23 := a.futPtr + 0x4da#64, x24 := wMid4,
             x25 := wMid5, x26 := a.futPtr + 0x378#64, x27 := wMid2, x28 := wMid1,
             x29 := spF + 0xc70#64 }
    (hsp := hr_sp) (h19 := hr_19) (h23 := hr_23) (h24 := hr_24) (h25 := hr_25)
    (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x4c
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, leBytes32_word32_4,
    List.length_cons, List.length_nil, List.nil_append, List.cons_append, Nat.reduceAdd,
    List.take, List.drop]
  let ik31 := [a0, a1, a2, a3, a4, a5, a6] ++ leBytes64 wMid0 ++ leBytes64 wMid1 ++ leBytes64 wMid2
  have hik31_join :
      (ptsTo (a.futPtr + 0x780#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsTo (a.futPtr + 0x787#64) .full (leBytes64 wMid0) ∗
        ptsTo (a.futPtr + 0x78f#64) .full (leBytes64 wMid1) ∗
        ptsTo (a.futPtr + 0x797#64) .full (leBytes64 wMid2)) =
      ptsTo (a.futPtr + 0x780#64) .full ik31 := by
    have h1 := ptsTo_append (addr := a.futPtr + 0x780#64) (dq := .full)
      (bs1 := [a0, a1, a2, a3, a4, a5, a6]) (bs2 := leBytes64 wMid0) (by simp)
    have h2 := ptsTo_append (addr := a.futPtr + 0x780#64) (dq := .full)
      (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ leBytes64 wMid0) (bs2 := leBytes64 wMid1) (by simp)
    have h3 := ptsTo_append (addr := a.futPtr + 0x780#64) (dq := .full)
      (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ leBytes64 wMid0 ++ leBytes64 wMid1)
      (bs2 := leBytes64 wMid2) (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil,
      show ∀ x : BitVec 64, (leBytes64 x).length = 8 by simp, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
    dsimp only [ik31]; rw [h3, h2, h1, sepConj_assoc, sepConj_assoc]
  have hik31_len : ik31.length = 31 := by simp [ik31]
  have hik31_pfx : AtomSep.Pure.readSlice ik31 0 16 = AtomSep.Pure.readSlice ourIk.publicKey.bytes.toList 0 16 := by
    have ht : (ik31 ++ leBytes64 wMid3).take 16 = (ourIk.publicKey.bytes.toList ++ skHead7).take 16 :=
      congrArg (List.take 16) hfold_ik.1
    rw [List.take_append_of_le_length (l₁ := ik31) (by omega),
        List.take_append_of_le_length (l₁ := ourIk.publicKey.bytes.toList) (by simp)] at ht
    simpa only [AtomSep.Pure.readSlice, List.drop_zero] using ht
  sep_rw [Entails.of_eq hik31_join]
  sym_steps to 0x60
  have hik_fold :
      (ptsTo (a.futPtr + 0x780#64) .full ik31 ∗ ptsTo (a.futPtr + 0x79f#64) .full (leBytes64 wMid3)) =
      (ptsTo (a.futPtr + 0x780#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo (a.futPtr + 0x7a0#64) .full skHead7) := by
    have h1 := ptsTo_append (addr := a.futPtr + 0x780#64) (dq := .full)
      (bs1 := ik31) (bs2 := leBytes64 wMid3) (by simp [ik31])
    have h2 := ptsTo_append (addr := a.futPtr + 0x780#64) (dq := .full)
      (bs1 := ourIk.publicKey.bytes.toList) (bs2 := skHead7) (by simp [hfold_ik.2])
    have hik_len : ourIk.publicKey.bytes.toList.length = 32 := by simp
    simp only [hik31_len, hik_len, BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [← h1, show ik31 ++ leBytes64 wMid3 = ourIk.publicKey.bytes.toList ++ skHead7 from hfold_ik.1, h2]
  sep_rw [Entails.of_eq hik_fold]
  sym_steps to 0x78
  let sk23 := skHead7 ++ leBytes64 wMid4 ++ leBytes64 wMid5
  have hsk23_len : sk23.length = 23 := by simp [sk23, hfold_ik.2]
  have hsk23_join :
      (ptsTo (a.futPtr + 0x7a0#64) .full skHead7 ∗
        ptsTo (a.futPtr + 0x7a7#64) .full (leBytes64 wMid4) ∗
        ptsTo (a.futPtr + 0x7af#64) .full (leBytes64 wMid5)) =
      ptsTo (a.futPtr + 0x7a0#64) .full sk23 := by
    have h1 := ptsTo_append (addr := a.futPtr + 0x7a0#64) (dq := .full)
      (bs1 := skHead7) (bs2 := leBytes64 wMid4) (by simp [hfold_ik.2])
    have h2 := ptsTo_append (addr := a.futPtr + 0x7a0#64) (dq := .full)
      (bs1 := skHead7 ++ leBytes64 wMid4) (bs2 := leBytes64 wMid5) (by simp [hfold_ik.2])
    simp only [List.length_append, hfold_ik.2,
      show ∀ x : BitVec 64, (leBytes64 x).length = 8 by simp, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    dsimp only [sk23]; rw [h2, h1, sepConj_assoc]
  have hsk23_pfx : AtomSep.Pure.readSlice sk23 0 16 = AtomSep.Pure.readSlice ourIdSk.bytes.toList 0 16 := by
    have ht := congrArg (List.take 16) hfold_sk
    rw [show skHead7 ++ leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63] =
          sk23 ++ (leBytes64 w55 ++ [a63]) by simp [sk23, List.append_assoc],
        List.take_append_of_le_length (l₁ := sk23) (by omega)] at ht
    simpa only [AtomSep.Pure.readSlice, List.drop_zero] using ht
  sep_rw [Entails.of_eq hsk23_join]
  sym_steps to 0x84
  have hsk_fold :
      (ptsTo (a.futPtr + 0x7a0#64) .full sk23 ∗
        ptsTo (a.futPtr + 0x7b7#64) .full (leBytes64 w55) ∗
        ptsTo (a.futPtr + 0x7bf#64) .full [a63]) =
      ptsTo (a.futPtr + 0x7a0#64) .full ourIdSk.bytes.toList := by
    have h1 := ptsTo_append (addr := a.futPtr + 0x7a0#64) (dq := .full)
      (bs1 := sk23) (bs2 := leBytes64 w55) (by simp [sk23, hfold_ik.2])
    have h2 := ptsTo_append (addr := a.futPtr + 0x7a0#64) (dq := .full)
      (bs1 := sk23 ++ leBytes64 w55) (bs2 := [a63]) (by simp [sk23, hfold_ik.2])
    simp only [List.length_append, show sk23.length = 23 by simp [sk23, hfold_ik.2],
      show (leBytes64 w55).length = 8 from rfl, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [← hfold_sk, show skHead7 ++ leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63] =
        (sk23 ++ leBytes64 w55) ++ [a63] by rfl, h2, h1, sepConj_assoc]
  simp only [trunc8_zext64]
  sep_rw [Entails.of_eq hsk_fold]
  sym_steps to 0xec
  rw [hik31_pfx, hsk23_pfx]
  sep_rw [Entails.of_eq hik_s.symm, Entails.of_eq hbk_s.symm]
  have hik_o : ptsTo (a.futPtr + 0x780#64) .full ourIk.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.futPtr + 0x780#64) .full ourIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  have hik_t : ptsTo (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp hb_ik, emp_sepConj]; exact Entails.rfl
  have hpack_spk :
      (ptsTo (a.futPtr + 0x380#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (a.futPtr + 0x3a0#64) .full ourSpkKp.privateKey.bytes.toList) ⊢
      KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp := by
    dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    repeat rw [pure_eq_emp (by bv_omega)]
    simp only [emp_sepConj]; exact Entails.rfl
  have hpack_bk : ptsTo (a.ctPtr + 0xa8#64) dqCt pm.baseKey.bytes.toList ⊢
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp hb_bk, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hik_o (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hik_t (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_spk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_bk (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0f6cAtom 0x0f6c
    (pext.identity_key_same_account_ok (a.futPtr + 0x780#64) a.localAddrPtr (a.ctPtr + 0xc8#64)
      a.remoteAddrPtr .full dqLoc dqCt dqRem ourIk lName lDev32 pm.identityKey rName rDev32))
  sym_bind_regs rSa; have hcsSa := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hx0_sa⟩
  have hsimdSa : SimdV10To15Eq rb0 rSa := mdp_simd_after_call hsimd hcsSa
  refine reaches_apply_sub (Entails.trans
      (protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev32)
      (by rw [hlDev]; exact Entails.rfl)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.trans
      (protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev32)
      (by rw [hrDev]; exact Entails.rfl)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (a.futPtr + 0x3c0#64) 32 ?_ (hlen := hlKem)
  refine reaches_forget_reloc (reloc_idKey .full ourIk) (a.futPtr + 0x780#64) (by bv_omega)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (a.futPtr + 0x7a0#64) 32 ?_ (hlen := by simp)
  mdp_forget [(a.futPtr + 0x498#64, 16), (a.futPtr + 0x4a8#64, 16), (a.futPtr + 0x4b8#64, 16),
    (a.futPtr + 0x4c8#64, 16), (a.futPtr + 0x4d8#64, 1), (spF + 0xb8#64, 8), (spF + 0xe0#64, 8),
    (spF + 0x3b8#64, 7), (spF + 0xbe0#64, 8), (spF + 0xbe8#64, 1)]
  mdp_merge_uninit (a.futPtr + 0x498#64) [16, 16, 16, 16, 1]
  mdp_merge_uninit (a.futPtr + 0x780#64) [32, 32]
  mdp_merge_uninit (spF + 0xbe0#64) [8, 1]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rSa)
  exact pure_sepConj_intro_left ⟨rfl, by dsimp only [rSa]; exact hx0_sa, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, hsimdSa⟩
    (Entails.trans (by
      dsimp only [B04PpiEnv, ptsToU64, ptsToU8, ptsToU128]
      rw [b04_leBytes128_rs32_eq (bs := ourIk.publicKey.bytes.toList) (by simp)]
      rw [b04_leBytes128_rs32_eq (bs := ourIdSk.bytes.toList) (by simp)]
      try rw [readSlice_0_32 (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
      try rw [readSlice_0_32 (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
      try rw [readSlice_0_32 (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
      try rw [readSlice_0_32 (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := kemBs) hlKem]
      try rw [leBytes128_drop16_eq (bs := pm.identityKey.publicKey.bytes.toList)
        pm.identityKey.publicKey.bytes.2]
      simp only [trunc8_zext64, show BitVec.truncate 8 0#64 = 0#8 from rfl]
      sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-- Second half of Bob staging (`b04Win0f6cAtom + 0xf0..0x17c`): copies staged fields into
`RecipientParamsOwn` at `a.futPtr + 0x640` and clears temporary stack buffers. -/
private theorem b04_bob_stage_post_105c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded b04Win0f6cAtom
      (shiftAtomPl pl bug04MdpAtom.id b04Win0f6cAtom.id 0x0f6c) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 rSa : MachineRegs) (spF : BitVec 64)
    (lName rName : List (BitVec 8)) (pm : PreKeySignalMessage)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (ourOpkKp : Option KeyPair) (kpkPub kpkSec : List (BitVec 8))
    (kemBs opkBs : List (BitVec 8)) (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (ha : B04MdpArgsValid a) (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : rSa.sp = spF)
    (hr_0 : rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64))
    (hr_19 : rSa.x19 = a.futPtr) (hr_20 : rSa.x20 = a.ctPtr + 0x90#64)
    (hr_21 : rSa.x21 = spF + 0x360#64) (hr_22 : rSa.x22 = spF + 0xa80#64)
    (hr_23 : rSa.x23 = spF + 0x920#64) (hr_24 : rSa.x24 = a.futPtr + 0x380#64)
    (hr_26 : rSa.x26 = a.futPtr + 0x378#64) (hr_29 : rSa.x29 = spF + 0xc70#64)
    (hsimd : SimdV10To15Eq rb0 rSa) :
    let plS := shiftAtomPl pl bug04MdpAtom.id b04Win0f6cAtom.id 0x0f6c
    Reaches onExit (plS.atomAddr b04Win0f6cAtom.id + 0xf0#64)
      ((CodeAtomLoaded b04Win0f6cAtom plS ∗ ctx) ∗ regsOwn rSa ∗
        ptsToUninit (a.futPtr + 0x640#64) 0x130 ∗
        (ptsTo (a.futPtr + 0x700#64) .full kemBs -∗
          KemKeyPairOwn m.Block (a.futPtr + 0x700#64) .full kpkPub kpkSec) ∗
        (ptsTo (a.futPtr + 0x728#64) .full opkBs -∗
          OptKeyPairAt (a.futPtr + 0x728#64) .full ourOpkKp) ∗
        ptsToU128 (spF + 0x3d0#64) .full (word128OfBytesLE opkBs 0) ∗
        ptsTo (spF + 0x3e0#64) .full
          (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
            leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
        ptsToU128 (spF + 0x400#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
        ptsToU8 (spF + 0x410#64) .full (opkBs.getD 64 0#8) ∗
        ptsTo (spF + 0x550#64) .full kemBs ∗
        ptsTo (spF + 0x690#64) .full pm.identityKey.publicKey.bytes.toList ∗
        ptsToU128 (spF + 0x7d0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x7e0#64) .full (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
        ptsTo (spF + 0x920#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo (spF + 0x940#64) .full ourIdSk.bytes.toList ∗
        ptsTo (spF + 0xa80#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (spF + 0xaa0#64) .full ourSpkKp.privateKey.bytes.toList)
      (fun pc' => ⌜pc' = plS.atomAddr b04Win0f6cAtom.id + 0x17c#64⌝ ∗
        ∃ₛ rOut, ⌜rOut.sp = spF ∧ rOut.x0 = a.futPtr + 0x640#64 ∧
          rOut.x1 = a.futPtr + 0x380#64 ∧ rOut.x8 = spF + 0x3d0#64 ∧
          rOut.x19 = a.futPtr ∧ rOut.x21 = spF + 0x3d0#64 ∧ rOut.x26 = a.futPtr + 0x378#64 ∧
          rOut.x29 = spF + 0xc70#64 ∧ SimdV10To15Eq rb0 rOut⌝ ∗
        regsOwn rOut ∗
        RecipientParamsOwn m.Block (a.futPtr + 0x640#64) (a.ctPtr + 0x90#64) .full
          ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
          (isSameAccountBool ourIk lName pm.identityKey rName) ∗
        ptsToUninit (spF + 0x3d0#64) 65 ∗ ptsToUninit (spF + 0x550#64) 32 ∗
        ptsToUninit (spF + 0x690#64) 32 ∗ ptsToUninit (spF + 0x7d0#64) 32 ∗
        ptsToUninit (spF + 0x920#64) 64 ∗ ptsToUninit (spF + 0xa80#64) 64) := by
  dsimp only; let plS := shiftAtomPl pl bug04MdpAtom.id b04Win0f6cAtom.id 0x0f6c
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have _ := hspF_al
  have hcode : CodeAtomLoaded b04Win0f6cAtom plS ∗ ctx ⊢ CodeAtomLoaded b04Win0f6cAtom plS :=
    sepConj_elim_left _ _
  have _ := hcode
  mdp_split_uninit (a.futPtr + 0x640#64)
    [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 32, 32, 1, 1, 6]
  refine reaches_materialize_uninit (a.futPtr + 0x76a#64) 6 (by sep_frame; exact Entails.rfl)
    fun pad6 hl6 => ?_
  rw [regs_eq_of_fields rSa
    { rSa with sp := spF,
               x0 := if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64,
               x19 := a.futPtr, x20 := a.ctPtr + 0x90#64, x21 := spF + 0x360#64,
               x22 := spF + 0xa80#64, x23 := spF + 0x920#64, x24 := a.futPtr + 0x380#64,
               x26 := a.futPtr + 0x378#64, x29 := spF + 0xc70#64 }
    (hsp := hr_sp) (h0 := hr_0) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21) (h22 := hr_22)
    (h23 := hr_23) (h24 := hr_24) (h26 := hr_26) (h29 := hr_29)]
  sym_steps to 0x17c; sym_bind_regs rOut
  have hjoin16 : ∀ (p : BitVec 64) (bs : List (BitVec 8)), bs.length = 32 →
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) = ptsTo p .full bs := by
    intro p bs hl
    have hp := (ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE bs 0))
      (bs2 := leBytes128 (word128OfBytesLE bs 16)) (by simp)).symm
    rw [show (leBytes128 (word128OfBytesLE bs 0)).length = 16 from rfl, leBytes128_pair32_eq hl] at hp
    exact hp
  have hjoin16d : ∀ (p : BitVec 64) (bs : List (BitVec 8)), bs.length = 32 →
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (bs.drop 16) 0))) = ptsTo p .full bs := by
    intro p bs hl
    have hp := (ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE bs 0))
      (bs2 := leBytes128 (word128OfBytesLE (bs.drop 16) 0)) (by simp)).symm
    rw [show (leBytes128 (word128OfBytesLE bs 0)).length = 16 from rfl, leBytes128_drop16_eq hl] at hp
    exact hp
  try rw [readSlice_0_32 (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
  try rw [readSlice_0_32 (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
  try rw [readSlice_0_32 (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
  try rw [readSlice_0_32 (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
  try rw [readSlice_0_32 (bs := kemBs) hlKem]
  try rw [readSlice_0_32 (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2]
  have h640 := hjoin16 (a.futPtr + 0x640#64) ourIk.publicKey.bytes.toList ourIk.publicKey.bytes.2
  have h660 := hjoin16 (a.futPtr + 0x660#64) ourIdSk.bytes.toList ourIdSk.bytes.2
  have h680 := hjoin16 (a.futPtr + 0x680#64) ourSpkKp.publicKey.bytes.toList ourSpkKp.publicKey.bytes.2
  have h6a0 := hjoin16 (a.futPtr + 0x6a0#64) ourSpkKp.privateKey.bytes.toList ourSpkKp.privateKey.bytes.2
  have h6c0 := hjoin16 (a.futPtr + 0x6c0#64) pm.identityKey.publicKey.bytes.toList pm.identityKey.publicKey.bytes.2
  have h6e0 := hjoin16d (a.futPtr + 0x6e0#64) pm.baseKey.bytes.toList pm.baseKey.bytes.2
  have h700 := hjoin16 (a.futPtr + 0x700#64) kemBs hlKem
  simp only [BitVec.add_assoc, BitVec.reduceAdd, trunc8_zext64] at h640 h660 h680 h6a0 h6c0 h6e0 h700 ⊢
  sep_rw [Entails.of_eq h640, Entails.of_eq h660, Entails.of_eq h680, Entails.of_eq h6a0,
          Entails.of_eq h6c0, Entails.of_eq h6e0, Entails.of_eq h700]
  have hopk_d : (ptsTo (a.futPtr + 0x728#64) .full
        (leBytes128 (word128OfBytesLE opkBs 0) ++
          leBytes128 (word128OfBytesLE (opkBs.drop 16) 0)) ∗
      ptsTo (a.futPtr + 0x748#64) .full
        (leBytes128 (word128OfBytesLE (opkBs.drop 32) 0) ++
          leBytes128 (word128OfBytesLE (opkBs.drop 48) 0)) ∗
      ptsTo (a.futPtr + 0x768#64) .full [opkBs.getD 64 0#8]) = ptsTo (a.futPtr + 0x728#64) .full opkBs := by
    have hs := (split_ptsTo65_qwords4_u8 (a.futPtr + 0x728#64) hlOpk).symm
    have hp1 := ptsTo_append (addr := a.futPtr + 0x728#64) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE opkBs 0))
      (bs2 := leBytes128 (word128OfBytesLE (opkBs.drop 16) 0)) (by simp)
    have hp2 := ptsTo_append (addr := a.futPtr + 0x748#64) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (opkBs.drop 32) 0))
      (bs2 := leBytes128 (word128OfBytesLE (opkBs.drop 48) 0)) (by simp)
    dsimp only [ptsToU128, ptsToU8] at hs
    simp only [show (leBytes128 _).length = 16 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at hs hp1 hp2
    rw [hp1, hp2, ← hs]; sep_perm
  sep_rw [Entails.of_eq hopk_d]
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x700#64) .full kemBs)
    (KemKeyPairOwn m.Block (a.futPtr + 0x700#64) .full kpkPub kpkSec))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x728#64) .full opkBs)
    (OptKeyPairAt (a.futPtr + 0x728#64) .full ourOpkKp))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (b04_pack_recipientParams m.Block a.futPtr a.ctPtr ourIk ourIdSk ourSpkKp
    pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
    (isSameAccountBool ourIk lName pm.identityKey rName) pad6 hfut_bnd hl6)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x550#64) 32 ?_ (hlen := hlKem)
  mdp_forget [(spF + 0x3d0#64, 16), (spF + 0x3e0#64, 32), (spF + 0x400#64, 16),
    (spF + 0x410#64, 1), (spF + 0x690#64, 32), (spF + 0x7d0#64, 16), (spF + 0x7e0#64, 16),
    (spF + 0x920#64, 32), (spF + 0x940#64, 32), (spF + 0xa80#64, 32), (spF + 0xaa0#64, 32)]
  mdp_merge_uninit (spF + 0x3d0#64) [16, 32, 16, 1]
  mdp_merge_uninit (spF + 0x7d0#64) [16, 16]
  mdp_merge_uninit (spF + 0x920#64) [32, 32]
  mdp_merge_uninit (spF + 0xa80#64) [32, 32]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-- Executes `initialize_bob_session`, copies `bobSd0` to `a.futPtr + 0x4e0`, and launches
`get_local_registration_id` (`b04Win0f6cAtom + 0x17c..0x1f8 -> +0x089c`). -/
private theorem b04_bob_exec_10e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rBobPre : MachineRegs} {rem pa sa : Nat} {dqCt : Dfrac}
    {lName rName : List (BitVec 8)} {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))} {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {ourSpkKp : KeyPair} {ourOpkKp : Option KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {bobSd0 : ProtoSessionData} {post : BitVec 64 → SepProp}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + pops.callStack ≤ rem)
    (hpa : pops.callPhys + mallocPhysCost 16 ≤ pa)
    (hsa : pops.callSlots + mallocSlotsCost 16 ≤ sa)
    (hterm : Kyber1024DecapsTerminates kpkSec)
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext ourOpkKp
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext ourOpkKp)
    (hmlkem : pops.allowMlKem)
    (hB_sp : rBobPre.sp = rb0.sp - 0xcd0#64) (hB_0 : rBobPre.x0 = a.futPtr + 0x640#64)
    (hB_1 : rBobPre.x1 = a.futPtr + 0x380#64) (hB_8 : rBobPre.x8 = (rb0.sp - 0xcd0#64) + 0x3d0#64)
    (hB_19 : rBobPre.x19 = a.futPtr) (hB_21 : rBobPre.x21 = (rb0.sp - 0xcd0#64) + 0x3d0#64)
    (hB_26 : rBobPre.x26 = a.futPtr + 0x378#64)
    (hB_29 : rBobPre.x29 = (rb0.sp - 0xcd0#64) + 0xc70#64)
    (hsimdBP : SimdV10To15Eq rb0 rBobPre)
    (hcont : ∀ (localRegFut : BitVec 64) (r89c : MachineRegs) (pa' sa' : Nat),
      r89c.sp = rb0.sp - 0xcd0#64 → r89c.x0 = localRegFut →
      r89c.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id → r89c.x19 = a.futPtr →
      r89c.x20 = a.futPtr + 0x380#64 → r89c.x23 = a.futPtr + 0x4da#64 →
      r89c.x25 = a.pollSretPtr → r89c.x26 = a.futPtr + 0x378#64 →
      r89c.x28 = a.cxPtr → r89c.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r89c →
      pa - (pops.callPhys + mallocPhysCost 16) ≤ pa' →
      sa - (pops.callSlots + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x089c#64)
        (ctx ∗ regsOwn r89c ∗ StackBelow spF rem ∗ B04PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
          ptsToUninit (a.futPtr + 0x470#64) 0x69 ∗
          SessionStructureOwn m.Block (a.futPtr + 0x4e0#64) .full bobSd0 ∗
          ptsToU64 (a.futPtr + 0x638#64) .full (a.futPtr + 0x4e0#64) ∗
          ptsToUninit (a.futPtr + 0x640#64) 0xc0 ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x700#64) .full kpkPub kpkSec ∗
          ptsToUninit (a.futPtr + 0x720#64) 0x50 ∗
          ptsToU64 (a.futPtr + 0x770#64) .full localRegFut ∗
          ptsToU64 (a.futPtr + 0x778#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
          BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    let plS := shiftAtomPl pl bug04MdpAtom.id b04Win0f6cAtom.id 0x0f6c
    Reaches onExit (plS.atomAddr b04Win0f6cAtom.id + 0x17c#64)
      ((CodeAtomLoaded b04Win0f6cAtom plS ∗ ctx) ∗ regsOwn rBobPre ∗ StackBelow spF rem ∗
        B04PpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
        ptsToU64 (a.futPtr + 0x470#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x478#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x498#64) 65 ∗
        ptsToUninit (a.futPtr + 0x4e0#64) 0x158 ∗ ptsToUninit (a.futPtr + 0x638#64) 8 ∗
        RecipientParamsOwn m.Block (a.futPtr + 0x640#64) (a.ctPtr + 0x90#64) .full
          ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
          (isSameAccountBool ourIk lName pm.identityKey rName) ∗
        ptsToUninit (a.futPtr + 0x770#64) 8 ∗ ptsToUninit (a.futPtr + 0x778#64) 8 ∗
        RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ((RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
          PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey) -∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs) ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 8 ∗ ptsToUninit (spF + 0xe0#64) 8 ∗
        ptsToUninit (spF + 0xe8#64) 0x2d0 ∗ ptsToUninit (spF + 0x3b8#64) 7 ∗
        ptsToUninit (spF + 0x3bf#64) 17 ∗ ptsToUninit (spF + 0x3d0#64) 65 ∗
        ptsToUninit (spF + 0x411#64) 0x13f ∗ ptsToUninit (spF + 0x550#64) 32 ∗
        ptsToUninit (spF + 0x570#64) 0x120 ∗ ptsToUninit (spF + 0x690#64) 32 ∗
        ptsToUninit (spF + 0x6b0#64) 0x120 ∗ ptsToUninit (spF + 0x7d0#64) 32 ∗
        ptsToUninit (spF + 0x7f0#64) 0x130 ∗ ptsToUninit (spF + 0x920#64) 64 ∗
        ptsToUninit (spF + 0x960#64) 0x120 ∗ ptsToUninit (spF + 0xa80#64) 64 ∗
        ptsToUninit (spF + 0xac0#64) 0x120 ∗ ptsToUninit (spF + 0xbe0#64) 9 ∗
        ptsToUninit (spF + 0xbe9#64) 0x77 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  let plS := shiftAtomPl pl bug04MdpAtom.id b04Win0f6cAtom.id 0x0f6c
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_344 : (spF + 0x3d0#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hx29_spF : rb0.sp - 0x60#64 = spF + 0xc70#64 := by dsimp only [spF]; bv_omega
  have hcodeB : CodeAtomLoaded b04Win0f6cAtom plS ∗ ctx ⊢ CodeAtomLoaded b04Win0f6cAtom plS :=
    sepConj_elim_left _ _
  have hvenB := LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_no_veneers
    (parentId := bug04MdpAtom.id) (subId := b04Win0f6cAtom.id) (startOff := 0x0f6c) hno_ven
  have _ := hcodeB; have _ := hvenB b04Win0f6cAtom.id 0x17c
  have _ := hvenB b04Win0f6cAtom.id 0x1b0; have _ := hvenB b04Win0f6cAtom.id 0x1dc
  refine reaches_pers_extract (Entails.trans (sepConj_elim_right _ _) (mdp_vt_get_local_reg hvt))
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rBobPre
    { rBobPre with sp := spF, x0 := a.futPtr + 0x640#64, x1 := a.futPtr + 0x380#64,
                   x8 := spF + 0x3d0#64, x19 := a.futPtr, x21 := spF + 0x3d0#64,
                   x26 := a.futPtr + 0x378#64, x29 := spF + 0xc70#64 }
    (hsp := hB_sp) (h0 := hB_0) (h1 := hB_1) (h8 := hB_8) (h19 := hB_19)
    (h21 := hB_21) (h26 := hB_26) (h29 := hB_29)]
  mdp_merge_uninit (spF + 0x3d0#64) [65, 0x13f]
  mdp_split_uninit (spF + 0x3d0#64) [344, 0x28]
  mdp_merge_uninit (spF + 0xa80#64) [64, 0x120]
  mdp_split_uninit (spF + 0xa80#64) [288, 0x40]
  have hst_bob : pops.callStack ≤ rem := by omega
  have hpa_bob : pops.callPhys ≤ pa := by omega
  have hsa_bob : pops.callSlots ≤ sa := by omega
  have hterm_imp : pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey
      pm.baseKey kp.ciphertext ourOpkKp = true → Kyber1024DecapsTerminates kpkSec := fun _ => hterm
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0f6cAtom 0x0f6c
    (pext.initialize_bob_session_ok hmlkem (spF + 0x3d0#64) (a.futPtr + 0x640#64) (a.ctPtr + 0x90#64)
      (a.futPtr + 0x380#64) .full dqCt .full ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext ourOpkKp
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp pa sa))
  sym_bind_regs rBob; have hcsBob := ‹CalleeSavedPreserved _ _›
  have hsimdBob : SimdV10To15Eq rb0 rBob := mdp_simd_after_call hsimdBP hcsBob
  sym_open_inv as ⟨paB, saB, hpaB, hsaB⟩
  refine reaches_apply_sub (sepImp_mp_swap
    (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey)
    (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_recipientParams_keep_kem m.Block (a.futPtr + 0x640#64) (a.ctPtr + 0x90#64)
    ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
    (isSameAccountBool ourIk lName pm.identityKey rName) (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hbob]; dsimp only [SessionStructureResultOwn]
  refine reaches_apply_sub (relocHead_sessionStructure m.Block bobSd0 (spF + 0x3d0#64)
    (a.futPtr + 0x4e0#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs336, hw0, hl336⟩
  have hs_sp := split_ptsTo336_head48 (spF + 0x3d8#64) hl336
  have hd_jn := (split_ptsTo336_head48 (a.futPtr + 0x4e8#64) hl336).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_sp hd_jn
  sep_rw [Entails.of_eq hs_sp]
  mdp_split_uninit (a.futPtr + 0x4e0#64) [8, 8, 8, 8, 8, 8, 8, 288]
  sym_steps 8; sym_branch hbr_ok
  · exact False.elim (neg1_add1_ne_zero hw0.1 (by simpa using hbr_ok))
  have hmc_len : (bs336.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat := by
    simp [hl336]
  have hmc_a80 : (spF + 0xa80#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_408 : (spF + 0x408#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_518 : (a.futPtr + 0x518#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    bv_omega
  sym_steps 3
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0f6cAtom 0x0f6c
    (memcpy_uninit_of_code .full (bs336.drop 48) hmc_sym hmc_code))
  have hcsM1 := ‹CalleeSavedPreserved _ _›
  sym_steps 10
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0f6cAtom 0x0f6c
    (memcpy_uninit_of_code .full (bs336.drop 48) hmc_sym hmc_code))
  have hcsM2 := ‹CalleeSavedPreserved _ _›
  sep_rw [Entails.of_eq hd_jn]
  refine reaches_apply_sub (sepImp_mp_swap
    (ptsToU64 (a.futPtr + 0x4e0#64) .full w0 ∗ ptsTo (a.futPtr + 0x4e8#64) .full bs336)
    (SessionStructureOwn m.Block (a.futPtr + 0x4e0#64) .full bobSd0))
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  dsimp only [B04PpiEnv]
  sym_steps 5; sym_step; sym_bind_regs rCallLr
  have hsimdCL : SimdV10To15Eq rb0 rCallLr :=
    simdV10To15Eq_upd (mdp_simd_after_call (mdp_simd_after_call hsimdBob hcsM1) hcsM2)
  refine reaches_blr_call (rb := rCallLr) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0f6cAtom.id 0x0f6c).atomAddr
      b04Win0f6cAtom.id + 0x1f8#64)
    (liftSubSymOk bug04MdpAtom.id b04Win0f6cAtom 0x0f6c
      (sdeps.get_local_reg_ok a.identityStorePtr paB saB))
    hspF_al rfl (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [rCallLr, getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
        rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rLr1 hcsLr1 => ?_
  dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_lr⟩
  have hsimdLr1 : SimdV10To15Eq rb0 rLr1 := simdV10To15Eq_step hsimdCL hcsLr1
  sep_rw [ptsToU64_pair_eq (spF + 0xc8#64) (a.futPtr + 0x380#64) a.pollSretPtr]
  rw [regs_eq_of_fields rLr1
    { rLr1 with sp := spF, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
                x19 := a.futPtr, x26 := a.futPtr + 0x378#64, x29 := spF + 0xc70#64 }
    (hsp := hcsLr1.sp_eq) (h1 := hvt_lr) (h19 := hcsLr1.x19_eq)
    (h26 := hcsLr1.x26_eq) (h29 := hcsLr1.x29_eq)]
  sym_steps 6; sym_bind_regs r89c; mdp_exit_to bug04MdpAtom.id ctx 0x089c#64
  have hp_c8 := (ptsToU64_pair_eq (spF + 0xc8#64) (a.futPtr + 0x380#64) a.pollSretPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_c8; sep_rw [hp_c8]
  sep_rw [Entails.of_eq hs_sp.symm]
  mdp_forget [(a.futPtr + 0x470#64, 8), (spF + 0x3d0#64, 8)]
  refine reaches_forget_at (spF + 0x3d8#64) 336 ?_ (hlen := hl336)
  refine reaches_forget_at (spF + 0xa80#64) 288 ?_ (hlen := by simp [hl336])
  mdp_merge_uninit (a.futPtr + 0x470#64) [8, 0x20, 65]
  mdp_merge_uninit (spF + 0xd8#64)
    [8, 8, 0x2d0, 7, 17, 8, 336, 0x28, 32, 0x120, 32, 0x120, 32, 0x130, 64, 0x120, 288, 0x40, 9, 0x77]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [B04PpiEnv, ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont rLr1.x0 r89c (paB - mallocPhysCost 16) (saB - mallocSlotsCost 16)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hx29_spF.symm
      (simdV10To15Eq_upd hsimdLr1) (by omega) (by omega))

/-- Stage 2e (`+0x0f6c -> +0x089c`): builds `RecipientParameters`, calls `initialize_bob_session`,
copies `bobSd0` to `a.futPtr + 0x4e0`, and launches `get_local_registration_id`. -/
theorem b04_stage2e_bob_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rF6c : MachineRegs} {rem pa sa : Nat} {dqCt dqLoc dqRem : Dfrac}
    {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {ourOpkKp : Option KeyPair} {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData}
    {a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8} {skHead7 : List (BitVec 8)}
    {wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64} {post : BitVec 64 → SepProp}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + pops.callStack ≤ rem)
    (hpa : pops.callPhys + mallocPhysCost 16 ≤ pa)
    (hsa : pops.callSlots + mallocSlotsCost 16 ≤ sa)
    (hkp : pm.kyberPayload = some kp)
    (hterm : Kyber1024DecapsTerminates kpkSec)
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext ourOpkKp
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hfold_ik : ([a0, a1, a2, a3, a4, a5, a6] ++ leBytes64 wMid0 ++ leBytes64 wMid1 ++
        leBytes64 wMid2 ++ leBytes64 wMid3 = ourIk.publicKey.bytes.toList ++ skHead7) ∧
      skHead7.length = 7)
    (hfold_sk : skHead7 ++ leBytes64 wMid4 ++ leBytes64 wMid5 ++ leBytes64 w55 ++ [a63] =
      ourIdSk.bytes.toList)
    (hr_sp : rF6c.sp = rb0.sp - 0xcd0#64) (hr_19 : rF6c.x19 = a.futPtr)
    (hr_23 : rF6c.x23 = a.futPtr + 0x4da#64) (hr_24 : rF6c.x24 = wMid4)
    (hr_25 : rF6c.x25 = wMid5) (hr_26 : rF6c.x26 = a.futPtr + 0x378#64)
    (hr_27 : rF6c.x27 = wMid2) (hr_28 : rF6c.x28 = wMid1)
    (hr_29 : rF6c.x29 = (rb0.sp - 0xcd0#64) + 0xc70#64)
    (hsimd : SimdV10To15Eq rb0 rF6c)
    (hcont : ∀ (localRegFut : BitVec 64) (r89c : MachineRegs) (pa' sa' : Nat),
      r89c.sp = rb0.sp - 0xcd0#64 → r89c.x0 = localRegFut →
      r89c.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id → r89c.x19 = a.futPtr →
      r89c.x20 = a.futPtr + 0x380#64 → r89c.x23 = a.futPtr + 0x4da#64 →
      r89c.x25 = a.pollSretPtr → r89c.x26 = a.futPtr + 0x378#64 →
      r89c.x28 = a.cxPtr → r89c.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r89c →
      pa - (pops.callPhys + mallocPhysCost 16) ≤ pa' →
      sa - (pops.callSlots + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x089c#64)
        (ctx ∗ regsOwn r89c ∗ StackBelow spF rem ∗ B04PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
          ptsToUninit (a.futPtr + 0x3c0#64) 0x20 ∗
          ptsToUninit (a.futPtr + 0x470#64) 0x69 ∗
          ptsToU8 (a.futPtr + 0x4d9#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4db#64) 5 ∗
          SessionStructureOwn m.Block (a.futPtr + 0x4e0#64) .full bobSd0 ∗
          ptsToU64 (a.futPtr + 0x638#64) .full (a.futPtr + 0x4e0#64) ∗
          ptsToUninit (a.futPtr + 0x640#64) 0xc0 ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x700#64) .full kpkPub kpkSec ∗
          ptsToUninit (a.futPtr + 0x720#64) 0x50 ∗
          ptsToU64 (a.futPtr + 0x770#64) .full localRegFut ∗
          ptsToU64 (a.futPtr + 0x778#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x780#64) 0x40 ∗
          BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
          ptsToUninit (spF + 0xb8#64) 8 ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa' sa' ∗ Frame) post)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext ourOpkKp := by trivial)
    (hmlkem : pops.allowMlKem := by trivial) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0f6c#64)
      (ctx ∗ regsOwn rF6c ∗ StackBelow spF rem ∗ B04PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3c0#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x470#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x478#64) 0x20 ∗
        OptKeyPairAt (a.futPtr + 0x498#64) .full ourOpkKp ∗
        ptsToU8 (a.futPtr + 0x4d9#64) .full 1#8 ∗
        ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4db#64) 5 ∗
        ptsToUninit (a.futPtr + 0x4e0#64) 16 ∗
        ptsToUninit (a.futPtr + 0x4f0#64) 0x2d0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
        ptsToU64 (spF + 0xb8#64) .full wMid0 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 8 ∗
        ptsToU64 (spF + 0xe0#64) .full wMid3 ∗
        ptsToUninit (spF + 0xe8#64) 0x2d0 ∗
        ptsTo (spF + 0x3b8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToUninit (spF + 0x3bf#64) 0x821 ∗
        ptsToU64 (spF + 0xbe0#64) .full w55 ∗
        ptsToU8 (spF + 0xbe8#64) .full a63 ∗
        ptsToUninit (spF + 0xbe9#64) 0x77 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  mdp_merge_uninit (a.futPtr + 0x4e0#64) [16, 0x2d0]
  mdp_split_uninit (a.futPtr + 0x4e0#64) [0x158, 8, 0x130, 8, 8, 0x40]
  mdp_split_uninit (spF + 0x3bf#64) [17, 65, 0x13f, 32, 0x120, 32, 0x120, 32, 0x130, 64, 0x120, 64, 0x120]
  refine reaches_apply_sub (reloc_kemKeyPair m.Block kpkPub kpkSec (a.futPtr + 0x3c0#64)
    (a.futPtr + 0x700#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kemBs, hlKem⟩
  refine reaches_apply_sub (reloc_optKeyPair ourOpkKp (a.futPtr + 0x498#64)
    (a.futPtr + 0x728#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨opkBs, hlOpk⟩
  refine reaches_apply_sub (pksm_lens_bob m.Block a.ctPtr dqCt pm kp innerAddrs hkp)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win0f6cAtom 0x0f6c 0 hmdp hno_ven b04Win0f6cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun _ _ => ?_
  refine reaches_apply_sub (mdp_dup_sub (CodeAtomLoaded b04Win0f6cAtom
      (shiftAtomPl pl bug04MdpAtom.id b04Win0f6cAtom.id 0x0f6c) ∗ ctx))
    (by sep_frame; exact Entails.rfl) ?_
  rw [BitVec.add_zero]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b04_bob_stage_pre_0f6c ctx m a pext rb0 rF6c spF rem dqCt dqLoc dqRem lName rName lDev rDev pm
      ourIk ourIdSk ourSpkKp kemBs opkBs hlKem hlOpk a0 a1 a2 a3 a4 a5 a6 a63 skHead7
      wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 hfold_ik hfold_sk hno_ven ha hspF_al (by omega)
      hr_sp hr_19 hr_23 hr_24 hr_25 hr_26 hr_27 hr_28 hr_29 hsimd) fun pc1 => ?_
  sym_open_inv as ⟨rSa, hpc1, hSa_sp, hSa_0, hSa_19, hSa_20, hSa_21, hSa_22, hSa_23, hSa_24,
    hSa_26, hSa_29, hsimdSa⟩; rw [hpc1]
  refine reaches_apply_sub (mdp_dup_sub (CodeAtomLoaded b04Win0f6cAtom
      (shiftAtomPl pl bug04MdpAtom.id b04Win0f6cAtom.id 0x0f6c) ∗ ctx))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b04_bob_stage_post_105c ctx m a rb0 rSa spF lName rName pm ourIk ourIdSk ourSpkKp ourOpkKp
      kpkPub kpkSec kemBs opkBs hlKem hlOpk ha hspF_al hSa_sp hSa_0 hSa_19 hSa_20 hSa_21
      hSa_22 hSa_23 hSa_24 hSa_26 hSa_29 hsimdSa) fun pc2 => ?_
  sym_open_inv as ⟨rBobPre, hpc2, hB_sp, hB_0, hB_1, hB_8, hB_19, hB_21, hB_26, hB_29, hsimdBP⟩
  rw [hpc2]
  exact Reaches.mono_pre (by dsimp only [spF]; sep_cancel)
    (b04_bob_exec_10e8 m a pext sdeps (rb0 := rb0) (rBobPre := rBobPre) (rem := rem)
      (pa := pa) (sa := sa) (dqCt := dqCt) (innerAddrs := innerAddrs) (kp := kp) (bobSd0 := bobSd0)
      (Frame := ptsToUninit (a.futPtr + 0x3c0#64) 0x20 ∗
        ptsToU8 (a.futPtr + 0x4d9#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4db#64) 5 ∗ ptsToUninit (a.futPtr + 0x780#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        ptsToUninit (spF + 0xb8#64) 8 ∗ Frame)
      hno_ven hmc_sym hmc_code hvt ha hsp0 hf_le hrem hpa hsa hterm hbob hbobPre hmlkem
      hB_sp hB_0 hB_1 hB_8 hB_19 hB_21 hB_26 hB_29 hsimdBP
      fun localRegFut r89c pa' sa' h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hpa' hsa' =>
        Reaches.mono_pre (by dsimp only [spF]; sep_perm)
          (hcont localRegFut r89c pa' sa' h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hpa' hsa'))

/-! ## 6. Stage 2f: `get_local_registration_id`, `promote_state`, `drop_ppi`, & `pko20` Staging (`+0x089c -> +0x152c`) -/

/-- Stage 2g (`+0x1488 -> +0x152c`): runs `drop_glue<process_prekey_impl>` and packs `pko20`
(`opk = some`, `kpk = some`) at `a.futPtr + 0x258..0x26c`. -/
private theorem b04_stage2g_drop_ppi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (a : MdpArgs) {Frame : SepProp}
    {rb0 r1488 : MachineRegs} {rem : Nat} {opkId kpPreKeyId spkId : BitVec 32}
    {post : BitVec 64 → SepProp}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hdropPpi : ctx ⊢ CodeAtomLoaded bug04DropPpiAtom pl)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 48 ≤ rem)
    (hr_sp : r1488.sp = rb0.sp - 0xcd0#64) (hr_9 : r1488.x9 = 0xfffffffffffffffe#64)
    (hr_19 : r1488.x19 = a.futPtr)
    (hr_20 : r1488.x20.truncate 32 = kpPreKeyId) (hr_22 : r1488.x22.truncate 32 = opkId)
    (hr_23 : r1488.x23 = a.futPtr + 0x4da#64) (hr_26 : r1488.x26 = a.futPtr + 0x378#64)
    (hr_27 : r1488.x27.truncate 32 = 1#32) (hr_28 : r1488.x28.truncate 32 = 1#32)
    (hr_29 : r1488.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r1488)
    (hcont : ∀ (pko20 : List (BitVec 8)) (r152c : MachineRegs),
      MdpPko20Match (some (kpPreKeyId, spkId)) (some opkId) pko20 →
      r152c.sp = rb0.sp - 0xcd0#64 → r152c.x19 = a.futPtr → r152c.x24 = a.remoteAddrPtr →
      r152c.x25 = a.ctPtr + 0xc8#64 → r152c.x26 = a.futPtr + 0x378#64 →
      r152c.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r152c →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x152c#64)
        (ctx ∗ regsOwn r152c ∗ StackBelow spF rem ∗
          ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 0x40 ∗ ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗
          ptsToUninit (spF + 0xa0#64) 0x20 ∗ ptsToUninit (spF + 0xc8#64) 8 ∗
          ptsToUninit (spF + 0xd8#64) 0xb88 ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x1488#64)
      (ctx ∗ regsOwn r1488 ∗ StackBelow spF rem ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x5c ∗ ptsToUninit (a.futPtr + 0x2ad#64) 0x6b ∗
        ptsToU64 (a.futPtr + 0x318#64) .full a.remoteAddrPtr ∗
        ptsToUninit (a.futPtr + 0x320#64) 0x50 ∗
        ptsToU64 (a.futPtr + 0x370#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (a.futPtr + 0x378#64) 8 ∗ ptsToUninit (a.futPtr + 0x380#64) 0x15a ∗
        ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4db#64) 0x2e5 ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
        ptsToUninit (spF + 0xa8#64) 0x18 ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToUninit (spF + 0xd8#64) 8 ∗
        ptsToU64 (spF + 0xe0#64) .full (spkId.zeroExtend 64) ∗
        ptsToUninit (spF + 0xe8#64) 0xb78 ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  mdp_split_uninit (a.futPtr + 0x250#64) [8, 8, 8, 4, 4, 8, 8, 0x2c]
  mdp_split_uninit (a.futPtr + 0x378#64) [1, 7]
  refine reaches_with_sub bug04MdpAtom b04Win1488Atom 0x1488 0 hmdp hno_ven b04Win1488Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode2 hven2 => ?_
  have _ := hcode2; have _ := hven2 b04Win1488Atom.id 0x40
  rw [regs_eq_of_fields r1488
    { r1488 with sp := spF, x9 := 0xfffffffffffffffe#64, x19 := a.futPtr,
                 x23 := a.futPtr + 0x4da#64, x26 := a.futPtr + 0x378#64,
                 x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h9 := hr_9) (h19 := hr_19) (h23 := hr_23) (h26 := hr_26) (h29 := hr_29)]
  sym_steps 9
  have hppi_off : (a.futPtr + 0x380#64) + 0x15a#64 = a.futPtr + 0x4da#64 := by bv_omega
  sep_rw [Entails.of_eq (show ptsTo (a.futPtr + 0x4da#64) .full [BitVec.truncate 8 1#64] =
    ptsToU8 (a.futPtr + 0x4da#64) .full 1#8 from rfl)]
  sym_call (liftSubAtomOk bug04MdpAtom.id b04Win1488Atom 0x1488
    (b04_drop_ppi_ok (a.futPtr + 0x380#64) .full 1#8 hdropPpi))
  sym_bind_regs rPpi; have hcsPpi := ‹CalleeSavedPreserved _ _›
  have hsimdPpi : SimdV10To15Eq rb0 rPpi := mdp_simd_after_call hsimd hcsPpi
  have hp0 := pair32_word64_bytes 1#32 opkId
  have hp1 := pair32_word64_bytes 1#32 kpPreKeyId
  have h27P : rPpi.x27 = (1#32).zeroExtend 64 ||| (kpPreKeyId.zeroExtend 64 <<< 32) := by
    dsimp only [rPpi]
    exact evalBitfield_bfi_32_32 (hr_27.trans hp1.1.symm) (hr_20.trans hp1.2.1.symm)
  have h22P : rPpi.x22 = (1#32).zeroExtend 64 ||| (opkId.zeroExtend 64 <<< 32) := by
    dsimp only [rPpi]
    exact orr_lo32_hi32 (by rw [zero_or_zext64_trunc32, hr_28, hp0.1]) (hr_22.trans hp0.2.1.symm)
  rw [regs_eq_of_fields rPpi
    { rPpi with x22 := (1#32).zeroExtend 64 ||| (opkId.zeroExtend 64 <<< 32),
                x27 := (1#32).zeroExtend 64 ||| (kpPreKeyId.zeroExtend 64 <<< 32) }
    (h22 := h22P) (h27 := h27P)]
  sym_steps to 0xa4; sym_bind_regs r152c
  have hsimd152c : SimdV10To15Eq rb0 r152c := simdV10To15Eq_upd hsimdPpi
  mdp_exit_to bug04MdpAtom.id ctx 0x152c#64
  have hx28_lo8 : r1488.x28.truncate 8 =
      ((1#32).zeroExtend 64 ||| (opkId.zeroExtend 64 <<< 32)).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    have h1 := congrArg (fun v : BitVec 32 => v.getLsbD i) (hr_28.trans hp0.1.symm)
    simpa only [BitVec.getLsbD_setWidth, hi8, show i < 32 by omega, decide_true, Bool.true_and] using h1
  have hx28_out : r152c.x28 = (1#32).zeroExtend 64 ||| (opkId.zeroExtend 64 <<< 32) :=
    evalBitfield_bfi_8_56 hx28_lo8 rfl
  obtain ⟨hpko_match, hpko_join⟩ := b04_pack_pko20_some (a.futPtr + 0x258#64) opkId kpPreKeyId
    spkId r152c.x28 hx28_out
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_join
  sep_rw [Entails.of_eq hpko_join]
  mdp_forget [(a.futPtr + 0x250#64, 8), (a.futPtr + 0x26c#64, 4), (a.futPtr + 0x270#64, 8),
    (a.futPtr + 0x278#64, 8), (a.futPtr + 0x318#64, 8), (a.futPtr + 0x370#64, 8),
    (a.futPtr + 0x378#64, 1), (a.futPtr + 0x4da#64, 1), (spF + 0xa0#64, 8),
    (spF + 0xc8#64, 8), (spF + 0xe0#64, 8)]
  mdp_merge_uninit (a.futPtr + 0x26c#64) [4, 8, 8, 0x2c]
  mdp_merge_uninit (a.futPtr + 0x2ad#64) [0x6b, 8, 0x50, 8, 1, 7, 0x15a, 1, 0x2e5]
  mdp_merge_uninit (spF + 0xa0#64) [8, 0x18]
  mdp_merge_uninit (spF + 0xd8#64) [8, 8, 0xb78]
  exact Reaches.mono_pre (by sep_perm)
    (hcont _ r152c hpko_match rfl rfl rfl rfl rfl rfl hsimd152c)

/-- Stage 2f (`+0x089c -> +0x152c`): polls `get_local_registration_id`, updates `bobSd`'s
registration IDs, calls `SessionRecord::promote_state`, frees `KemKeyPairOwn`, runs
`drop_glue<process_prekey_impl>`, and stages `pko20` at `a.futPtr + 0x258..0x26c`. -/
theorem b04_stage2f_reg_promote_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r89c : MachineRegs} {rem pa sa : Nat} {dqCt dqIdOwn dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {opkId : BitVec 32}
    {innerAddrs : Option (List (BitVec 8))} {localRegFut : BitVec 64} {localRegId : BitVec 32}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hdropPpi : ctx ⊢ CodeAtomLoaded bug04DropPpiAtom pl)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa : sops.pollPhys + pops.callPhys ≤ pa)
    (hsa : sops.pollSlots + pops.callSlots ≤ sa)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = some opkId)
    (hacb : pops.archiveCurrBounded none)
    (hr_sp : r89c.sp = rb0.sp - 0xcd0#64) (hr_0 : r89c.x0 = localRegFut)
    (hr_1 : r89c.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id)
    (hr_19 : r89c.x19 = a.futPtr) (hr_20 : r89c.x20 = a.futPtr + 0x380#64)
    (hr_23 : r89c.x23 = a.futPtr + 0x4da#64) (hr_25 : r89c.x25 = a.pollSretPtr)
    (hr_26 : r89c.x26 = a.futPtr + 0x378#64) (hr_28 : r89c.x28 = a.cxPtr)
    (hr_29 : r89c.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r89c)
    (hcont : ∀ (pko20 : List (BitVec 8)) (r152c : MachineRegs) (pa' sa' : Nat),
      let bobSd : ProtoSessionData :=
        { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
      MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) (some opkId) pko20 →
      r152c.sp = rb0.sp - 0xcd0#64 → r152c.x19 = a.futPtr → r152c.x24 = a.remoteAddrPtr →
      r152c.x25 = a.ctPtr + 0xc8#64 → r152c.x26 = a.futPtr + 0x378#64 →
      r152c.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r152c →
      pa - (sops.pollPhys + pops.callPhys) ≤ pa' →
      sa - (sops.pollSlots + pops.callSlots) ≤ sa' →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x152c#64)
        (ctx ∗ regsOwn r152c ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
          ptsToUninit (a.futPtr + 0x250#64) 8 ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 0x40 ∗
          ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗
          ptsToUninit (spF + 0xa0#64) 0x20 ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xc8#64) 8 ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa' sa' ∗ Frame) post)
    (hprev : pops.promotePrev [] none = [] := by rfl) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x089c#64)
      (ctx ∗ regsOwn r89c ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x5c ∗
        ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 3 ∗
        B04PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3c0#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x470#64) 0x69 ∗
        ptsToU8 (a.futPtr + 0x4d9#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4db#64) 5 ∗
        SessionStructureOwn m.Block (a.futPtr + 0x4e0#64) .full bobSd0 ∗
        ptsToU64 (a.futPtr + 0x638#64) .full (a.futPtr + 0x4e0#64) ∗
        ptsToUninit (a.futPtr + 0x640#64) 0xc0 ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x700#64) .full kpkPub kpkSec ∗
        ptsToUninit (a.futPtr + 0x720#64) 0x50 ∗
        ptsToU64 (a.futPtr + 0x770#64) .full localRegFut ∗
        ptsToU64 (a.futPtr + 0x778#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x780#64) 0x40 ∗
        BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
        ptsToUninit (spF + 0xa8#64) 0x10 ∗
        ptsToUninit (spF + 0xb8#64) 8 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by have := ha.2.2.2.2.1; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  mdp_split_uninit (spF + 0xd8#64) [8, 8, 0x2e8, 48, 296, 0x738]
  refine reaches_with_fut_vt sdeps.vt_get_local_reg (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win0840Atom 0x0840 0x5c hmdp hno_ven b04Win0840Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r89c
    { r89c with sp := spF, x0 := localRegFut, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
                x19 := a.futPtr, x20 := a.futPtr + 0x380#64, x23 := a.futPtr + 0x4da#64,
                x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64, x28 := a.cxPtr,
                x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h0 := hr_0) (h1 := hr_1) (h19 := hr_19) (h20 := hr_20)
    (h23 := hr_23) (h25 := hr_25) (h26 := hr_26) (h28 := hr_28) (h29 := hr_29)]
  sym_steps 3; sym_step; sym_bind_regs rPollL
  have hsimdPL : SimdV10To15Eq rb0 rPollL := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollL) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0840Atom.id 0x0840).atomAddr
      b04Win0840Atom.id + 0x6c#64)
    (liftSubAtomOk bug04MdpAtom.id b04Win0840Atom 0x0840
      (sdeps.poll_get_local_reg_ok (spF + 0x3d0#64) localRegFut a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn pa sa))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by dsimp only [rPollL, getLocalRegistrationIdPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hv_reg, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rL2 hcsL2 => ?_
  dsimp only [getLocalRegistrationIdPollSpec]; sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdPL hcsL2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block localRegFut a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hreg]; dsimp only [PollReadyU32ResultOwn]
  sym_open_inv as ⟨tail36, _, htl36⟩
  have h36_sp := split_tail36 ((spF + 0x3d0#64) + 12#64) htl36
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h36_sp; sep_rw [Entails.of_eq h36_sp]
  rw [regs_eq_of_fields rL2
    { rL2 with sp := spF, x19 := a.futPtr, x20 := a.futPtr + 0x380#64,
               x23 := a.futPtr + 0x4da#64, x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64,
               x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL2.sp_eq) (h19 := hcsL2.x19_eq) (h20 := hcsL2.x20_eq) (h23 := hcsL2.x23_eq)
    (h25 := hcsL2.x25_eq) (h26 := hcsL2.x26_eq) (h28 := hcsL2.x28_eq) (h29 := hcsL2.x29_eq)]
  sym_steps 3; sym_bind_regs r9b4; mdp_exit_to bug04MdpAtom.id ctx 0x09b4#64
  mdp_forget [(spF + 0xc0#64, 8)]
  mdp_merge_uninit (spF + 0xb8#64) [8, 8]
  sep_rw [ptsToU64_pair_eq (spF + 0xc8#64) (a.futPtr + 0x380#64) a.pollSretPtr]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_fut_vt sdeps.vt_get_local_reg (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win0928Atom 0x0928 0x8c hmdp hno_ven b04Win0928Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 b04Win0928Atom.id 0xd8; have _ := hven1 b04Win0928Atom.id 0x10c
  have _ := hven1 b04Win0928Atom.id 0x118; have _ := hven1 b04Win0928Atom.id 0x148
  have _ := hven1 b04Win0928Atom.id 0x160
  sym_steps to 0xbc; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdL2)
  mdp_drop_noop pl bug04MdpAtom.id ctx b04Win0928Atom 0x0928 rPreD spF rem 0xc8#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
              x21 := localRegFut, x23 := a.futPtr + 0x4da#64, x26 := a.futPtr + 0x378#64,
              x28 := localRegId.zeroExtend 64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h23 := hcsD.x23_eq) (h26 := hcsD.x26_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0928Atom 0x0928 (hdealloc_ok localRegFut 16 paL saL))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  mdp_forget [(spF + 0x3d0#64, 8), (spF + 0x3d8#64, 4), (spF + 0x3dc#64, 4)]
  mdp_forget_u64s (spF + 0x3e0#64) [_, _, _, _]
  mdp_merge_uninit (spF + 0x3d0#64) [8, 4, 4, 32, 296]
  have hp_b8 := (ptsToU64_pair_eq (spF + 0xb8#64) resultOkNeg2Word a.cxPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_b8; sep_rw [hp_b8]
  refine reaches_apply_sub (sessionStructure_regIds_lens m.Block (a.futPtr + 0x4e0#64)
    bobSd0 pm.registrationId localRegId) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (b04_pksm_pko_some_lens m.Block a.ctPtr dqCt pm kp opkId innerAddrs hkp hopk)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpCtPtr, hkp_ne⟩
  dsimp only [B04PpiEnv]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 12
  let bobSd : ProtoSessionData :=
    { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
  refine reaches_apply_sub (sepImp_mp_swap
    (ptsToU32 (a.futPtr + 0x630#64) .full pm.registrationId ∗
      ptsToU32 (a.futPtr + 0x634#64) .full localRegId)
    (SessionStructureOwn m.Block (a.futPtr + 0x4e0#64) .full bobSd))
    (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (reloc_sessionStructure m.Block .full bobSd (a.futPtr + 0x4e0#64)
    (spF + 0x3d0#64) (by dsimp only [spF]; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ssBs, hssBs⟩
  have hmc_len : ssBs.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hssBs
  have hmc_dst : (spF + 0x3d0#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_src : (a.futPtr + 0x4e0#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    bv_omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0928Atom 0x0928
    (memcpy_uninit_of_code .full ssBs hmc_sym hmc_code))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (spF + 0x3d0#64) .full ssBs)
    (SessionStructureOwn m.Block (spF + 0x3d0#64) .full bobSd))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (a.futPtr + 0x4e0#64) 344 ?_ (hlen := hssBs)
  sym_steps 2
  have hst_pr : pops.callStack ≤ rem := by omega
  have hpa_pr : pops.callPhys ≤ paL := by omega
  have hsa_pr : pops.callSlots ≤ saL := by omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0928Atom 0x0928
    (pext.session_record_promote_state_ok (a.futPtr + 0xe0#64) (spF + 0x3d0#64) [] none bobSd paL saL))
  have hcsPr := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
  sym_open_inv as ⟨ekPtr, dkPtr, _, hek_len, hdk_len, _, _, hek_ne, _, _, _, hdk_ne, _⟩
  simp only [hek_len, hdk_len, show ¬(1568 = 0) by decide, show ¬(3168 = 0) by decide,
    ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_at ekPtr 1568 ?_ (hlen := hek_len)
  refine reaches_forget_at dkPtr 3168 ?_ (hlen := hdk_len)
  sym_steps 11
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0928Atom 0x0928 (hdealloc_ok ekPtr 1568 paP saP))
  have hcsDeEk := ‹CalleeSavedPreserved _ _›
  sym_steps 5
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0928Atom 0x0928 (hdealloc_ok dkPtr 3168 paP saP))
  have hcsDeDk := ‹CalleeSavedPreserved _ _›
  sym_steps 5; sym_bind_regs r1488
  have hsimd1488 : SimdV10To15Eq rb0 r1488 :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
      (mdp_simd_after_call (mdp_simd_after_call hsimdD hcsDeF) hcsMc) hcsPr) hcsDeEk) hcsDeDk
  have hd0 : r1488.x28.truncate 32 = 1#32 := by dsimp only [r1488]; decide
  have hd1 : r1488.x22.truncate 32 = opkId := by dsimp only [r1488]; exact zext64_trunc32 opkId
  have hd2 : r1488.x27.truncate 32 = 1#32 := by
    dsimp only [r1488]; simp only [beq_iff_eq, hkp_ne, ↓reduceIte]; decide
  have hd3 : r1488.x20.truncate 32 = kp.preKeyId := by
    dsimp only [r1488]; exact zext64_trunc32 kp.preKeyId
  have hr9_1488 : r1488.x9 = 0xfffffffffffffffe#64 := rfl
  mdp_exit_to bug04MdpAtom.id ctx 0x1488#64
  have hp_c8 := (ptsToU64_pair_eq (spF + 0xc8#64) (a.futPtr + 0x380#64) a.pollSretPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_c8; sep_rw [hp_c8]
  refine reaches_apply_sub (sepImp_mp_swap
    (ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 1#32 ++ leBytes32 opkId) ∗
      ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗
      ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
      ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId)
    (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_keyPair .full ourSpkKp) (a.futPtr + 0x380#64) (by bv_omega)
    (by sep_frame; exact Entails.rfl) ?_
  mdp_forget_u64s (a.futPtr + 0x3e0#64) [_, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x450#64) [_, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x700#64) [_, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x770#64) [_, _]
  mdp_forget [(a.futPtr + 0x4d9#64, 1), (a.futPtr + 0x638#64, 8), (spF + 0xb8#64, 8)]
  mdp_merge_uninit (a.futPtr + 0x2ad#64) [3, 0x68]
  mdp_merge_uninit (a.futPtr + 0x380#64) [64, 0x20, 48, 0x40, 32, 0x69, 1]
  mdp_merge_uninit (a.futPtr + 0x4db#64) [5, 344, 8, 0xc0, 32, 0x50, 16, 0x40]
  mdp_merge_uninit (spF + 0xa8#64) [0x10, 8]
  mdp_merge_uninit (spF + 0xe8#64) [0x2e8, 344, 0x738]
  rw [hprev]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (b04_stage2g_drop_ppi_ok a
      (rb0 := rb0) (r1488 := r1488) (rem := rem)
      (opkId := opkId) (kpPreKeyId := kp.preKeyId) (spkId := pm.signedPreKeyId)
      (Frame := SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
        ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗ m.Heap paP saP ∗ Frame)
      hno_ven hmdp hdropPpi ha hsp0 hf_le (by omega)
      rfl hr9_1488 rfl hd3 hd1 rfl rfl hd2 hd0 rfl hsimd1488
      fun pko20 r152c hpko_match hsp' h19' h24' h25' h26' h29' hsimd' =>
        Reaches.mono_pre (by sep_perm)
          (hcont pko20 r152c paP saP hpko_match hsp' h19' h24' h25' h26' h29' hsimd'
            (by omega) (by omega)))

end BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey2

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs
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
# Mutant `Natural/Bug08` Stage 2 (`process_prekey_impl`, `opk = none`)

Verifies the happy-path `process_prekey_impl` execution (`+0x0ec0 -> +0x16b4`) for
`Natural/Bug08` (`natural-08-prekey-version-lt-bound`) with `pm.preKeyId = none`:
1. `b08_stage2a_spk_ok`: `get_signed_pre_key`, `curve::KeyPair::from_public_and_private`,
   SPK copy to `a.futPtr + 0x398`, and `get_kyber_pre_key` launch (`+0x0ec0 -> +0x0934`).
2. `b08_stage2b_kpk_ok`: `get_kyber_pre_key`, `kem::KeyPair::from_public_and_private`,
   dummy `"missing pq ciphertext"` `SPE` alloc+drop, `pm.preKeyId = none` skip via
   `+0x3604 -> +0x3660`, and `get_identity_key_pair` launch (`+0x0934 -> +0x0748`).
3. `b08_stage2c_id_bob_ok`: `get_identity_key_pair`, `IdentityKey::is_same_account`,
   `initialize_bob_session`, `bobSd0` copy, and `get_local_registration_id` launch
   (`+0x0748 -> +0x0994`).
4. `b08_stage2d_reg_promote_ok`: `get_local_registration_id`, `SessionRecord::promote_state`,
   `KemKeyPairOwn` dealloc, `drop_glue<process_prekey_impl>`, and `pko20` staging
   (`+0x0994 -> +0x16b4`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey2

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro
  pure_sepConj_intro_left ptsTo_append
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
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimePlacement RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustBoxSliceOwn PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt KemKeyPairOwn
  ProtoSessionData SessionStructureOwn SessionRecordRawOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes CliAddressOwn SignedPreKeyRecordStructureOwn OptPreKeyIdAt OptKeyPairAt
  OptKyberPayloadOwn PreKeySignalMessageOwn RecipientParamsOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  signedPreKeyStoreVtAtom getSignedPreKeyFutVtAtom getKyberPreKeyFutVtAtom
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  StoresTraitVtablesLoaded noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30
  DirValidRead SpkFileBounded signedPreKeysDirBytes
  oneTimeKyberDirBytes lastResortKyberDirBytes idKeyPairFileBytes regIdFileBytes
  evalGetSignedPreKey evalGetKyberPreKey evalGetIdentityKeyPair evalGetLocalRegId
  PollReadySignedPreKeyResultOwn PollReadyIdentityKeyPairResultOwn PollReadyU32ResultOwn
  BoxedFuture16SelfOwn BoxedFuture16IdOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed16IdTraitSpec
  getSignedPreKeySpec getKyberPreKeySpec
  getIdentityKeyPairSpec getLocalRegistrationIdSpec
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  getSignedPreKeyPollSpec getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  getKyberPreKeyPollSpec getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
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
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn
  boxedFut16Self_to_raw boxedFut16Id_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs simdV10To15Eq_upd)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  reaches_forget_at word32_leBytes32_pair_0 word32_leBytes32_pair_4
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields sepImp_mp_swap
  reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt
  neg1_add1_ne_zero neg2_add2_ne_zero
  evalBitfield_bfi_32_32 orr_lo32_hi32 leBytes32_word32_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  MdpPko20Match pair32_word64_bytes reaches_bind_framed
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 obtain_bytes7 cap64_not_niche unpack_vecU8_full
  reaches_forget_vec_to_opt rustBoxSlice_ptr_lens split_kp_sret_1
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e (
  split_ptsTo32_dq leBytes128_pair32_eq leBytes128_drop16_eq readSlice_0_32
  reloc_kemKeyPair reloc_optKeyPair split_id_kp_sret_1 split_ptsTo65_qwords4_u8
  pksm_lens_bob reaches_forget_recipientParams_keep_kem pack_recipientParams
  word128_leBytes128_pair_0 word128_leBytes128_pair_16
)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  memcpy_uninit_of_code reaches_with_sub liftSubSymOk liftSubAtomOk
)
open BugInjection.Proofs.Computational.PrekeyReject.MdpKit (
  MdpArgsValid80 MdpPpiEnv MdpFutAtSpk MdpFutAtKpk MdpFutAtIdBob MdpFutAtLocalReg
  MdpSpfAtPpi MdpSpfAtLocalReg MdpSpfAtClone
  mdp_vt_get_spk mdp_vt_get_kpk mdp_vt_get_id_kp mdp_vt_get_local_reg
  mdp_with_maxLog mdp_rodata_sub_ent pack_dummy_spe_21 mdp_simd_after_call
  kemKeyPairHeapAfter_eq_some sessionStructure_regIds_lens split_tail36
  readSlice8_u32_pair word32_u32_pair_0 word32_u32_pair_4 zero_or_zext64_trunc32
  pksm_pko_none_lens repack_pksm_own split_ptsTo32_u64s split_ptsTo336_head48
  pack_curveKeyPairSerde_ok pack_optKyberPayload_some pack_optKeyPair_none pack_optPreKeyId_none
  pack_pko20_join bfi_pko20_lo8 mdp_dup_sub
  reaches_cond_dealloc_sub reaches_cond_dealloc_slot
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms (
  bug08MdpAtom bug08DropSpeAtom bug08DropSpeJtAtom bug08DropPpiAtom
  bug08Cst16Off30Atom bug08Lanon89Atom
  b08Win0748Atom b08Win0748Atom_ok b08Win0934Atom b08Win0934Atom_ok
  b08Win0994Atom b08Win0994Atom_ok b08Win0a28Atom b08Win0a28Atom_ok
  b08Win0ac4Atom b08Win0ac4Atom_ok b08Win0bbcAtom b08Win0bbcAtom_ok
  b08Win0ec0Atom b08Win0ec0Atom_ok b08Win1090Atom b08Win1090Atom_ok
  b08Win133cAtom b08Win133cAtom_ok b08Win1600Atom b08Win1600Atom_ok
  b08Win3604Atom b08Win3604Atom_ok b08Win3660Atom b08Win3660Atom_ok
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey1 (
  b08_drop_ppi_ok b08_drop_spe_val_ok b08_cst16_off30_bytes_eq b08_lanon89_bytes_len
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
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 word128_leBytes128_pair_0 word128_leBytes128_pair_16
  readSlice8_u32_pair word32_u32_pair_0 word32_u32_pair_4

/-! ## 1. Stage 2a: `get_signed_pre_key` & `get_kyber_pre_key` Launch (`+0x0ec0 -> +0x0934`) -/

/-- Copies `ourSpkKp` from `spF + 0xaa1` (`CurveKeyPairSerdeResultOwn`) to `a.futPtr + 0x398`
(`b08Win133cAtom + 0x00..0x78`). -/
private theorem b08_copy_spk_133c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded b08Win133cAtom
      (shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 r : MachineRegs) (spF : BitVec 64)
    (ourSpkKp : KeyPair) (ha : MdpArgsValid80 a) (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c
    Reaches onExit (plS.atomAddr b08Win133cAtom.id)
      ((CodeAtomLoaded b08Win133cAtom plS ∗ ctx) ∗ regsOwn r ∗
        CurveKeyPairSerdeResultOwn m.Block (spF + 0xaa0#64) .full (.ok ourSpkKp) ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 1 ∗
        ptsToUninit (spF + 0x940#64) 7 ∗ ptsToUninit (a.futPtr + 0x398#64) 64)
      (fun pc' => ⌜pc' = plS.atomAddr b08Win133cAtom.id + 0x78#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = r.x20 ∧
          r'.x21 = a.futPtr + 0x390#64 ∧ r'.x22 = r.x22 ∧ r'.x25 = r.x25 ∧
          r'.x26 = r.x26 ∧ r'.x27 = a.futPtr + 0x398#64 ∧ r'.x28 = r.x28 ∧
          r'.x29 = r.x29 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 1 ∗
        ptsToUninit (spF + 0x940#64) 7 ∗ ptsToUninit (spF + 0xaa0#64) 72) := by
  dsimp only
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1; have _ := hspF_al
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ :=
    split_kp_sret_1 (spF + 0xaa0#64) (a.futPtr + 0x398#64) ourSpkKp (by bv_omega)
  refine reaches_apply_sub hsp_kp (by sep_frame; exact Entails.rfl) ?_
  mdp_split_uninit (a.futPtr + 0x398#64) [7, 16, 8, 8, 16, 8, 1]
  refine reaches_materialize_uninit (spF + 0x940#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (a.futPtr + 0x398#64) 7 (by sep_frame; exact Entails.rfl) fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr } (hsp := hr_sp) (h19 := hr_19)]
  sym_steps to 0x78
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64,
    leBytes32_word32_4, List.take, List.drop]
  refine reaches_apply_sub hfold_kp
    (by dsimp only [ptsToU8, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  mdp_forget [(spF + 0x3f0#64, 8), (spF + 0x3f8#64, 1), (spF + 0x940#64, 7),
    (spF + 0xaa0#64, 8), (spF + 0xaa8#64, 16), (spF + 0xab8#64, 8), (spF + 0xac0#64, 8),
    (spF + 0xac8#64, 16), (spF + 0xad8#64, 8), (spF + 0xae0#64, 1)]
  refine reaches_forget_at (spF + 0xae1#64) 7 ?_ (hlen := hl7K)
  mdp_merge_uninit (spF + 0xaa0#64) [8, 16, 8, 8, 16, 8, 1, 7]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-- Stage 2a (`+0x0ec0 -> +0x0934`): `get_signed_pre_key`, `curve::KeyPair::from_public_and_private`,
copies SPK to `a.futPtr + 0x398`, frees SPK record buffers, and launches `get_kyber_pre_key`. -/
theorem b08_stage2a_spk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rEc0 : MachineRegs} {rem pa sa : Nat} {wB0 wD0 : BitVec 64}
    {dqCt dqSpk dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chSpk : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : MdpArgsValid80 a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa : mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16 ≤ pa)
    (hsa : mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16 ≤ sa)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hr_sp : rEc0.sp = rb0.sp - 0xcf0#64) (hr_8 : rEc0.x8 = a.ctPtr) (hr_19 : rEc0.x19 = a.futPtr)
    (hr_20 : rEc0.x20 = a.pollSretPtr) (hr_22 : rEc0.x22 = a.signedPreKeyStorePtr)
    (hr_24 : rEc0.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id)
    (hr_25 : rEc0.x25 = a.futPtr + 0x4f2#64) (hr_27 : rEc0.x27 = a.futPtr + 0x398#64)
    (hr_28 : rEc0.x28 = a.cxPtr) (hr_29 : rEc0.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rEc0)
    (hcont : ∀ (kpkFut wB0' wD0' : BitVec 64) (r934 : MachineRegs) (pa' sa' : Nat),
      r934.sp = rb0.sp - 0xcf0#64 → r934.x0 = kpkFut →
      r934.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id → r934.x19 = a.futPtr →
      r934.x20 = a.pollSretPtr → r934.x21 = a.futPtr + 0x390#64 →
      r934.x25 = a.futPtr + 0x4f2#64 → r934.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      r934.x27 = a.futPtr + 0x398#64 → r934.x28 = a.cxPtr → r934.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r934 →
      pa - (mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16) ≤ pa' →
      sa - (mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0934#64)
        (ctx ∗ regsOwn r934 ∗ StackBelow spF rem ∗ MdpFutAtKpk pl a ourSpkKp kpkFut ∗
          BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          openatCap ∗ fsEntries dqFs entries ∗ MdpSpfAtPpi a spF wB0' wD0' ∗
          m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0ec0#64)
      (ctx ∗ regsOwn rEc0 ∗ StackBelow spF rem ∗ MdpFutAtSpk pl a ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        openatCap ∗ fsEntries dqFs entries ∗ MdpSpfAtPpi a spF wB0 wD0 ∗
        m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  dsimp only [MdpFutAtSpk, MdpSpfAtPpi]
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_88 : (spF + 0x3f0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have haa0_72 : (spF + 0xaa0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  mdp_split_uninit (a.futPtr + 0x398#64) [64, 0x20]
  mdp_split_uninit (a.futPtr + 0x4f3#64) [5, 8, 8, 0x2d0]
  mdp_split_uninit spF [0x68, 8, 8, 0x10, 8]
  mdp_split_uninit (spF + 0xd8#64) [0x318, 88, 0x4f8, 7, 0x159, 72, 0x198]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  refine reaches_pers_extract (mdp_vt_get_spk hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_get_spk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win0ec0Atom 0x0ec0 0 hmdp hno_ven b08Win0ec0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 b08Win0ec0Atom.id 0xa4; have _ := hven1 b08Win0ec0Atom.id 0xc4
  rw [regs_eq_of_fields rEc0
    { rEc0 with sp := spF, x8 := a.ctPtr, x19 := a.futPtr, x20 := a.pollSretPtr,
                x22 := a.signedPreKeyStorePtr, x24 := pl.atomAddr signedPreKeyStoreVtAtom.id,
                x25 := a.futPtr + 0x4f2#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr,
                x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h8 := hr_8) (h19 := hr_19) (h20 := hr_20) (h22 := hr_22)
    (h24 := hr_24) (h25 := hr_25) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rCallSpk
  have hsimdCS : SimdV10To15Eq rb0 rCallSpk := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallSpk) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0ec0Atom.id 0x0ec0).atomAddr
      b08Win0ec0Atom.id + 0x10#64)
    (liftSubSymOk bug08MdpAtom.id b08Win0ec0Atom 0x0ec0
      (sdeps.get_spk_ok a.signedPreKeyStorePtr pm.signedPreKeyId pa sa))
    hspF_al rfl (by dsimp [getSignedPreKeySpec, boxed16IdTraitSpec]; omega)
    (by dsimp only [rCallSpk, getSignedPreKeySpec, boxed16IdTraitSpec]
        rw [pure_eq_emp ⟨rfl, by simp, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS1 hcsS1 => ?_
  dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_spk⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  rw [regs_eq_of_fields rS1
    { rS1 with sp := spF, x1 := pl.atomAddr getSignedPreKeyFutVtAtom.id,
               x19 := a.futPtr, x20 := a.pollSretPtr, x27 := a.futPtr + 0x398#64,
               x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsS1.sp_eq) (h1 := hvt_spk) (h19 := hcsS1.x19_eq) (h20 := hcsS1.x20_eq)
    (h27 := hcsS1.x27_eq) (h28 := hcsS1.x28_eq) (h29 := hcsS1.x29_eq)]
  sym_steps to 0x30; sym_step; sym_bind_regs rPollSpk
  have hsimdPS : SimdV10To15Eq rb0 rPollSpk := simdV10To15Eq_upd hsimdS1
  refine reaches_blr_call (rb := rPollSpk) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0ec0Atom.id 0x0ec0).atomAddr
      b08Win0ec0Atom.id + 0x34#64)
    (liftSubAtomOk bug08MdpAtom.id b08Win0ec0Atom 0x0ec0
      (sdeps.poll_get_spk_ok (spF + 0x3f0#64) rS1.x0 a.signedPreKeyStorePtr pm.signedPreKeyId
        dqSpk dqFs entries chSpk (pa - mallocPhysCost 16) (sa - mallocSlotsCost 16)))
    hspF_al rfl (by dsimp [getSignedPreKeyPollSpec]; omega)
    (by dsimp only [rPollSpk, getSignedPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_88, hv_spk, hb_spk, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  dsimp only [getSignedPreKeyPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block rS1.x0 a.signedPreKeyStorePtr pm.signedPreKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hspk]; dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Spk, _, hpad4Spk⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x3f0#64) spkRec.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 24#64) spkRec.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 48#64) spkRec.signature)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
  rw [regs_eq_of_fields rS2
    { rS2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h20 := hcsS2.x20_eq) (h21 := hcsS2.x21_eq)
    (h25 := hcsS2.x25_eq) (h26 := hcsS2.x26_eq) (h27 := hcsS2.x27_eq) (h29 := hcsS2.x29_eq)]
  mdp_forget_u64s (spF + 0x90#64) [_]; mdp_forget_u64s (spF + 0xb0#64) [_, _]
  mdp_merge_uninit (spF + 0x88#64) [8, 8]
  sym_steps 2; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  sym_steps to 0x88; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimdS2
  mdp_drop_noop pl bug08MdpAtom.id ctx b08Win0ec0Atom 0x0ec0 rPreD spF rem 0x94#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := rS1.x0, x22 := pubPtr,
              x23 := BitVec.ofNat 64 spkRec.publicKey.length,
              x24 := pl.atomAddr getSignedPreKeyFutVtAtom.id, x25 := a.cxPtr,
              x26 := spF + 0x380#64, x27 := BitVec.ofNat 64 spkRec.privateKey.length,
              x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ec0Atom 0x0ec0 (hdealloc_ok rS1.x0 16 paS saS))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_branch hbr1
  · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
  sym_steps to 0xc4
  have hpub63 : spkRec.publicKey.length < 2 ^ 63 := by omega
  have hpriv63 : spkRec.privateKey.length < 2 ^ 63 := by omega
  have hpub_b : pubPtr.toNat + spkRec.publicKey.length ≤ 2 ^ 64 := by omega
  have hpriv_b : privPtr.toNat + spkRec.privateKey.length ≤ 2 ^ 64 := by omega
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ec0Atom 0x0ec0
    (pext.curve_kp_serde_ok (spF + 0xaa0#64) pubPtr privPtr .full .full
      spkRec.publicKey spkRec.privateKey))
  have hcsSerde := ‹CalleeSavedPreserved _ _›
  rw [hspk_kp]
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, haa0_b, hl7K⟩
  sym_steps 3; sym_bind_regs r133c
  have hsimd133c : SimdV10To15Eq rb0 r133c :=
    mdp_simd_after_call (mdp_simd_after_call hsimdD hcsDeF) hcsSerde
  mdp_exit_to bug08MdpAtom.id ctx 0x133c#64
  refine reaches_apply_sub (pack_curveKeyPairSerde_ok m.Block (spF + 0xaa0#64) ourSpkKp haa0_b hl7K)
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  have hp88 := (ptsToU64_pair_eq (spF + 0x88#64) (BitVec.ofNat 64 capPriv) (a.futPtr + 0x398#64)).symm
  have hpb0 := (ptsToU64_pair_eq (spF + 0xb0#64) (BitVec.ofNat 64 capSig) (a.futPtr + 0x390#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp88 hpb0; sep_rw [hp88, hpb0]
  refine reaches_forget_vec_to_opt m.Block pubPtr spkRec.publicKey capPub hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block privPtr spkRec.privateKey capPriv hpriv_le hpriv_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block sigPtr spkRec.signature capSig hsig_le hsig_bnd
    (by sep_frame; exact Entails.rfl) ?_
  mdp_forget_u64s (spF + 0x3f0#64) [_, _, _, _, _, _, _, _, _, _]
  mdp_forget [(spF + 0x440#64, 4)]
  refine reaches_forget_at (spF + 0x444#64) 4 ?_ (hlen := hpad4Spk)
  mdp_split_uninit (spF + 0x3f0#64) [8, 1, 71]
  mdp_merge_uninit (spF + 0x3f9#64) [71, 4, 4]
  refine reaches_pers_extract (mdp_vt_get_kpk hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug08MdpAtom b08Win133cAtom 0x133c 0 hmdp hno_ven b08Win133cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode2 hven2 => ?_
  have _ := hcode2; have _ := hven2 b08Win133cAtom.id 0x88
  have _ := hven2 b08Win133cAtom.id 0x9c; have _ := hven2 b08Win133cAtom.id 0xb8
  refine reaches_apply_sub (mdp_dup_sub (CodeAtomLoaded b08Win133cAtom
      (shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c) ∗ ctx))
    (by sep_frame; exact Entails.rfl) ?_
  rw [BitVec.add_zero]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b08_copy_spk_133c ctx m a rb0 r133c spF ourSpkKp ha hspF_al rfl rfl hsimd133c) fun pc' => ?_
  sym_open_inv as ⟨rD1Pre, hpc', hspK, h19K, h20K, h21K, h22K, h25K, h26K, h27K, h28K, h29K, hsimdK⟩
  rw [hpc']
  rw [regs_eq_of_fields rD1Pre
    { rD1Pre with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
                  x22 := pubPtr, x25 := a.cxPtr, x26 := spF + 0x380#64,
                  x27 := a.futPtr + 0x398#64, x28 := BitVec.ofNat 64 capPub,
                  x29 := rb0.sp - 0x60#64 }
    (hsp := hspK) (h19 := h19K) (h20 := h20K) (h21 := h21K) (h22 := h22K) (h25 := h25K)
    (h26 := h26K) (h27 := h27K) (h28 := h28K) (h29 := h29K)]
  sym_bind_regs rD1P
  refine reaches_cond_dealloc_sub bug08MdpAtom.id ctx b08Win133cAtom 0x133c m rD1P spF pubPtr
    capPub paS saS rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c).atomAddr b08Win133cAtom.id + 0x8c#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug08MdpAtom.id m hplR hrt hm b08Win133cAtom 0x133c capPub hcapPub63 pubPtr paS saS)
    fun rD1 hcsD1 => ?_
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdK hcsD1
  rw [regs_eq_of_fields rD1
    { rD1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h21 := hcsD1.x21_eq)
    (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq) (h29 := hcsD1.x29_eq)]
  sym_steps 1; sym_bind_regs rD2P; have hsimdD2P : SimdV10To15Eq rb0 rD2P := simdV10To15Eq_upd hsimdD1
  refine reaches_cond_dealloc_slot bug08MdpAtom.id ctx b08Win133cAtom 0x133c m rD2P spF (spF + 0xd0#64)
    privPtr capPriv paS saS rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c).atomAddr b08Win133cAtom.id + 0xa0#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug08MdpAtom.id m hplR hrt hm b08Win133cAtom 0x133c capPriv hcapPriv63 privPtr paS saS)
    fun rD2 hcsD2 => ?_
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD2P hcsD2
  rw [regs_eq_of_fields rD2
    { rD2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h20 := hcsD2.x20_eq) (h21 := hcsD2.x21_eq)
    (h25 := hcsD2.x25_eq) (h26 := hcsD2.x26_eq) (h27 := hcsD2.x27_eq) (h29 := hcsD2.x29_eq)]
  sym_steps 3; sym_bind_regs rD3P; have hsimdD3P : SimdV10To15Eq rb0 rD3P := simdV10To15Eq_upd hsimdD2
  refine reaches_cond_dealloc_slot bug08MdpAtom.id ctx b08Win133cAtom 0x133c m rD3P spF (spF + 0x68#64)
    sigPtr capSig paS saS rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c).atomAddr b08Win133cAtom.id + 0xbc#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug08MdpAtom.id m hplR hrt hm b08Win133cAtom 0x133c capSig hcapSig63 sigPtr paS saS)
    fun rD3 hcsD3 => ?_
  have hsimdD3 : SimdV10To15Eq rb0 rD3 := simdV10To15Eq_step hsimdD3P hcsD3
  rw [regs_eq_of_fields rD3
    { rD3 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD3.sp_eq) (h19 := hcsD3.x19_eq) (h20 := hcsD3.x20_eq) (h21 := hcsD3.x21_eq)
    (h26 := hcsD3.x26_eq) (h27 := hcsD3.x27_eq) (h28 := hcsD3.x28_eq) (h29 := hcsD3.x29_eq)]
  rw [hkp]; dsimp only [OptKyberPayloadOwn]; sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
  refine reaches_apply_sub (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ctBoxPtr, hct_ne⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [MdpPpiEnv]
  sym_steps 3; sym_branch hbr_kpz
  · exact False.elim (hct_ne (by simpa using hbr_kpz))
  sym_steps 4; sym_step; sym_bind_regs rCallKpk
  have hsimdCK : SimdV10To15Eq rb0 rCallKpk := simdV10To15Eq_upd hsimdD3
  refine reaches_blr_call (rb := rCallKpk) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win133cAtom.id 0x133c).atomAddr b08Win133cAtom.id + 0xe0#64)
    (liftSubSymOk bug08MdpAtom.id b08Win133cAtom 0x133c
      (sdeps.get_kpk_ok a.kyberPreKeyStorePtr kp.preKeyId paS saS))
    hspF_al rfl (by dsimp [getKyberPreKeySpec, boxed16IdTraitSpec]; omega)
    (by dsimp only [rCallKpk, getKyberPreKeySpec, boxed16IdTraitSpec]
        rw [pure_eq_emp ⟨rfl, by simp, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK4 hcsK4 => ?_
  dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_kpk⟩
  have hsimdK4 : SimdV10To15Eq rb0 rK4 := simdV10To15Eq_step hsimdCK hcsK4
  rw [regs_eq_of_fields rK4
    { rK4 with sp := spF, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
               x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
               x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsK4.sp_eq) (h1 := hvt_kpk) (h19 := hcsK4.x19_eq) (h20 := hcsK4.x20_eq)
    (h21 := hcsK4.x21_eq) (h25 := hcsK4.x25_eq) (h26 := hcsK4.x26_eq) (h27 := hcsK4.x27_eq)
    (h28 := hcsK4.x28_eq) (h29 := hcsK4.x29_eq)]
  sym_steps 3; sym_bind_regs r934
  mdp_exit_to bug08MdpAtom.id ctx 0x0934#64
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
    (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pack_optKyberPayload_some m.Block (a.ctPtr + 0x90#64) dqCt kp hkp24 hl4Kp)
    (by dsimp only [ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (repack_pksm_own hct_248 hpad7Pm)
    (by rw [hkp]; sep_frame; exact Entails.rfl) ?_
  mdp_forget [(spF + 0x68#64, 8), (spF + 0x88#64, 8)]
  mdp_merge_uninit spF [0x68, 8, 8, 0x10, 8]
  mdp_merge_uninit (spF + 0xd8#64) [0x318, 8, 1, 79, 0x4f8, 7, 0x159, 72, 0x198]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [MdpFutAtKpk, MdpPpiEnv, MdpSpfAtPpi, ptsToU64]
                       sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont rK4.x0 (BitVec.ofNat 64 capSig) privPtr r934 (paS - mallocPhysCost 16)
      (saS - mallocSlotsCost 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdK4) (by omega) (by omega))

/-! ## 2. Stage 2b: `get_kyber_pre_key`, Dummy `SPE`, `opk = none` Skip (`+0x0934 -> +0x0748`) -/

/-- Steps `b08Win0bbcAtom + 0xf8..0x160`: allocates and immediately drops the eager
`"missing pq ciphertext"` `SignalProtocolError` because `ctBoxPtr ≠ 0#64`. -/
private theorem b08_dummy_spe_0cb4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded b08Win0bbcAtom
      (shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 r : MachineRegs) (spF ctBoxPtr : BitVec 64)
    (dqCt : Dfrac) (pa sa rem : Nat)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug08DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug08DropSpeJtAtom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug08Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug08Lanon89Atom pl)
    (ha : MdpArgsValid80 a) (hspF_al : spF.toNat % 16 = 0) (hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 32 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa21 : mallocPhysCost 21 ≤ pa) (hsa21 : mallocSlotsCost 21 ≤ sa) (hct_ne : ctBoxPtr ≠ 0#64)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_24 : r.x24 = a.futPtr + 0x2c8#64)
    (hr_25 : r.x25 = a.futPtr + 0x4f2#64) (hr_26 : r.x26 = spF + 0x380#64)
    (hr_27 : r.x27 = a.futPtr + 0x398#64) (hr_28 : r.x28 = a.cxPtr)
    (hr_29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc
    Reaches onExit (plS.atomAddr b08Win0bbcAtom.id + 0xf8#64)
      ((CodeAtomLoaded b08Win0bbcAtom plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0x3f0#64) 48 ∗ m.Heap pa sa)
      (fun pc' => ⌜pc' = plS.atomAddr b08Win0bbcAtom.id + 0x160#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = a.pollSretPtr ∧
          r'.x21 = a.ctPtr + 0x90#64 ∧ r'.x24 = a.futPtr + 0x2c8#64 ∧
          r'.x25 = a.futPtr + 0x4f2#64 ∧ r'.x26 = spF + 0x380#64 ∧
          r'.x27 = a.futPtr + 0x398#64 ∧ r'.x28 = a.cxPtr ∧ r'.x29 = rb0.sp - 0x60#64 ∧
          SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0x3f0#64) 48 ∗
        m.Heap (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21)) := by
  dsimp only; let plS := shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.2.2.2.2.2.2.1
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  refine reaches_pers_extract (mdp_rodata_sub_ent bug08MdpAtom.id b08Win0bbcAtom 0x0bbc
    bug08Lanon89Atom hlan89) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pers_extract (mdp_rodata_sub_ent bug08MdpAtom.id b08Win0bbcAtom 0x0bbc
    bug08Cst16Off30Atom hcst30) (by sep_frame; exact Entails.rfl) ?_
  mdp_split_uninit (spF + 0x3f0#64) [16, 8, 8, 1, 15]
  refine reaches_materialize_uninit (spF + 0x411#64) 15 (by sep_frame; exact Entails.rfl)
    fun pad15 hl15 => ?_
  have hcode : CodeAtomLoaded b08Win0bbcAtom plS ∗ ctx ⊢ CodeAtomLoaded b08Win0bbcAtom plS :=
    sepConj_elim_left _ _
  have hven := LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_no_veneers
    (parentId := bug08MdpAtom.id) (subId := b08Win0bbcAtom.id) (startOff := 0x0bbc) hno_ven
  have _ := hcode; have _ := hven b08Win0bbcAtom.id 0x100
  have _ := hven b08Win0bbcAtom.id 0x10c; have _ := hven b08Win0bbcAtom.id 0x15c
  rw [regs_eq_of_fields r
    { r with sp := spF, x19 := a.futPtr, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64,
             x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr,
             x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h24 := hr_24) (h25 := hr_25) (h26 := hr_26)
    (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hdrop_rem : 32 + m.freeStackNeed ≤ rem := by omega
  sym_steps 2
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0bbcAtom 0x0bbc (hrtMod.rust_no_alloc_shim_ok hrt))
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
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0bbcAtom 0x0bbc (hrtMod.rust_alloc_ok m pa sa hrt hm))
  sym_bind_regs rAl; have hcsAl := ‹CalleeSavedPreserved _ _›
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 21#64)).toNat = 21 from rfl]
  refine Reaches.assert_pure
    (φ := rAl.x0 ≠ 0#64 ∧ rAl.x0.toNat % 16 = 0 ∧ rAl.x0.toNat + 21 ≤ USER_VA_LIMIT ∧
      rAl.x0.toNat + 21 ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
  sym_step; sym_branch hbr_oom
  · exact False.elim (hbuf_nz (beq_iff_eq.mp hbr_oom))
  refine reaches_materialize_uninit rAl.x0 21 (by sep_frame; exact Entails.rfl) fun u21 hu21 => ?_
  dsimp only [rAl] at hbuf_nz hbuf_bnd ⊢
  sym_steps to 0x140
  have hw1_len : (AtomSep.Pure.writeSlice u21 0
      (leBytes128 (word128OfBytesLE
        (AtomSep.Pure.readSlice bug08Lanon89Atom.bytes 0 16) 0))).length = 21 := by
    rw [AtomSep.Pure.writeSlice_length (by simp [hu21]), hu21]
  have _ := hw1_len
  sym_steps to 0x154; sym_branch hbr_ctz
  · exact False.elim (hct_ne (by simpa using hbr_ctz))
  sym_step
  let str21 := AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice u21 0
      (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bug08Lanon89Atom.bytes 0 16) 0)))
    13 (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bug08Lanon89Atom.bytes 13 8) 0))
  have hstr21 : str21.length = 21 := by
    dsimp only [str21]; rw [AtomSep.Pure.writeSlice_length (by simp [hw1_len]), hw1_len]
  have hc30_eq : leBytes128 (word128OfBytesLE bug08Cst16Off30Atom.bytes 0) =
      leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 21#64 := by
    rw [b08_cst16_off30_bytes_eq]; decide
  rw [hc30_eq]
  refine reaches_apply_sub (pack_dummy_spe_21 m.Block (spF + 0x3f0#64) rAl.x0 h3f0_48 hstr21 hl15
      hbuf_nz hbuf_bnd)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_call (liftSubAtomOk bug08MdpAtom.id b08Win0bbcAtom 0x0bbc
    (b08_drop_spe_val_ok m (spF + 0x3f0#64) (.withString 24 str21 (3#8 :: pad15))
      (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21) hplR hno_ven hrt hm hdropSpe hdropSpeJt))
  sym_bind_regs rOut; have hcsOut := ‹CalleeSavedPreserved _ _›
  have hsimdOut : SimdV10To15Eq rb0 rOut :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call hsimd hcsSh) hcsAl) hcsOut
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimdOut⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-- Stage 2b (`+0x0934 -> +0x0748`): polls `get_kyber_pre_key`, runs `kem::KeyPair::from_public_and_private`,
allocates & drops the dummy `SPE`, skips `get_pre_key` because `pm.preKeyId = none` via `+0x3604 -> +0x3660`,
and launches `get_identity_key_pair`. -/
theorem b08_stage2b_kpk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r934 : MachineRegs} {rem pa sa : Nat} {wB0 wD0 kpkFut : BitVec 64}
    {dqCt dqOt dqLr dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chOt chLr : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {kpkRec : SignedPreKeyRecordStructure}
    {kpkPub kpkSec : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrtMod : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug08DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug08DropSpeJtAtom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug08Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug08Lanon89Atom pl)
    (ha : MdpArgsValid80 a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa : sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
      mallocPhysCost 21 + mallocPhysCost 16 ≤ pa)
    (hsa : sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
      mallocSlotsCost 21 + mallocSlotsCost 16 ≤ sa)
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = none)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat))
    (hb_ot : SpkFileBounded entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat))
    (hb_lr : SpkFileBounded entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat))
    (hkpk : evalGetKyberPreKey entries chOt chLr kp.preKeyId = some kpkRec)
    (hkpk_kp : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hr_sp : r934.sp = rb0.sp - 0xcf0#64) (hr_0 : r934.x0 = kpkFut)
    (hr_1 : r934.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id)
    (hr_19 : r934.x19 = a.futPtr) (hr_20 : r934.x20 = a.pollSretPtr)
    (hr_21 : r934.x21 = a.futPtr + 0x390#64) (hr_25 : r934.x25 = a.futPtr + 0x4f2#64)
    (hr_26 : r934.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hr_27 : r934.x27 = a.futPtr + 0x398#64)
    (hr_28 : r934.x28 = a.cxPtr) (hr_29 : r934.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r934)
    (hcont : ∀ (idKpFut wB0' wD0' : BitVec 64) (r748 : MachineRegs) (pa' sa' : Nat),
      r748.sp = rb0.sp - 0xcf0#64 → r748.x0 = idKpFut →
      r748.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id → r748.x19 = a.futPtr →
      r748.x20 = a.pollSretPtr → r748.x21 = a.futPtr + 0x390#64 →
      r748.x24 = a.futPtr + 0x2c8#64 → r748.x25 = a.futPtr + 0x4f2#64 →
      r748.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → r748.x27 = a.futPtr + 0x398#64 →
      r748.x28 = a.cxPtr → r748.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r748 →
      pa - (sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
        mallocPhysCost 21 + mallocPhysCost 16) ≤ pa' →
      sa - (sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
        mallocSlotsCost 21 + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0748#64)
        (ctx ∗ regsOwn r748 ∗ StackBelow spF rem ∗
          MdpFutAtIdBob m.Block pl a ourSpkKp kpkPub kpkSec idKpFut ∗
          BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
          openatCap ∗ fsEntries dqFs entries ∗ MdpSpfAtPpi a spF wB0' wD0' ∗
          m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0934#64)
      (ctx ∗ regsOwn r934 ∗ StackBelow spF rem ∗ MdpFutAtKpk pl a ourSpkKp kpkFut ∗
        BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
        openatCap ∗ fsEntries dqFs entries ∗ MdpSpfAtPpi a spF wB0 wD0 ∗
        m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  dsimp only [MdpFutAtKpk, MdpSpfAtPpi]
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 := ha.2.2
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_88 : (spF + 0x3f0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have haa0_48 : (spF + 0xaa0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  mdp_split_uninit (a.futPtr + 0x3d8#64) [8, 8, 8, 8]
  mdp_split_uninit (a.futPtr + 0x488#64) [8, 0x20, 1, 64]
  mdp_split_uninit spF [0x68, 8, 8, 0x10, 8]
  mdp_split_uninit (spF + 0xd8#64) [0x318, 88, 0x658, 48, 0x1b0]
  refine reaches_with_fut_vt sdeps.vt_get_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win0934Atom 0x0934 0 hmdp hno_ven b08Win0934Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r934
    { r934 with sp := spF, x0 := kpkFut, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
                x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
                x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
                x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h0 := hr_0) (h1 := hr_1) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21)
    (h25 := hr_25) (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x10; sym_step; sym_bind_regs rPollK
  have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollK) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0934Atom.id 0x0934).atomAddr
      b08Win0934Atom.id + 0x14#64)
    (liftSubAtomOk bug08MdpAtom.id b08Win0934Atom 0x0934
      (sdeps.poll_get_kpk_ok (spF + 0x3f0#64) kpkFut a.kyberPreKeyStorePtr kp.preKeyId
        dqOt dqLr dqFs entries chOt chLr pa sa))
    hspF_al rfl (by dsimp [getKyberPreKeyPollSpec]; omega)
    (by dsimp only [rPollK, getKyberPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_88, hkpk_80, hv_ot, hv_lr, hb_ot, hb_lr,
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
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x3f0#64) kpkRec.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 24#64) kpkRec.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 48#64) kpkRec.signature)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
  rw [regs_eq_of_fields rK2
    { rK2 with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
               x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h20 := hcsK2.x20_eq) (h21 := hcsK2.x21_eq)
    (h25 := hcsK2.x25_eq) (h26 := hcsK2.x26_eq) (h27 := hcsK2.x27_eq)
    (h28 := hcsK2.x28_eq) (h29 := hcsK2.x29_eq)]
  mdp_forget_u64s (spF + 0x90#64) [_]; mdp_forget_u64s (spF + 0xb0#64) [_, _]
  mdp_merge_uninit (spF + 0x88#64) [8, 8]
  sym_steps 2; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  sym_bind_regs rBbc; mdp_exit_to bug08MdpAtom.id ctx 0x0bbc#64
  refine reaches_with_fut_vt sdeps.vt_get_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine mdp_with_maxLog bug08MdpAtom.id b08Win0bbcAtom 0x0bbc hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug08MdpAtom b08Win0bbcAtom 0x0bbc 0 hmdp hno_ven b08Win0bbcAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 b08Win0bbcAtom.id 0x54; have _ := hven1 b08Win0bbcAtom.id 0x78
  have _ := hven1 b08Win0bbcAtom.id 0xc0; have _ := hven1 b08Win0bbcAtom.id 0xdc
  have _ := hven1 b08Win0bbcAtom.id 0xf4
  sym_steps to 0x38; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdK2)
  mdp_drop_noop pl bug08MdpAtom.id ctx b08Win0bbcAtom 0x0bbc rPreD spF rem 0x44#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x21 := kpkFut,
              x22 := BitVec.ofNat 64 kpkRec.publicKey.length, x23 := pubPtr,
              x24 := pl.atomAddr getKyberPreKeyFutVtAtom.id, x25 := a.futPtr + 0x4f2#64,
              x26 := spF + 0x380#64, x27 := BitVec.ofNat 64 kpkRec.privateKey.length,
              x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0bbcAtom 0x0bbc (hdealloc_ok kpkFut 16 paK saK))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_branch hbr1
  · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
  sym_steps to 0x78
  have hpub63 : kpkRec.publicKey.length < 2 ^ 63 := by omega
  have hpriv63 : kpkRec.privateKey.length < 2 ^ 63 := by omega
  have hpub_b : pubPtr.toNat + kpkRec.publicKey.length ≤ 2 ^ 64 := by omega
  have hpriv_b : privPtr.toNat + kpkRec.privateKey.length ≤ 2 ^ 64 := by omega
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0bbcAtom 0x0bbc
    (pext.kem_kp_serde_ok (spF + 0xaa0#64) pubPtr privPtr .full .full
      kpkRec.publicKey kpkRec.privateKey paK saK))
  have hcsKem := ‹CalleeSavedPreserved _ _›
  rw [kemKeyPairHeapAfter_eq_some m paK saK hkpk_kp, hkpk_kp]
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn]
  sym_open_inv as ⟨tail8K, _, _, htl8K⟩
  refine reaches_apply_sub (reloc_kemKeyPair m.Block kpkPub kpkSec ((spF + 0xaa0#64) + 8#64)
    (a.futPtr + 0x3d8#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kemBs, hlKem⟩
  have hkem_sp := split_ptsTo32_u64s (spF + 0xaa8#64) hlKem
  have hkem_dst := (split_ptsTo32_u64s (a.futPtr + 0x3d8#64) hlKem).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkem_sp hkem_dst ⊢
  sep_rw [Entails.of_eq hkem_sp]
  sym_steps 13; sym_bind_regs rD1P
  have hsimdD1P : SimdV10To15Eq rb0 rD1P :=
    mdp_simd_after_call (mdp_simd_after_call hsimdD hcsDeF) hcsKem
  sep_rw [Entails.of_eq hkem_dst]
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x3d8#64) .full kemBs)
    (KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block pubPtr kpkRec.publicKey capPub hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block privPtr kpkRec.privateKey capPriv hpriv_le hpriv_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block sigPtr kpkRec.signature capSig hsig_le hsig_bnd
    (by sep_frame; exact Entails.rfl) ?_
  let paK2 := paK - mallocPhysCost 1568 - mallocPhysCost 3168
  let saK2 := saK - mallocSlotsCost 1568 - mallocSlotsCost 3168
  refine reaches_cond_dealloc_sub bug08MdpAtom.id ctx b08Win0bbcAtom 0x0bbc m rD1P spF pubPtr capPub
    paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc).atomAddr b08Win0bbcAtom.id + 0xc4#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug08MdpAtom.id m hplR hrt hm b08Win0bbcAtom 0x0bbc capPub hcapPub63 pubPtr paK2 saK2)
    fun rD1 hcsD1 => ?_
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdD1P hcsD1
  rw [regs_eq_of_fields rD1
    { rD1 with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x26 := spF + 0x380#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h26 := hcsD1.x26_eq)
    (h29 := hcsD1.x29_eq)]
  sym_steps 4; sym_bind_regs rD2P; have hsimdD2P : SimdV10To15Eq rb0 rD2P := simdV10To15Eq_upd hsimdD1
  refine reaches_cond_dealloc_sub bug08MdpAtom.id ctx b08Win0bbcAtom 0x0bbc m rD2P spF privPtr capPriv
    paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc).atomAddr b08Win0bbcAtom.id + 0xe0#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug08MdpAtom.id m hplR hrt hm b08Win0bbcAtom 0x0bbc capPriv hcapPriv63 privPtr paK2 saK2)
    fun rD2 hcsD2 => ?_
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD2P hcsD2
  rw [regs_eq_of_fields rD2
    { rD2 with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x24 := a.futPtr + 0x2c8#64,
               x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
               x27 := a.futPtr + 0x398#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h20 := hcsD2.x20_eq) (h24 := hcsD2.x24_eq)
    (h25 := hcsD2.x25_eq) (h26 := hcsD2.x26_eq) (h27 := hcsD2.x27_eq) (h29 := hcsD2.x29_eq)]
  have hp88 := (ptsToU64_pair_eq (spF + 0x88#64) (BitVec.ofNat 64 capPriv) (a.futPtr + 0x398#64)).symm
  have hpb0 := (ptsToU64_pair_eq (spF + 0xb0#64) (BitVec.ofNat 64 capSig) (a.futPtr + 0x390#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp88 hpb0; sep_rw [hp88, hpb0]
  sym_steps 2; sym_bind_regs rD3P; have hsimdD3P : SimdV10To15Eq rb0 rD3P := simdV10To15Eq_upd hsimdD2
  refine reaches_cond_dealloc_slot bug08MdpAtom.id ctx b08Win0bbcAtom 0x0bbc m rD3P spF (spF + 0x70#64)
    sigPtr capSig paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc).atomAddr b08Win0bbcAtom.id + 0xf8#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by mdp_cond_dealloc bug08MdpAtom.id m hplR hrt hm b08Win0bbcAtom 0x0bbc capSig hcapSig63 sigPtr paK2 saK2)
    fun rD3 hcsD3 => ?_
  have hsimdD3 : SimdV10To15Eq rb0 rD3 := simdV10To15Eq_step hsimdD3P hcsD3
  mdp_forget_u64s (spF + 0x3f0#64) [_, _, _, _, _, _, _, _, _, _]
  mdp_forget [(spF + 0x440#64, 4)]
  refine reaches_forget_at (spF + 0x444#64) 4 ?_ (hlen := hpad4Kpk)
  mdp_split_uninit (spF + 0x3f0#64) [48, 32]
  mdp_merge_uninit (spF + 0x420#64) [32, 4, 4]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  rw [hkp, hopk]; dsimp only [OptKyberPayloadOwn, OptPreKeyIdAt]
  sym_open_inv as ⟨tail4Opk, pad4Kp, h78, htl4Opk, hkp24, hl4Kp⟩
  refine reaches_apply_sub (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ctBoxPtr, hct_ne⟩; dsimp only [MdpPpiEnv]
  refine reaches_apply_sub (mdp_dup_sub (CodeAtomLoaded b08Win0bbcAtom
      (shiftAtomPl pl bug08MdpAtom.id b08Win0bbcAtom.id 0x0bbc) ∗ ctx))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b08_dummy_spe_0cb4 ctx m a rb0 rD3 spF ctBoxPtr dqCt paK2 saK2 rem
      hplR hno_ven hrt hm hrtMod hdropSpe hdropSpeJt hcst30 hlan89 ha hspF_al hspF_bnd
      (by omega) (by omega) (by omega) hct_ne hcsD3.sp_eq hcsD3.x19_eq hcsD3.x24_eq
      hcsD3.x25_eq hcsD3.x26_eq hcsD3.x27_eq hcsD3.x28_eq hcsD3.x29_eq hsimdD3) fun pc' => ?_
  sym_open_inv as ⟨rD1c, hpc', hspC, h19C, h20C, h21C, h24C, h25C, h26C, h27C, h28C, h29C, hsimdC⟩
  rw [hpc']
  let d1Opk := word32OfBytesLE tail4Opk 0
  have hd1Opk : leBytes32 d1Opk = tail4Opk := leBytes32_word32_exact htl4Opk
  have h78_eq : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗
      ptsTo ((a.ctPtr + 0x78#64) + 4#64) dqCt tail4Opk) =
      ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1Opk) := by
    dsimp only [ptsToU32]; rw [← hd1Opk]
    simpa only [show (leBytes32 0#32).length = 4 from rfl] using
      (ptsTo_append (addr := a.ctPtr + 0x78#64) (dq := dqCt)
        (bs1 := leBytes32 0#32) (bs2 := leBytes32 d1Opk) (by simp)).symm
  sep_rw [Entails.of_eq h78_eq]
  rw [regs_eq_of_fields rD1c
    { rD1c with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.ctPtr + 0x90#64,
                x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
                x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hspC) (h19 := h19C) (h20 := h20C) (h21 := h21C) (h24 := h24C) (h25 := h25C)
    (h26 := h26C) (h27 := h27C) (h28 := h28C) (h29 := h29C)]
  sym_steps 7; sym_bind_regs r3604; mdp_exit_to bug08MdpAtom.id ctx 0x3604#64
  refine reaches_with_sub bug08MdpAtom b08Win3604Atom 0x3604 0 hmdp hno_ven b08Win3604Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode3604 _ => ?_
  have _ := hcode3604; sym_steps 2; sym_bind_regs r3660; mdp_exit_to bug08MdpAtom.id ctx 0x3660#64
  refine reaches_materialize_uninit (a.futPtr + 0x4b1#64) 64 (by sep_frame; exact Entails.rfl)
    fun tail64Opk hl64Opk => ?_
  refine reaches_pers_extract (mdp_vt_get_id_kp hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug08MdpAtom b08Win3660Atom 0x3660 0 hmdp hno_ven b08Win3660Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode3660 _ => ?_
  have _ := hcode3660; sym_steps 5; sym_step; sym_bind_regs rCallId
  have hsimdCI : SimdV10To15Eq rb0 rCallId :=
    simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdC)))
  let paK3 := paK2 - mallocPhysCost 21; let saK3 := saK2 - mallocSlotsCost 21
  refine reaches_blr_call (rb := rCallId) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win3660Atom.id 0x3660).atomAddr
      b08Win3660Atom.id + 0x18#64)
    (liftSubSymOk bug08MdpAtom.id b08Win3660Atom 0x3660
      (sdeps.get_id_kp_ok a.identityStorePtr paK3 saK3))
    hspF_al rfl (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [rCallId, getIdentityKeyPairSpec, boxed16SelfTraitSpec]
        rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rId1 hcsId1 => ?_
  dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_id⟩
  have hsimdId1 : SimdV10To15Eq rb0 rId1 := simdV10To15Eq_step hsimdCI hcsId1
  rw [regs_eq_of_fields rId1
    { rId1 with sp := spF, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
                x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
                x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
                x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsId1.sp_eq) (h1 := hvt_id) (h19 := hcsId1.x19_eq) (h20 := hcsId1.x20_eq)
    (h21 := hcsId1.x21_eq) (h24 := hcsId1.x24_eq) (h25 := hcsId1.x25_eq) (h26 := hcsId1.x26_eq)
    (h27 := hcsId1.x27_eq) (h28 := hcsId1.x28_eq) (h29 := hcsId1.x29_eq)]
  sym_steps 3; sym_bind_regs r748; mdp_exit_to bug08MdpAtom.id ctx 0x0748#64
  refine reaches_apply_sub (pack_optKeyPair_none (a.futPtr + 0x4b0#64) (by bv_omega) hl64Opk)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h78_eq.symm]
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
    (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pack_optPreKeyId_none (a.ctPtr + 0x78#64) dqCt h78 htl4Opk)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pack_optKyberPayload_some m.Block (a.ctPtr + 0x90#64) dqCt kp hkp24 hl4Kp)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (repack_pksm_own hct_248 hpad7Pm)
    (by rw [hkp, hopk]; sep_frame; exact Entails.rfl) ?_
  mdp_forget [(spF + 0x70#64, 8), (spF + 0x88#64, 8)]
  mdp_forget_u64s (spF + 0xaa0#64) [_, _, _, _, _]
  refine reaches_forget_at (spF + 0xac8#64) 8 ?_ (hlen := htl8K)
  mdp_merge_uninit spF [0x68, 8, 8, 0x10, 8]
  mdp_merge_uninit (spF + 0xd8#64) [0x318, 48, 40, 0x658, 40, 8, 0x1b0]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [MdpFutAtIdBob, MdpPpiEnv, MdpSpfAtPpi, ptsToU64, ptsToU8]
                       sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont rId1.x0 (BitVec.ofNat 64 capSig) privPtr r748 (paK3 - mallocPhysCost 16)
      (saK3 - mallocSlotsCost 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdId1) (by omega) (by omega))

/-! ## 3. Stage 2c: `get_identity_key_pair`, `is_same_account`, & `initialize_bob_session` (`+0x0748 -> +0x0994`) -/

/-- First half of Bob staging (`b08Win1090Atom + 0x00..0x104`): reassembles `(ourIk, ourIdSk)`
at `a.futPtr + 0x798`, stages `RecipientParameters` fields onto `spF`, and calls
`IdentityKey::is_same_account`. -/
private theorem b08_bob_stage_pre_1090 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded b08Win1090Atom
      (shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    (dqCt dqLoc dqRem : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 8)
    (pm : PreKeySignalMessage) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (kemBs opkBs : List (BitVec 8)) (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8) (skHead7 : List (BitVec 8))
    (wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64)
    (hfold_ik : (ptsTo (a.futPtr + 0x798#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 7#64) .full wMid0 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 15#64) .full wMid1 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 23#64) .full wMid2 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 31#64) .full wMid3) ⊢
      ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7)
    (hfold_sk : (ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 39#64) .full wMid4 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 47#64) .full wMid5 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 55#64) .full w55 ∗
      ptsToU8 ((a.futPtr + 0x798#64) + 63#64) .full a63) ⊢
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full ourIdSk.bytes.toList)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (ha : MdpArgsValid80 a) (hspF_al : spF.toNat % 16 = 0) (hrem : 1184 ≤ rem)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_20 : r.x20 = a.pollSretPtr)
    (hr_23 : r.x23 = wMid1) (hr_24 : r.x24 = a.futPtr + 0x2c8#64)
    (hr_26 : r.x26 = spF + 0x380#64) (hr_27 : r.x27 = wMid4)
    (hr_28 : r.x28 = a.cxPtr) (hr_29 : r.x29 = spF + 0xc90#64)
    (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090
    Reaches onExit (plS.atomAddr b08Win1090Atom.id)
      ((CodeAtomLoaded b08Win1090Atom plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
        MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsTo (a.futPtr + 0x3d8#64) .full kemBs ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsTo (a.futPtr + 0x4b0#64) .full opkBs ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU64 (spF + 0x70#64) .full wMid0 ∗ ptsToU64 (spF + 0x88#64) .full wMid2 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToU64 (spF + 0xb0#64) .full wMid5 ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xd0#64) .full wMid3 ∗
        ptsTo (spF + 0x3d8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToUninit (spF + 0x3f0#64) 65 ∗ ptsToUninit (spF + 0x570#64) 32 ∗
        ptsToUninit (spF + 0x6b0#64) 32 ∗ ptsToUninit (spF + 0x7f0#64) 32 ∗
        ptsToUninit (spF + 0x940#64) 64 ∗ ptsToUninit (spF + 0xaa0#64) 64 ∗
        ptsToU64 (spF + 0xc00#64) .full w55 ∗ ptsToU8 (spF + 0xc08#64) .full a63)
      (fun pc' => ⌜pc' = plS.atomAddr b08Win1090Atom.id + 0x104#64⌝ ∗
        ∃ₛ rSa, ⌜rSa.sp = spF ∧
          rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64) ∧
          rSa.x19 = a.futPtr ∧ rSa.x21 = a.ctPtr + 0x90#64 ∧
          rSa.x22 = spF + 0xaa0#64 ∧ rSa.x23 = spF + 0x940#64 ∧
          rSa.x24 = a.futPtr + 0x398#64 ∧ rSa.x26 = spF + 0x380#64 ∧
          rSa.x28 = a.cxPtr ∧ rSa.x29 = spF + 0xc90#64 ∧ SimdV10To15Eq rb0 rSa⌝ ∗
        regsOwn rSa ∗ StackBelow spF rem ∗ MdpPpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x4b0#64) 65 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x88#64) 8 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0xb0#64) 8 ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 7 ∗
        ptsToU128 (spF + 0x3f0#64) .full (word128OfBytesLE opkBs 0) ∗
        ptsTo (spF + 0x400#64) .full
          (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
            leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
        ptsToU128 (spF + 0x420#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
        ptsToU8 (spF + 0x430#64) .full (opkBs.getD 64 0#8) ∗
        ptsTo (spF + 0x570#64) .full kemBs ∗
        ptsTo (spF + 0x6b0#64) .full pm.identityKey.publicKey.bytes.toList ∗
        ptsToU128 (spF + 0x7f0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x800#64) .full (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
        ptsTo (spF + 0x940#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo (spF + 0x960#64) .full ourIdSk.bytes.toList ∗
        ptsTo (spF + 0xaa0#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (spF + 0xac0#64) .full ourSpkKp.privateKey.bytes.toList ∗
        ptsToUninit (spF + 0xc00#64) 9) := by
  dsimp only; let plS := shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have _ := hspF_al; have _ := hrem
  have hcode : CodeAtomLoaded b08Win1090Atom plS ∗ ctx ⊢ CodeAtomLoaded b08Win1090Atom plS :=
    sepConj_elim_left _ _
  have hven := LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_no_veneers
    (parentId := bug08MdpAtom.id) (subId := b08Win1090Atom.id) (startOff := 0x1090) hno_ven
  have _ := hcode; have _ := hven b08Win1090Atom.id 0x100
  (conv => arg 3; dsimp only [MdpPpiEnv, KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt])
  sym_open_inv as ⟨_, _, _, hb_bk, hb_ik⟩
  refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqLoc lName lDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨lDev32, hlDev⟩
  refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rDev32, hrDev⟩
  mdp_split_uninit (a.futPtr + 0x798#64) [7, 8, 8, 8, 8, 8, 8, 8, 1]
  mdp_split_uninit (spF + 0x3f0#64) [16, 32, 16, 1]
  mdp_split_uninit (spF + 0x7f0#64) [16, 16]
  mdp_split_uninit (spF + 0x940#64) [32, 32]
  mdp_split_uninit (spF + 0xaa0#64) [32, 32]
  have hopk_s := split_ptsTo65_qwords4_u8 (a.futPtr + 0x4b0#64) hlOpk
  have hbk_s := split_ptsTo32_dq (a.ctPtr + 0xa8#64) dqCt (bs := pm.baseKey.bytes.toList)
    pm.baseKey.bytes.2
  have hik_s := split_ptsTo32_dq (a.ctPtr + 0xc8#64) dqCt
    (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_ik hfold_sk hopk_s hbk_s hik_s
  sep_rw [Entails.of_eq hopk_s, Entails.of_eq hbk_s, Entails.of_eq hik_s]
  refine reaches_materialize_uninit (a.futPtr + 0x798#64) 7 (by sep_frame; exact Entails.rfl)
    fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r
    { r with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x23 := wMid1,
             x24 := a.futPtr + 0x2c8#64, x26 := spF + 0x380#64, x27 := wMid4,
             x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h23 := hr_23) (h24 := hr_24)
    (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x6c
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, leBytes32_word32_4, List.take, List.drop]
  refine reaches_apply_sub hfold_ik (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x94
  refine reaches_apply_sub hfold_sk (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x100
  sep_rw [Entails.of_eq hik_s.symm, Entails.of_eq hbk_s.symm]
  have hik_o : ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.futPtr + 0x798#64) .full ourIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  have hik_t : ptsTo (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp hb_ik, emp_sepConj]; exact Entails.rfl
  have hpack_spk :
      (ptsTo (a.futPtr + 0x398#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (a.futPtr + 0x3b8#64) .full ourSpkKp.privateKey.bytes.toList) ⊢
      KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp := by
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
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win1090Atom 0x1090
    (pext.identity_key_same_account_ok (a.futPtr + 0x798#64) a.localAddrPtr (a.ctPtr + 0xc8#64)
      a.remoteAddrPtr .full dqLoc dqCt dqRem ourIk lName lDev32 pm.identityKey rName rDev32))
  sym_bind_regs rSa; have hcsSa := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hx0_sa⟩
  have hsimdSa : SimdV10To15Eq rb0 rSa := mdp_simd_after_call hsimd hcsSa
  refine reaches_apply_sub (Entails.trans
      (protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev32)
      (by rw [hlDev]; exact Entails.rfl)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.trans
      (protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev32)
      (by rw [hrDev]; exact Entails.rfl)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (a.futPtr + 0x3d8#64) 32 ?_ (hlen := hlKem)
  refine reaches_forget_reloc (reloc_idKey .full ourIk) (a.futPtr + 0x798#64) (by bv_omega)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (a.futPtr + 0x7b8#64) 32 ?_ (hlen := by simp)
  mdp_forget [(a.futPtr + 0x4b0#64, 16), (a.futPtr + 0x4c0#64, 16), (a.futPtr + 0x4d0#64, 16),
    (a.futPtr + 0x4e0#64, 16), (a.futPtr + 0x4f0#64, 1), (spF + 0x70#64, 8), (spF + 0x88#64, 8),
    (spF + 0xb0#64, 8), (spF + 0xd0#64, 8), (spF + 0x3d8#64, 7), (spF + 0xc00#64, 8),
    (spF + 0xc08#64, 1)]
  mdp_merge_uninit (a.futPtr + 0x4b0#64) [16, 16, 16, 16, 1]
  mdp_merge_uninit (a.futPtr + 0x798#64) [32, 32]
  mdp_merge_uninit (spF + 0xc00#64) [8, 1]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rSa)
  exact pure_sepConj_intro_left ⟨rfl, by dsimp only [rSa]; exact hx0_sa, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, hsimdSa⟩
    (Entails.trans (by
      dsimp only [MdpPpiEnv, ptsToU64, ptsToU8, ptsToU128]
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

/-- Second half of Bob staging (`b08Win1090Atom + 0x104..0x18c`): copies staged fields into
`RecipientParamsOwn` at `a.futPtr + 0x658` and clears temporary stack buffers. -/
private theorem b08_bob_stage_post_1194 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded b08Win1090Atom
      (shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 rSa : MachineRegs) (spF : BitVec 64)
    (lName rName : List (BitVec 8)) (pm : PreKeySignalMessage)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (ourOpkKp : Option KeyPair) (kpkPub kpkSec : List (BitVec 8))
    (kemBs opkBs : List (BitVec 8)) (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (ha : MdpArgsValid80 a) (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : rSa.sp = spF)
    (hr_0 : rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64))
    (hr_19 : rSa.x19 = a.futPtr) (hr_21 : rSa.x21 = a.ctPtr + 0x90#64)
    (hr_22 : rSa.x22 = spF + 0xaa0#64) (hr_23 : rSa.x23 = spF + 0x940#64)
    (hr_24 : rSa.x24 = a.futPtr + 0x398#64) (hr_26 : rSa.x26 = spF + 0x380#64)
    (hr_28 : rSa.x28 = a.cxPtr) (hr_29 : rSa.x29 = spF + 0xc90#64)
    (hsimd : SimdV10To15Eq rb0 rSa) :
    let plS := shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090
    Reaches onExit (plS.atomAddr b08Win1090Atom.id + 0x104#64)
      ((CodeAtomLoaded b08Win1090Atom plS ∗ ctx) ∗ regsOwn rSa ∗
        ptsToUninit (a.futPtr + 0x658#64) 0x130 ∗
        (ptsTo (a.futPtr + 0x718#64) .full kemBs -∗
          KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec) ∗
        (ptsTo (a.futPtr + 0x740#64) .full opkBs -∗
          OptKeyPairAt (a.futPtr + 0x740#64) .full ourOpkKp) ∗
        ptsToU128 (spF + 0x3f0#64) .full (word128OfBytesLE opkBs 0) ∗
        ptsTo (spF + 0x400#64) .full
          (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
            leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
        ptsToU128 (spF + 0x420#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
        ptsToU8 (spF + 0x430#64) .full (opkBs.getD 64 0#8) ∗
        ptsTo (spF + 0x570#64) .full kemBs ∗
        ptsTo (spF + 0x6b0#64) .full pm.identityKey.publicKey.bytes.toList ∗
        ptsToU128 (spF + 0x7f0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x800#64) .full (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
        ptsTo (spF + 0x940#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo (spF + 0x960#64) .full ourIdSk.bytes.toList ∗
        ptsTo (spF + 0xaa0#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (spF + 0xac0#64) .full ourSpkKp.privateKey.bytes.toList)
      (fun pc' => ⌜pc' = plS.atomAddr b08Win1090Atom.id + 0x18c#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x0 = a.futPtr + 0x658#64 ∧ r'.x1 = a.futPtr + 0x398#64 ∧
          r'.x8 = spF + 0x3f0#64 ∧ r'.x19 = a.futPtr ∧ r'.x26 = spF + 0x380#64 ∧
          r'.x28 = a.cxPtr ∧ r'.x29 = spF + 0xc90#64 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗
        RecipientParamsOwn m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64) .full
          ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
          (isSameAccountBool ourIk lName pm.identityKey rName) ∗
        ptsToUninit (spF + 0x3f0#64) 65 ∗ ptsToUninit (spF + 0x570#64) 32 ∗
        ptsToUninit (spF + 0x6b0#64) 32 ∗ ptsToUninit (spF + 0x7f0#64) 32 ∗
        ptsToUninit (spF + 0x940#64) 64 ∗ ptsToUninit (spF + 0xaa0#64) 64) := by
  dsimp only; let plS := shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1; have _ := hspF_al
  have hcode : CodeAtomLoaded b08Win1090Atom plS ∗ ctx ⊢ CodeAtomLoaded b08Win1090Atom plS :=
    sepConj_elim_left _ _
  have _ := hcode
  mdp_split_uninit (a.futPtr + 0x658#64) [32, 32, 32, 32, 32, 32, 32, 8, 16, 16, 16, 16, 1, 1, 6]
  refine reaches_materialize_uninit (a.futPtr + 0x782#64) 6 (by sep_frame; exact Entails.rfl)
    fun pad6 hl6 => ?_
  rw [regs_eq_of_fields rSa
    { rSa with sp := spF,
               x0 := if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64,
               x19 := a.futPtr, x21 := a.ctPtr + 0x90#64, x22 := spF + 0xaa0#64,
               x23 := spF + 0x940#64, x24 := a.futPtr + 0x398#64, x26 := spF + 0x380#64,
               x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hr_sp) (h0 := hr_0) (h19 := hr_19) (h21 := hr_21) (h22 := hr_22)
    (h23 := hr_23) (h24 := hr_24) (h26 := hr_26) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x18c; sym_bind_regs rOut
  rw [readSlice_0_32 (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2,
      readSlice_0_32 (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2,
      readSlice_0_32 (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2,
      readSlice_0_32 (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2,
      readSlice_0_32 (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2,
      leBytes128_pair32_eq (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2,
      leBytes128_pair32_eq (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2,
      leBytes128_pair32_eq (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2,
      leBytes128_pair32_eq (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2,
      leBytes128_pair32_eq (bs := kemBs) hlKem,
      leBytes128_pair32_eq (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2,
      leBytes128_drop16_eq (bs := pm.baseKey.bytes.toList) pm.baseKey.bytes.2]
  simp only [trunc8_zext64]
  have hopk_d := (split_ptsTo65_qwords4_u8 (a.futPtr + 0x740#64) hlOpk).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_d
  dsimp only [ptsToU128, ptsToU8] at hopk_d; sep_rw [Entails.of_eq hopk_d]
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x718#64) .full kemBs)
    (KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x740#64) .full opkBs)
    (OptKeyPairAt (a.futPtr + 0x740#64) .full ourOpkKp)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pack_recipientParams m.Block a.futPtr a.ctPtr ourIk ourIdSk ourSpkKp
    pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
    (isSameAccountBool ourIk lName pm.identityKey rName) pad6 hfut_bnd hl6)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x570#64) 32 ?_ (hlen := hlKem)
  mdp_forget [(spF + 0x6b0#64, 32), (spF + 0x940#64, 32), (spF + 0x960#64, 32),
    (spF + 0xaa0#64, 32), (spF + 0xac0#64, 32), (spF + 0x3f0#64, 16), (spF + 0x400#64, 32),
    (spF + 0x420#64, 16), (spF + 0x430#64, 1), (spF + 0x7f0#64, 16), (spF + 0x800#64, 16)]
  mdp_merge_uninit (spF + 0x3f0#64) [16, 32, 16, 1]
  mdp_merge_uninit (spF + 0x7f0#64) [16, 16]
  mdp_merge_uninit (spF + 0x940#64) [32, 32]
  mdp_merge_uninit (spF + 0xaa0#64) [32, 32]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-- Executes `initialize_bob_session`, copies `bobSd0` to `a.futPtr + 0x4f8`, and launches
`get_local_registration_id` (`b08Win1090Atom + 0x18c..0x228 -> +0x0994`). -/
private theorem b08_bob_exec_121c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rBobPre : MachineRegs} {rem paI saI : Nat}
    {dqCt : Dfrac} {lName rName : List (BitVec 8)}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData} {post : BitVec 64 → SepProp}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : MdpArgsValid80 a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa : pops.callPhys + mallocPhysCost 16 ≤ paI)
    (hsa : pops.callSlots + mallocSlotsCost 16 ≤ saI)
    (hterm : Kyber1024DecapsTerminates kpkSec)
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext none
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext none)
    (hmlkem : pops.allowMlKem)
    (hB_sp : rBobPre.sp = rb0.sp - 0xcf0#64) (hB_0 : rBobPre.x0 = a.futPtr + 0x658#64)
    (hB_1 : rBobPre.x1 = a.futPtr + 0x398#64) (hB_8 : rBobPre.x8 = (rb0.sp - 0xcf0#64) + 0x3f0#64)
    (hB_19 : rBobPre.x19 = a.futPtr) (hB_26 : rBobPre.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hB_28 : rBobPre.x28 = a.cxPtr) (hB_29 : rBobPre.x29 = (rb0.sp - 0xcf0#64) + 0xc90#64)
    (hsimdBP : SimdV10To15Eq rb0 rBobPre)
    (hcont : ∀ (localRegFut : BitVec 64) (r994 : MachineRegs) (pa' sa' : Nat),
      r994.sp = rb0.sp - 0xcf0#64 → r994.x0 = localRegFut →
      r994.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id → r994.x19 = a.futPtr →
      r994.x20 = a.pollSretPtr → r994.x21 = a.futPtr + 0x390#64 →
      r994.x25 = a.futPtr + 0x4f2#64 → r994.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      r994.x27 = a.futPtr + 0x398#64 → r994.x28 = a.cxPtr → r994.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r994 →
      paI - (pops.callPhys + mallocPhysCost 16) ≤ pa' →
      saI - (pops.callSlots + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0994#64)
        (ctx ∗ regsOwn r994 ∗ StackBelow spF rem ∗
          MdpFutAtLocalReg m.Block pl a ourSpkKp kpkPub kpkSec bobSd0 localRegFut ∗
          BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          MdpSpfAtLocalReg a spF ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit
      ((shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090).atomAddr b08Win1090Atom.id + 0x18c#64)
      (CodeAtomLoaded b08Win1090Atom (shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090) ∗
        ctx ∗ regsOwn rBobPre ∗ StackBelow spF rem ∗
        MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3d8#64) 32 ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x4b0#64) 65 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToUninit (a.futPtr + 0x4f8#64) 0x158 ∗
        ptsToUninit (a.futPtr + 0x650#64) 8 ∗
        RecipientParamsOwn m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64) .full
          ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec none
          (isSameAccountBool ourIk lName pm.identityKey rName) ∗
        ptsToUninit (a.futPtr + 0x788#64) 8 ∗ ptsToUninit (a.futPtr + 0x790#64) 8 ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ((RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
          PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey) -∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs) ∗
        ptsToUninit spF 0x70 ∗ ptsToUninit (spF + 0x70#64) 8 ∗
        ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToUninit (spF + 0x88#64) 8 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToUninit (spF + 0xb0#64) 8 ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 0x300 ∗
        ptsToUninit (spF + 0x3d8#64) 7 ∗ ptsToUninit (spF + 0x3df#64) 17 ∗
        ptsToUninit (spF + 0x3f0#64) 65 ∗ ptsToUninit (spF + 0x431#64) 0x13f ∗
        ptsToUninit (spF + 0x570#64) 32 ∗ ptsToUninit (spF + 0x590#64) 0x120 ∗
        ptsToUninit (spF + 0x6b0#64) 32 ∗ ptsToUninit (spF + 0x6d0#64) 0x120 ∗
        ptsToUninit (spF + 0x7f0#64) 32 ∗ ptsToUninit (spF + 0x810#64) 0x130 ∗
        ptsToUninit (spF + 0x940#64) 64 ∗ ptsToUninit (spF + 0x980#64) 0x120 ∗
        ptsToUninit (spF + 0xaa0#64) 64 ∗ ptsToUninit (spF + 0xae0#64) 0x120 ∗
        ptsToUninit (spF + 0xc00#64) 9 ∗ ptsToUninit (spF + 0xc09#64) 0x77 ∗
        m.Heap paI saI ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_344 : (spF + 0x3f0#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hx29_spF : rb0.sp - 0x60#64 = spF + 0xc90#64 := by dsimp only [spF]; bv_omega
  have hvenB : ∀ id off, (shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090).veneerAt id off = none :=
    fun id off => by
      dsimp only [shiftAtomPl, LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftVeneerAt]
      split <;> exact hno_ven _ _
  have _ := hvenB b08Win1090Atom.id 0x18c; have _ := hvenB b08Win1090Atom.id 0x1c4
  have _ := hvenB b08Win1090Atom.id 0x1f0
  refine reaches_pers_extract (mdp_vt_get_local_reg hvt) (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rBobPre
    { rBobPre with sp := spF, x0 := a.futPtr + 0x658#64, x1 := a.futPtr + 0x398#64,
                   x8 := spF + 0x3f0#64, x19 := a.futPtr, x26 := spF + 0x380#64,
                   x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hB_sp) (h0 := hB_0) (h1 := hB_1) (h8 := hB_8) (h19 := hB_19)
    (h26 := hB_26) (h28 := hB_28) (h29 := hB_29)]
  mdp_merge_uninit (spF + 0x3f0#64) [65, 0x13f]; mdp_split_uninit (spF + 0x3f0#64) [344, 0x28]
  mdp_merge_uninit (spF + 0xaa0#64) [64, 0x120]; mdp_split_uninit (spF + 0xaa0#64) [288, 0x40]
  have hst_bob : pops.callStack ≤ rem := by omega
  have hpa_bob : pops.callPhys ≤ paI := by omega
  have hsa_bob : pops.callSlots ≤ saI := by omega
  have hterm_imp : pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey
      pm.baseKey kp.ciphertext none = true → Kyber1024DecapsTerminates kpkSec := fun _ => hterm
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win1090Atom 0x1090
    (pext.initialize_bob_session_ok hmlkem (spF + 0x3f0#64) (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64)
      (a.futPtr + 0x398#64) .full dqCt .full ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext none
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp paI saI))
  sym_bind_regs rBob; have hcsBob := ‹CalleeSavedPreserved _ _›
  have hsimdBob : SimdV10To15Eq rb0 rBob := mdp_simd_after_call hsimdBP hcsBob
  sym_open_inv as ⟨paB, saB, hpaB, hsaB⟩
  refine reaches_apply_sub (sepImp_mp_swap
    (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey)
    (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_recipientParams_keep_kem m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64)
    ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec none
    (isSameAccountBool ourIk lName pm.identityKey rName) (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hbob]; dsimp only [SessionStructureResultOwn]
  refine reaches_apply_sub (relocHead_sessionStructure m.Block bobSd0 (spF + 0x3f0#64)
    (a.futPtr + 0x4f8#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs336, hw0, hl336⟩
  have hs_sp := split_ptsTo336_head48 (spF + 0x3f8#64) hl336
  have hd_jn := (split_ptsTo336_head48 (a.futPtr + 0x500#64) hl336).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_sp hd_jn
  sep_rw [Entails.of_eq hs_sp]
  mdp_split_uninit (a.futPtr + 0x4f8#64) [8, 8, 8, 8, 8, 8, 8, 288]
  sym_steps 8; sym_branch hbr_ok
  · exact False.elim (neg1_add1_ne_zero hw0.1 (by simpa using hbr_ok))
  have hmc_len : (bs336.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat := by
    simp [hl336]
  have h288n : (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat = 288 := rfl
  have hmc_aa0 : (spF + 0xaa0#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    rw [h288n]; clear * - hspF_bnd; bv_omega
  have hmc_428 : (spF + 0x428#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    rw [h288n]; clear * - hspF_bnd; bv_omega
  have hmc_530 : (a.futPtr + 0x530#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    rw [h288n]; clear * - hfut_bnd; bv_omega
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win1090Atom 0x1090
    (memcpy_uninit_of_code .full (bs336.drop 48) hmc_sym hmc_code))
  have hcsM1 := ‹CalleeSavedPreserved _ _›
  sym_steps 10
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win1090Atom 0x1090
    (memcpy_uninit_of_code .full (bs336.drop 48) hmc_sym hmc_code))
  have hcsM2 := ‹CalleeSavedPreserved _ _›
  sep_rw [Entails.of_eq hd_jn]
  refine reaches_apply_sub (sepImp_mp_swap
    (ptsToU64 (a.futPtr + 0x4f8#64) .full w0 ∗ ptsTo (a.futPtr + 0x500#64) .full bs336)
    (SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0))
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  dsimp only [MdpPpiEnv]; sym_steps 5; sym_step; sym_bind_regs rCallLr
  have hsimdCL : SimdV10To15Eq rb0 rCallLr :=
    mdp_simd_after_call (mdp_simd_after_call hsimdBob hcsM1) hcsM2
  refine reaches_blr_call (rb := rCallLr) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090).atomAddr b08Win1090Atom.id + 0x20c#64)
    (liftSubSymOk bug08MdpAtom.id b08Win1090Atom 0x1090
      (sdeps.get_local_reg_ok a.identityStorePtr paB saB))
    hspF_al rfl (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [rCallLr, getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
        rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rLr1 hcsLr1 => ?_
  dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_lr⟩
  have hsimdLr1 : SimdV10To15Eq rb0 rLr1 := simdV10To15Eq_step hsimdCL hcsLr1
  rw [regs_eq_of_fields rLr1
    { rLr1 with sp := spF, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
                x19 := a.futPtr, x26 := spF + 0x380#64, x28 := a.cxPtr,
                x29 := spF + 0xc90#64 }
    (hsp := hcsLr1.sp_eq) (h1 := hvt_lr) (h19 := hcsLr1.x19_eq)
    (h26 := hcsLr1.x26_eq) (h28 := hcsLr1.x28_eq) (h29 := hcsLr1.x29_eq)]
  sym_steps 7; sym_bind_regs r994; mdp_exit_to bug08MdpAtom.id ctx 0x0994#64
  sep_rw [Entails.of_eq hs_sp.symm]
  mdp_forget [(a.futPtr + 0x488#64, 8), (spF + 0x3f0#64, 8)]
  refine reaches_forget_at (spF + 0x3f8#64) 336 ?_ (hlen := hl336)
  refine reaches_forget_at (spF + 0xaa0#64) 288 ?_ (hlen := by simp [hl336])
  mdp_merge_uninit (a.futPtr + 0x488#64) [8, 0x20, 65]
  mdp_merge_uninit spF [0x70, 8, 0x10, 8]
  mdp_merge_uninit (spF + 0xd8#64)
    [0x300, 7, 17, 8, 336, 0x28, 32, 0x120, 32, 0x120, 32, 0x130, 64, 0x120, 288, 0x40, 9, 0x77]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [MdpFutAtLocalReg, MdpPpiEnv, MdpSpfAtLocalReg, ptsToU64]
                       sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont rLr1.x0 r994 (paB - mallocPhysCost 16) (saB - mallocSlotsCost 16)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hx29_spF.symm
      (simdV10To15Eq_upd hsimdLr1) (by omega) (by omega))

/-- Stage 2c (`+0x0748 -> +0x0994`): polls `get_identity_key_pair`, drops `idKpFut`, stages
`RecipientParameters`, calls `initialize_bob_session`, copies `bobSd0` to `a.futPtr + 0x4f8`,
and launches `get_local_registration_id`. -/
theorem b08_stage2c_id_bob_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r748 : MachineRegs} {rem pa sa : Nat} {idKpFut wB0 wD0 : BitVec 64}
    {dqCt dqLoc dqRem dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdOwn : DirChanges} {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : MdpArgsValid80 a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa : sops.keyPollPhys + pops.callPhys + mallocPhysCost 16 ≤ pa)
    (hsa : sops.keyPollSlots + pops.callSlots + mallocSlotsCost 16 ≤ sa)
    (hkp : pm.kyberPayload = some kp)
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hid : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hterm : Kyber1024DecapsTerminates kpkSec)
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext none
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hr_sp : r748.sp = rb0.sp - 0xcf0#64) (hr_0 : r748.x0 = idKpFut)
    (hr_1 : r748.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id)
    (hr_19 : r748.x19 = a.futPtr) (hr_20 : r748.x20 = a.pollSretPtr)
    (hr_21 : r748.x21 = a.futPtr + 0x390#64) (hr_24 : r748.x24 = a.futPtr + 0x2c8#64)
    (hr_25 : r748.x25 = a.futPtr + 0x4f2#64) (hr_26 : r748.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hr_27 : r748.x27 = a.futPtr + 0x398#64) (hr_28 : r748.x28 = a.cxPtr)
    (hr_29 : r748.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r748)
    (hcont : ∀ (localRegFut : BitVec 64) (r994 : MachineRegs) (pa' sa' : Nat),
      r994.sp = rb0.sp - 0xcf0#64 → r994.x0 = localRegFut →
      r994.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id → r994.x19 = a.futPtr →
      r994.x20 = a.pollSretPtr → r994.x21 = a.futPtr + 0x390#64 →
      r994.x25 = a.futPtr + 0x4f2#64 → r994.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      r994.x27 = a.futPtr + 0x398#64 → r994.x28 = a.cxPtr → r994.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r994 →
      pa - (sops.keyPollPhys + pops.callPhys + mallocPhysCost 16) ≤ pa' →
      sa - (sops.keyPollSlots + pops.callSlots + mallocSlotsCost 16) ≤ sa' →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0994#64)
        (ctx ∗ regsOwn r994 ∗ StackBelow spF rem ∗
          MdpFutAtLocalReg m.Block pl a ourSpkKp kpkPub kpkSec bobSd0 localRegFut ∗
          BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗ MdpSpfAtLocalReg a spF ∗
          m.Heap pa' sa' ∗ Frame) post)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext none := by trivial)
    (hmlkem : pops.allowMlKem := by trivial) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0748#64)
      (ctx ∗ regsOwn r748 ∗ StackBelow spF rem ∗
        MdpFutAtIdBob m.Block pl a ourSpkKp kpkPub kpkSec idKpFut ∗
        BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ MdpSpfAtPpi a spF wB0 wD0 ∗
        m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  dsimp only [MdpFutAtIdBob, MdpSpfAtPpi]
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_72 : (spF + 0x3f0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hx29_spF : rb0.sp - 0x60#64 = spF + 0xc90#64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  mdp_split_uninit spF [0x70, 8, 0x10, 8]
  mdp_split_uninit (spF + 0xd8#64) [0x300, 7, 17, 72, 0x7c8, 8, 1, 0x77]
  refine reaches_with_fut_vt sdeps.vt_get_id_kp (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win0748Atom 0x0748 0 hmdp hno_ven b08Win0748Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r748
    { r748 with sp := spF, x0 := idKpFut, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
                x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
                x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
                x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hr_sp) (h0 := hr_0) (h1 := hr_1) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21)
    (h24 := hr_24) (h25 := hr_25) (h26 := hr_26) (h27 := hr_27) (h28 := hr_28)
    (h29 := hr_29.trans hx29_spF)]
  sym_steps 3; sym_step; sym_bind_regs rPollI
  have hsimdPI : SimdV10To15Eq rb0 rPollI := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollI) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0748Atom.id 0x0748).atomAddr
      b08Win0748Atom.id + 0x10#64)
    (liftSubAtomOk bug08MdpAtom.id b08Win0748Atom 0x0748
      (sdeps.poll_get_id_kp_ok (spF + 0x3f0#64) idKpFut a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn pa sa))
    hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by dsimp only [rPollI, getIdentityKeyPairPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_72, hv_id, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rI2 hcsI2 => ?_
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paI, saI, hpaI, hsaI⟩
  have hsimdI2 : SimdV10To15Eq rb0 rI2 := simdV10To15Eq_step hsimdPI hcsI2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block idKpFut a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hid]; dsimp only [PollReadyIdentityKeyPairResultOwn]
  sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4, wMid5, w55, a63,
    hsp_id, hfold_ik, hfold_sk⟩ := split_id_kp_sret_1 (spF + 0x3f0#64) (a.futPtr + 0x798#64)
    ourIk ourIdSk
  refine reaches_apply_sub hsp_id (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields rI2
    { rI2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
               x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hcsI2.sp_eq) (h19 := hcsI2.x19_eq) (h20 := hcsI2.x20_eq) (h21 := hcsI2.x21_eq)
    (h24 := hcsI2.x24_eq) (h25 := hcsI2.x25_eq) (h26 := hcsI2.x26_eq) (h27 := hcsI2.x27_eq)
    (h28 := hcsI2.x28_eq) (h29 := hcsI2.x29_eq)]
  mdp_forget_u64s (spF + 0x90#64) [_]; mdp_forget_u64s (spF + 0xa8#64) [_, _, _]
  mdp_forget_u64s (spF + 0xd0#64) [_]
  mdp_split_uninit (spF + 0xa8#64) [8, 16]; mdp_merge_uninit (spF + 0x88#64) [8, 8]
  sym_steps 3; sym_bind_regs rA28; mdp_exit_to bug08MdpAtom.id ctx 0x0a28#64
  refine reaches_materialize_uninit (spF + 0x3d8#64) 7 (by sep_frame; exact Entails.rfl)
    fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_with_fut_vt sdeps.vt_get_id_kp (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win0a28Atom 0x0a28 0 hmdp hno_ven b08Win0a28Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcodeA hvenA => ?_
  have _ := hcodeA; have _ := hvenA b08Win0a28Atom.id 0x74
  sym_steps to 0x58; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdI2)
  mdp_drop_noop pl bug08MdpAtom.id ctx b08Win0a28Atom 0x0a28 rPreD spF rem 0x64#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := idKpFut, x22 := 0#64,
              x23 := wMid1, x24 := a.futPtr + 0x2c8#64,
              x25 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x26 := spF + 0x380#64,
              x27 := wMid4, x28 := a.cxPtr, x29 := spF + 0xc90#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0a28Atom 0x0a28 (hdealloc_ok idKpFut 16 paI saI))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_bind_regs r1090
  have hsimd1090 : SimdV10To15Eq rb0 r1090 := mdp_simd_after_call hsimdD hcsDeF
  mdp_exit_to bug08MdpAtom.id ctx 0x1090#64
  have hp88 := (ptsToU64_pair_eq (spF + 0x88#64) wMid2 (a.futPtr + 0x398#64)).symm
  have hpb0 := (ptsToU64_pair_eq (spF + 0xb0#64) wMid5 (a.futPtr + 0x390#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp88 hpb0; sep_rw [hp88, hpb0]
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, leBytes32_word32_4,
    trunc8_zext64, List.take, List.drop]
  mdp_forget_u64s (a.futPtr + 0x4f8#64) [_, _]
  mdp_forget_u64s (spF + 0x3f8#64) [_, _, _, _, _, _, _]
  mdp_forget [(spF + 0x3f0#64, 8), (spF + 0x430#64, 1)]
  refine reaches_forget_at (spF + 0x431#64) 7 ?_ (hlen := hl7K)
  mdp_merge_uninit (a.futPtr + 0x4f8#64) [16, 0x2d0]
  mdp_split_uninit (a.futPtr + 0x4f8#64) [0x158, 8, 0x130, 8, 8, 0x40]
  mdp_merge_uninit (spF + 0x3f0#64) [8, 56, 1]
  mdp_merge_uninit (spF + 0x431#64) [7, 0x7c8]
  mdp_split_uninit (spF + 0x431#64) [0x13f, 32, 0x120, 32, 0x120, 32, 0x130, 64, 0x120, 64, 0x120]
  refine reaches_apply_sub (reloc_kemKeyPair m.Block kpkPub kpkSec (a.futPtr + 0x3d8#64)
    (a.futPtr + 0x718#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kemBs, hlKem⟩
  refine reaches_apply_sub (reloc_optKeyPair none (a.futPtr + 0x4b0#64)
    (a.futPtr + 0x740#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨opkBs, hlOpk⟩
  refine reaches_apply_sub (pksm_lens_bob m.Block a.ctPtr dqCt pm kp innerAddrs hkp)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug08MdpAtom b08Win1090Atom 0x1090 0 hmdp hno_ven b08Win1090Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun _ _ => ?_
  refine reaches_apply_sub (mdp_dup_sub (CodeAtomLoaded b08Win1090Atom
      (shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090) ∗ ctx))
    (by sep_frame; exact Entails.rfl) ?_
  rw [BitVec.add_zero]
  refine reaches_bind_framed (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl)
    (b08_bob_stage_pre_1090 ctx m a pext rb0 r1090 spF rem dqCt dqLoc dqRem lName rName lDev rDev pm
      ourIk ourIdSk ourSpkKp kemBs opkBs hlKem hlOpk a0 a1 a2 a3 a4 a5 a6 a63 skHead7
      wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 hfold_ik hfold_sk hno_ven ha hspF_al (by omega)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd1090) fun pc1 => ?_
  sym_open_inv as ⟨rSa, hpc1, hSa_sp, hSa_0, hSa_19, hSa_21, hSa_22, hSa_23, hSa_24,
    hSa_26, hSa_28, hSa_29, hsimdSa⟩; rw [hpc1]
  refine reaches_apply_sub (mdp_dup_sub (CodeAtomLoaded b08Win1090Atom
      (shiftAtomPl pl bug08MdpAtom.id b08Win1090Atom.id 0x1090) ∗ ctx))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b08_bob_stage_post_1194 ctx m a rb0 rSa spF lName rName pm ourIk ourIdSk ourSpkKp none
      kpkPub kpkSec kemBs opkBs hlKem hlOpk ha hspF_al hSa_sp hSa_0 hSa_19 hSa_21
      hSa_22 hSa_23 hSa_24 hSa_26 hSa_28 hSa_29 hsimdSa) fun pc2 => ?_
  sym_open_inv as ⟨rBobPre, hpc2, hB_sp, hB_0, hB_1, hB_8, hB_19, hB_26, hB_28, hB_29, hsimdBP⟩
  rw [hpc2]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (b08_bob_exec_121c m a pext sdeps (rb0 := rb0) (rBobPre := rBobPre) (rem := rem)
      (paI := paI) (saI := saI) (kp := kp) (bobSd0 := bobSd0)
      (Frame := CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ Frame)
      hno_ven hmc_sym hmc_code hvt ha hsp0 hf_le hrem (by omega) (by omega) hterm hbob hbobPre
      hmlkem hB_sp hB_0 hB_1 hB_8 hB_19 hB_26 hB_28 hB_29 hsimdBP
      fun localRegFut r994 pa' sa' h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hpa' hsa' =>
        Reaches.mono_pre (by sep_perm)
          (hcont localRegFut r994 pa' sa' h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
            (by omega) (by omega)))

/-! ## 4. Stage 2d: `get_local_registration_id`, `promote_state`, `drop_ppi`, & `pko20` Staging (`+0x0994 -> +0x16b4`) -/

/-- Stage 2e (`+0x1600 -> +0x16b4`): runs `drop_glue<process_prekey_impl>` and packs `pko20`
(`opk = none`, `kpk = some`) at `a.futPtr + 0x258..0x26c`. -/
private theorem b08_stage2e_drop_ppi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (a : MdpArgs) {Frame : SepProp}
    {rb0 r1600 : MachineRegs} {rem : Nat} {d1 kpPreKeyId spkId : BitVec 32}
    {post : BitVec 64 → SepProp}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hdropPpi : ctx ⊢ CodeAtomLoaded bug08DropPpiAtom pl)
    (ha : MdpArgsValid80 a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 ≤ rem)
    (hr_sp : r1600.sp = rb0.sp - 0xcf0#64) (hr_10 : r1600.x10.truncate 32 = 1#32)
    (hr_11 : r1600.x11 = 0xfffffffffffffffe#64) (hr_19 : r1600.x19 = a.futPtr)
    (hr_20 : r1600.x20 = a.pollSretPtr) (hr_22 : r1600.x22.truncate 32 = d1)
    (hr_23 : r1600.x23.truncate 32 = 0#32) (hr_24 : r1600.x24.truncate 32 = kpPreKeyId)
    (hr_25 : r1600.x25 = a.futPtr + 0x4f2#64)
    (hr_26 : r1600.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hr_28 : r1600.x28 = a.cxPtr) (hr_29 : r1600.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r1600)
    (hcont : ∀ (pko20 : List (BitVec 8)) (r16b4 : MachineRegs),
      MdpPko20Match (some (kpPreKeyId, spkId)) none pko20 →
      r16b4.sp = rb0.sp - 0xcf0#64 → r16b4.x19 = a.futPtr →
      r16b4.x25 = a.pollSretPtr → r16b4.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      r16b4.x27 = a.remoteAddrPtr → r16b4.x28 = a.cxPtr →
      r16b4.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r16b4 →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x16b4#64)
        (ctx ∗ regsOwn r16b4 ∗ StackBelow spF rem ∗
          ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 20 ∗ ptsToUninit (a.futPtr + 0x280#64) 24 ∗
          ptsToUninit (a.futPtr + 0x298#64) 20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ MdpSpfAtClone a spF ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x1600#64)
      (ctx ∗ regsOwn r1600 ∗ StackBelow spF rem ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x6f ∗
        ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
        ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
        ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x391#64) 0x161 ∗
        ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
        ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x18 ∗ ptsToUninit (spF + 0xb0#64) 8 ∗
        ptsToUninit (spF + 0xb8#64) 0x18 ∗
        ptsToU64 (spF + 0xd0#64) .full (spkId.zeroExtend 64) ∗
        ptsToUninit (spF + 0xd8#64) 0xba8 ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  mdp_split_uninit (a.futPtr + 0x250#64) [8, 8, 8, 4, 4, 8, 8, 24, 20, 20]
  refine reaches_with_sub bug08MdpAtom b08Win1600Atom 0x1600 0 hmdp hno_ven b08Win1600Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode2 hven2 => ?_
  have _ := hcode2; have _ := hven2 b08Win1600Atom.id 0x4c
  rw [regs_eq_of_fields r1600
    { r1600 with sp := spF, x11 := 0xfffffffffffffffe#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x28 := a.cxPtr,
                 x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h11 := hr_11) (h19 := hr_19) (h20 := hr_20)
    (h25 := hr_25) (h26 := hr_26) (h28 := hr_28) (h29 := hr_29)]
  sym_steps 12
  have hppi_off : (a.futPtr + 0x398#64) + 0x15a#64 = a.futPtr + 0x4f2#64 := by bv_omega
  sep_rw [Entails.of_eq (show ptsTo (a.futPtr + 0x4f2#64) .full [BitVec.truncate 8 1#64] =
    ptsToU8 (a.futPtr + 0x4f2#64) .full 1#8 from rfl)]
  sym_call (liftSubAtomOk bug08MdpAtom.id b08Win1600Atom 0x1600
    (b08_drop_ppi_ok (a.futPtr + 0x398#64) .full 1#8 hdropPpi))
  sym_bind_regs rPpi; have hcsPpi := ‹CalleeSavedPreserved _ _›
  have hsimdPpi : SimdV10To15Eq rb0 rPpi := mdp_simd_after_call hsimd hcsPpi
  have hp0 := pair32_word64_bytes 0#32 d1
  have hp1 := pair32_word64_bytes 1#32 kpPreKeyId
  have h20P : rPpi.x20 = (1#32).zeroExtend 64 ||| (kpPreKeyId.zeroExtend 64 <<< 32) := by
    dsimp only [rPpi]
    exact evalBitfield_bfi_32_32 (hr_10.trans hp1.1.symm)
      (by rw [zero_or_zext64_trunc32, hr_24, hp1.2.1]; exact zext64_trunc32 kpPreKeyId)
  have h24P : rPpi.x24 = (0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) := by
    dsimp only [rPpi]
    exact orr_lo32_hi32 (by rw [zero_or_zext64_trunc32, hr_23, hp0.1]) (hr_22.trans hp0.2.1.symm)
  rw [regs_eq_of_fields rPpi
    { rPpi with x20 := (1#32).zeroExtend 64 ||| (kpPreKeyId.zeroExtend 64 <<< 32),
                x24 := (0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) }
    (h20 := h20P) (h24 := h24P)]
  sym_steps to 0xb4; sym_bind_regs r16b4
  have hsimd16b4 : SimdV10To15Eq rb0 r16b4 := simdV10To15Eq_upd hsimdPpi
  mdp_exit_to bug08MdpAtom.id ctx 0x16b4#64
  have hx23_out : r16b4.x23 = (0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) := by
    dsimp only [r16b4]; exact bfi_pko20_lo8 hr_23 (by bv_omega)
  obtain ⟨hpko_match, hpko_join⟩ := pack_pko20_join (a.futPtr + 0x258#64) d1 kpPreKeyId spkId
    r16b4.x23 hx23_out
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_join
  sep_rw [Entails.of_eq hpko_join]
  mdp_forget [(a.futPtr + 0x250#64, 8), (a.futPtr + 0x26c#64, 4), (a.futPtr + 0x270#64, 8),
    (a.futPtr + 0x278#64, 8), (a.futPtr + 0x330#64, 8), (a.futPtr + 0x388#64, 8),
    (a.futPtr + 0x390#64, 1), (a.futPtr + 0x4f2#64, 1), (spF + 0x90#64, 8), (spF + 0xd0#64, 8)]
  mdp_merge_uninit (a.futPtr + 0x26c#64) [4, 8, 8]
  mdp_merge_uninit (a.futPtr + 0x2c1#64) [0x6f, 8, 0x50, 8, 1, 0x161, 1, 0x2e5]
  mdp_merge_uninit spF [0x90, 8, 0x18]
  mdp_merge_uninit (spF + 0xb8#64) [0x18, 8, 0xba8]
  exact Reaches.mono_pre (by dsimp only [MdpSpfAtClone, ptsToU64]; sep_perm)
    (hcont _ r16b4 hpko_match rfl rfl rfl rfl rfl rfl rfl hsimd16b4)

/-- Stage 2d (`+0x0994 -> +0x16b4`): polls `get_local_registration_id`, updates `bobSd`'s
registration IDs, calls `SessionRecord::promote_state`, frees `KemKeyPairOwn`, runs
`drop_glue<process_prekey_impl>`, and stages `pko20` (`opk = none`, `kpk = some`) at
`a.futPtr + 0x258..0x26c`. -/
theorem b08_stage2d_reg_promote_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r994 : MachineRegs} {rem pa sa : Nat} {dqCt dqIdOwn dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))} {localRegFut : BitVec 64} {localRegId : BitVec 32}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hdropPpi : ctx ⊢ CodeAtomLoaded bug08DropPpiAtom pl)
    (ha : MdpArgsValid80 a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa : sops.pollPhys + pops.callPhys ≤ pa)
    (hsa : sops.pollSlots + pops.callSlots ≤ sa)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = none)
    (hacb : pops.archiveCurrBounded none)
    (hr_sp : r994.sp = rb0.sp - 0xcf0#64) (hr_0 : r994.x0 = localRegFut)
    (hr_1 : r994.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id)
    (hr_19 : r994.x19 = a.futPtr) (hr_20 : r994.x20 = a.pollSretPtr)
    (hr_21 : r994.x21 = a.futPtr + 0x390#64) (hr_25 : r994.x25 = a.futPtr + 0x4f2#64)
    (hr_26 : r994.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hr_27 : r994.x27 = a.futPtr + 0x398#64)
    (hr_28 : r994.x28 = a.cxPtr) (hr_29 : r994.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r994)
    (hcont : ∀ (pko20 : List (BitVec 8)) (r16b4 : MachineRegs) (pa' sa' : Nat),
      let bobSd : ProtoSessionData :=
        { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
      MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) none pko20 →
      r16b4.sp = rb0.sp - 0xcf0#64 → r16b4.x19 = a.futPtr → r16b4.x25 = a.pollSretPtr →
      r16b4.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → r16b4.x27 = a.remoteAddrPtr →
      r16b4.x28 = a.cxPtr → r16b4.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r16b4 →
      pa - (sops.pollPhys + pops.callPhys) ≤ pa' →
      sa - (sops.pollSlots + pops.callSlots) ≤ sa' →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x16b4#64)
        (ctx ∗ regsOwn r16b4 ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
          ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 20 ∗ ptsToUninit (a.futPtr + 0x280#64) 24 ∗
          ptsToUninit (a.futPtr + 0x298#64) 20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗ MdpSpfAtClone a spF ∗
          m.Heap pa' sa' ∗ Frame) post)
    (hprev : pops.promotePrev [] none = [] := by rfl) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0994#64)
      (ctx ∗ regsOwn r994 ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpFutAtLocalReg m.Block pl a ourSpkKp kpkPub kpkSec bobSd0 localRegFut ∗
        BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ MdpSpfAtLocalReg a spF ∗
        m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  dsimp only [MdpFutAtLocalReg, MdpSpfAtLocalReg]
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by have := ha.1.2.2.2.2.1; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  mdp_split_uninit spF [0x70, 8, 0x10, 8]
  mdp_split_uninit (spF + 0xd8#64) [0x318, 48, 296, 0x738]
  refine reaches_with_fut_vt sdeps.vt_get_local_reg (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win0994Atom 0x0994 0 hmdp hno_ven b08Win0994Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r994
    { r994 with sp := spF, x0 := localRegFut, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
                x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
                x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
                x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h0 := hr_0) (h1 := hr_1) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21)
    (h25 := hr_25) (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps 3; sym_step; sym_bind_regs rPollL
  have hsimdPL : SimdV10To15Eq rb0 rPollL := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollL) (cap := rem)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0994Atom.id 0x0994).atomAddr
      b08Win0994Atom.id + 0x10#64)
    (liftSubAtomOk bug08MdpAtom.id b08Win0994Atom 0x0994
      (sdeps.poll_get_local_reg_ok (spF + 0x3f0#64) localRegFut a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn pa sa))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by dsimp only [rPollL, getLocalRegistrationIdPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hv_reg, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rL2 hcsL2 => ?_
  dsimp only [getLocalRegistrationIdPollSpec]; sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdPL hcsL2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block localRegFut a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [hreg]; dsimp only [PollReadyU32ResultOwn]
  sym_open_inv as ⟨tail36, _, htl36⟩
  have h36_sp := split_tail36 ((spF + 0x3f0#64) + 12#64) htl36
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h36_sp; sep_rw [Entails.of_eq h36_sp]
  rw [regs_eq_of_fields rL2
    { rL2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
               x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL2.sp_eq) (h19 := hcsL2.x19_eq) (h20 := hcsL2.x20_eq) (h21 := hcsL2.x21_eq)
    (h25 := hcsL2.x25_eq) (h26 := hcsL2.x26_eq) (h27 := hcsL2.x27_eq)
    (h28 := hcsL2.x28_eq) (h29 := hcsL2.x29_eq)]
  mdp_forget_u64s (spF + 0x90#64) [_]; mdp_forget_u64s (spF + 0xb8#64) [_]
  mdp_merge_uninit (spF + 0x88#64) [8, 8]; mdp_merge_uninit (spF + 0xb0#64) [8, 8]
  sym_steps 3; sym_bind_regs rAc4; mdp_exit_to bug08MdpAtom.id ctx 0x0ac4#64
  refine reaches_with_fut_vt sdeps.vt_get_local_reg (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win0ac4Atom 0x0ac4 0 hmdp hno_ven b08Win0ac4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1; have _ := hven1 b08Win0ac4Atom.id 0x50; have _ := hven1 b08Win0ac4Atom.id 0x84
  have _ := hven1 b08Win0ac4Atom.id 0x90; have _ := hven1 b08Win0ac4Atom.id 0xc4
  have _ := hven1 b08Win0ac4Atom.id 0xdc
  sym_steps to 0x34; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdL2)
  mdp_drop_noop pl bug08MdpAtom.id ctx b08Win0ac4Atom 0x0ac4 rPreD spF rem 0x40#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := localRegFut,
              x23 := localRegId.zeroExtend 64,
              x24 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
              x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64,
              x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq)
    (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ac4Atom 0x0ac4 (hdealloc_ok localRegFut 16 paL saL))
  have hcsDeF := ‹CalleeSavedPreserved _ _›
  have hp88 := (ptsToU64_pair_eq (spF + 0x88#64) (word64OfBytesLE (tail36.drop 4) 0)
    (a.futPtr + 0x398#64)).symm
  have hpb0 := (ptsToU64_pair_eq (spF + 0xb0#64) (word64OfBytesLE (tail36.drop 28) 0)
    (a.futPtr + 0x390#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp88 hpb0; sep_rw [hp88, hpb0]
  mdp_forget [(spF + 0x3f0#64, 8), (spF + 0x3f8#64, 4), (spF + 0x3fc#64, 4)]
  mdp_forget_u64s (spF + 0x400#64) [_, _, _, _]
  mdp_merge_uninit (spF + 0x3f0#64) [8, 4, 4, 32, 296]
  refine reaches_apply_sub (sessionStructure_regIds_lens m.Block (a.futPtr + 0x4f8#64)
    bobSd0 pm.registrationId localRegId) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pksm_pko_none_lens m.Block a.ctPtr dqCt pm kp innerAddrs hkp hopk)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨d1, kpCtPtr, hkp_ne⟩
  have hpPair := pair32_word64_bytes 0#32 d1
  have h78_u64 : ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) =
      ptsToU64 (a.ctPtr + 0x78#64) dqCt ((0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32)) :=
    congrArg (ptsTo (a.ctPtr + 0x78#64) dqCt) hpPair.2.2.symm
  dsimp only [MdpPpiEnv]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq h78_u64]
  sym_steps 12
  let bobSd : ProtoSessionData :=
    { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
  refine reaches_apply_sub (sepImp_mp_swap
    (ptsToU32 (a.futPtr + 0x648#64) .full pm.registrationId ∗
      ptsToU32 (a.futPtr + 0x64c#64) .full localRegId)
    (SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd))
    (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (reloc_sessionStructure m.Block .full bobSd (a.futPtr + 0x4f8#64)
    (spF + 0x3f0#64) (by dsimp only [spF]; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ssBs, hssBs⟩
  have hmc_len : ssBs.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hssBs
  have hmc_dst : (spF + 0x3f0#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_src : (a.futPtr + 0x4f8#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    bv_omega
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ac4Atom 0x0ac4
    (memcpy_uninit_of_code .full ssBs hmc_sym hmc_code))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (spF + 0x3f0#64) .full ssBs)
    (SessionStructureOwn m.Block (spF + 0x3f0#64) .full bobSd)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (a.futPtr + 0x4f8#64) 344 ?_ (hlen := hssBs)
  sym_steps 2
  have hst_pr : pops.callStack ≤ rem := by omega
  have hpa_pr : pops.callPhys ≤ paL := by omega
  have hsa_pr : pops.callSlots ≤ saL := by omega
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ac4Atom 0x0ac4
    (pext.session_record_promote_state_ok (a.futPtr + 0xe0#64) (spF + 0x3f0#64) [] none bobSd paL saL))
  have hcsPr := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
  sym_open_inv as ⟨ekPtr, dkPtr, _, hek_len, hdk_len, _, _, hek_ne, _, _, _, hdk_ne, _⟩
  simp only [hek_len, hdk_len, show ¬(1568 = 0) by decide, show ¬(3168 = 0) by decide,
    ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_at ekPtr 1568 ?_ (hlen := hek_len)
  refine reaches_forget_at dkPtr 3168 ?_ (hlen := hdk_len)
  sym_steps 12
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ac4Atom 0x0ac4 (hdealloc_ok ekPtr 1568 paP saP))
  have hcsDeEk := ‹CalleeSavedPreserved _ _›
  sym_steps 5
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0ac4Atom 0x0ac4 (hdealloc_ok dkPtr 3168 paP saP))
  have hcsDeDk := ‹CalleeSavedPreserved _ _›
  sym_steps 6; sym_bind_regs r1600
  have hsimd1600 : SimdV10To15Eq rb0 r1600 :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
      (mdp_simd_after_call (mdp_simd_after_call hsimdD hcsDeF) hcsMc) hcsPr) hcsDeEk) hcsDeDk
  have h0sh : BitVec.zeroExtend 64 d1 <<< 32 =
      (0#32 : BitVec 32).zeroExtend 64 ||| d1.zeroExtend 64 <<< 32 := by bv_omega
  have hd0 : r1600.x23.truncate 32 = 0#32 := by
    dsimp only [r1600]; rw [zext64_trunc32, h0sh, hpPair.2.2, word32_leBytes32_pair_0]
  have hd1 : r1600.x22.truncate 32 = d1 := by
    dsimp only [r1600]; rw [zext64_trunc32, h0sh, hpPair.2.2, word32_leBytes32_pair_4]
  have hd2 : r1600.x10.truncate 32 = 1#32 := by
    dsimp only [r1600]; simp only [beq_iff_eq, hkp_ne, ↓reduceIte]; decide
  have hd3 : r1600.x24.truncate 32 = kp.preKeyId := by
    dsimp only [r1600]; exact zext64_trunc32 kp.preKeyId
  mdp_exit_to bug08MdpAtom.id ctx 0x1600#64
  sep_rw [Entails.of_eq h78_u64.symm]
  refine reaches_apply_sub (sepImp_mp_swap
    (ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
      ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗
      ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
      ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId)
    (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_keyPair .full ourSpkKp) (a.futPtr + 0x398#64) (by bv_omega)
    (by sep_frame; exact Entails.rfl) ?_
  mdp_forget_u64s (a.futPtr + 0x3f8#64) [_, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x468#64) [_, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x718#64) [_, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x788#64) [_, _]
  mdp_forget_u64s (spF + 0xa8#64) [_, _, _, _, _]
  mdp_forget [(a.futPtr + 0x4f1#64, 1), (a.futPtr + 0x650#64, 8),
    (spF + 0x70#64, 8), (spF + 0x88#64, 8)]
  mdp_split_uninit (spF + 0xa8#64) [8, 8, 0x18]
  mdp_merge_uninit (a.futPtr + 0x2c1#64) [7, 0x68]
  mdp_merge_uninit (a.futPtr + 0x391#64) [7, 64, 0x20, 48, 0x40, 32, 0x69, 1]
  mdp_merge_uninit (a.futPtr + 0x4f3#64) [5, 344, 8, 0xc0, 32, 0x50, 16, 0x40]
  mdp_merge_uninit spF [0x70, 8, 0x10, 8]
  mdp_merge_uninit (spF + 0x98#64) [0x10, 8]
  mdp_merge_uninit (spF + 0xd8#64) [0x318, 344, 0x738]
  rw [hprev]
  exact Reaches.mono_pre
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (b08_stage2e_drop_ppi_ok a
      (rb0 := rb0) (r1600 := r1600) (rem := rem)
      (d1 := d1) (kpPreKeyId := kp.preKeyId) (spkId := pm.signedPreKeyId)
      (Frame := SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paP saP ∗ Frame)
      hno_ven hmdp hdropPpi ha hsp0 hf_le (by omega)
      rfl hd2 rfl rfl rfl hd1 hd0 hd3 rfl rfl rfl rfl hsimd1600
      fun pko20 r16b4 hpko_match hsp' h19' h25' h26' h27' h28' h29' hsimd' =>
        Reaches.mono_pre (by sep_perm)
          (hcont pko20 r16b4 paP saP hpko_match hsp' h19' h25' h26' h27' h28' h29' hsimd'
            (by omega) (by omega)))

end BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey2

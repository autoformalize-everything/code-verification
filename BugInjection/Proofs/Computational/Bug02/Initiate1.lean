/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.Bug02Witness
public import BugInjection.Proofs.Computational.Bug02.Carve
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDrop1 -- proof-setup: allow-public-import
import BugInjection.Proofs.Computational.Bug02.InitiateKit
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Specifications.Curve25519
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# Mutated `libsignal_cli_handshake::initiate` Env & Stages 1–2 (`+0x0000..+0x0b64`) (`Bug02.Initiate1`)

Defines the decoupled callee environment `Bug02InitiateEnv`, the `7392`-byte stack frame predicates
(`Bug02InitiateLocals`, `Bug02WakerSlots`, `Bug02Params758`), the `+0x034c` epilogue, and the
Stages 1–2 happy-path proof (`+0x0000..+0x0b64`) via `Bug02.InitiateKit` carved sub-windows.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.Bug02.Initiate1

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32
  ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists sepExists_intro
  sepExists_elim sepExists_mono sepExists_sepConj_left pure_sepConj_intro_left
  pure_sepConj_elim_left sepImp sepImp_intro sepImp_mp pers_dup ptsTo_append ptsToUninit_add
  bupd_mono
)
open AtomSep.ObjLink (LinkPlacement roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey
)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom cst8_off48Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_f338034f43cf1bed19add95adef97012_1Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustBoxSliceOwn RustVecVecU8Own
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
  OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDraw_fst_length coinsFillSym
  coinsFillUninitSpec coins_fill_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHandshakeDataCtxPart1)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt OptPublicKeyAt
  PreKeyBundleData PreKeyBundleOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  BoxSliceRegsOwn CurveAgreementResultOwn publicKeySerializeSym publicKeyVerifySigSym
  kemCiphertextSerializeSym privateKeyDerivePubBytesSym privateKeyCalculateAgreementSym
  identityKeyIsSameAccountSym sessionStateNewSym sessionStateWithReceiverChainSym
  sessionStateWithSenderChainSym sessionStateSetKyberCtSym sessionRecordPromoteStateSym
  handshakeKeysDeriveSym spqrChainParamsSym rootKeyCreateChainSym
  kyber1024EncapsulateSym x25519StaticSecretDropSym spqrInitialStateSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool publicKeySerializeSpec publicKeyVerifySigSpec kemCiphertextSerializeSpec
  privateKeyDerivePubBytesSpec privateKeyDerivePubBytesSpec_frameX16
  privateKeyDerivePubBytesSpec_frameX30 privateKeyCalculateAgreementSpec
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
  identityKeyIsSameAccountSpec identityKeyIsSameAccountSpec_frameX16
  identityKeyIsSameAccountSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateNewSpec sessionStateWithReceiverChainSpec sessionStateWithSenderChainSpec
  setKyberCiphertextSpec sessionRecordPromoteStateSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  handshakeKeysDeriveSpec spqrChainParamsSpec rootKeyCreateChainSpec
  kyber1024EncapsulateSpec x25519Drop32CallSpec x25519Drop32CallSpec_frameX16
  x25519Drop32CallSpec_frameX30 spqrInitialStateSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom isTrustedIdentityFutVtAtom loadSessionFutVtAtom
  getIdentityKeyPairFutVtAtom isTrustedIdentitySym loadSessionSym getIdentityKeyPairSym
  getLocalRegistrationIdSym saveIdentitySym storeSessionSym DynFutureVtableLoaded
  StoresTraitVtablesLoaded DirValidRead dirGetOpt identitiesDirBytes sessionsDirBytes
  idKeyPairFileBytes evalLoadSession evalPeerIdentity evalGetIdentityKeyPair
  LoadSessionPollResultOwn PollReadyBoolResultOwn PollReadyIdentityKeyPairResultOwn
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  boxed24AddrTraitSpec isTrustedIdentitySpec isTrustedIdentityPollSpec
  loadSessionSpec loadSessionPollSpec getIdentityKeyPairSpec getIdentityKeyPairPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  kemPublicKeySerializeSpec kemPublicKeySerializeSpec_frameX16 kemPublicKeySerializeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 pure_eq_emp ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 reaches_materialize_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_boxed24 reaches_forget_boxed32Trust
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 coinsFillUninitDropSpec coinsFillUninitDropSpec_frameX16
  coinsFillUninitDropSpec_frameX30 reaches_forget_boxed16Self
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract cliAddressOwn_as_ref
  preKeyBundleOwn_as_ik word64_truncate8_cons sepImp_mp_swap publicKeyAt_as_wwq
  split_ptsTo_word64_dq split_ptsTo_40_5x64 split_ptsTo_48_6x64 rustVecU8Own_as_slice
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  drop_min_length_eq clampScalarBytes_split32
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (mk_lens sub_step le_sub_of_le)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_ne)
open BugInjection.Proofs.Computational.Bug02.Carve (bug02InitiateAtom)
open BugInjection.Proofs.Computational.Bug02.InitiateKit

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  kemPublicKeySerializeSpec_frameX16 kemPublicKeySerializeSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16
  readSlice_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  readSlice_leBytes64_pair_8 truncate8_zeroExtend64

@[local simp] private theorem readSlice_7_0_4 (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    AtomSep.Pure.readSlice [b0, b1, b2, b3, b4, b5, b6] 0 4 = [b0, b1, b2, b3] := rfl
@[local simp] private theorem writeSlice_7_0 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) :
    AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 0 [b0, b1, b2, b3] =
      [b0, b1, b2, b3, u4, u5, u6] := rfl
@[local simp] private theorem writeSlice_7_3 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) :
    AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 3 [b0, b1, b2, b3] =
      [u0, u1, u2, b0, b1, b2, b3] := rfl
@[local simp] private theorem leBytes32_word32_4 (x0 x1 x2 x3 : BitVec 8) :
    leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0) = [x0, x1, x2, x3] :=
  AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [x0, x1, x2, x3]) (off := 0) (by simp)

/-! ## 1. Decoupled Callee Environment (`Bug02InitiateEnv`) & Context Extractors -/

/-- Minimal callee environment required by `Bug02`'s mutated `libsignal_cli_handshake::initiate`.
Deliberately excludes `set_unacknowledged_{pre_key_message,kyber_pre_key_id}` (dead-code
stripped in `Bug02`) and monolithic `CliHrmLoadedCtx`. -/
structure Bug02InitiateEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (abortPre : SepProp) : Prop where
  hpl : CliHrmPlacement pl
  hcode : ctx ⊢ CodeAtomLoaded bug02InitiateAtom pl
  hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl
  hcoins : ctx ⊢ CoinsCodeCtx pl
  hhsData1 : ctx ⊢ CliHandshakeDataCtxPart1 pl
  hvtStores : ctx ⊢ StoresTraitVtablesLoaded pl
  hmaxLogOff : ctx ⊢ MaxLogOffCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre
  hkemPubSer : ∀ rawPtr dq rawBs pa sa,
    AbiCallOk onExit
      (pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId)
      ctx (kemPublicKeySerializeSpec m rawPtr dq rawBs pa sa)
  hdropSs : ∀ selfPtr sd pa sa,
    AbiCallOk onExit
      (pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId)
      ctx (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
  hcst8Addr :
    pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst8_off48AtomId =
      pl.atomAddr cst8_off48Atom.id
  archiveCurrBounded_none : pops.archiveCurrBounded none
  encaps_len : ∀ pk c, pk.length = 1568 → c.length = 32 →
    (pops.kyberEncaps pk c).1.length = 1568 ∧ (pops.kyberEncaps pk c).2.length = 32
  public_key_serialize_ok : ∀ pkPtr dq pk pa sa,
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (publicKeySerializeSpec m pkPtr dq pk pa sa)
  public_key_verify_sig_ok : ∀ pkPtr msgPtr sigPtr dqPk dqM dqS pk msgBs sigBs pa sa,
    AbiCallOk onExit (pl.symAddr publicKeyVerifySigSym) ctx
      (publicKeyVerifySigSpec pops.sigVerify m.Heap pkPtr msgPtr sigPtr dqPk dqM dqS
        pk msgBs sigBs pa sa pops.callStack)
  private_key_derive_pub_ok : ∀ sretPtr skPtr dq skBs,
    AbiCallOk onExit (pl.symAddr privateKeyDerivePubBytesSym) ctx
      (privateKeyDerivePubBytesSpec sretPtr skPtr dq skBs pops.callStack)
  x25519_static_drop_ok : ∀ ptr bs,
    AbiCallOk onExit (pl.symAddr x25519StaticSecretDropSym) ctx
      (x25519Drop32CallSpec pops.callStack ptr bs)
  identity_key_same_account_ok : ∀ ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb
      ikA nmA devA ikB nmB devB,
    AbiCallOk onExit (pl.symAddr identityKeyIsSameAccountSym) ctx
      (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb
        ikA nmA devA ikB nmB devB)
  private_key_calc_agr_ok : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
    AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
      (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa)
  kyber_encaps_ok : ∀ sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs,
    AbiCallOk onExit (pl.symAddr kyber1024EncapsulateSym) ctx
      (kyber1024EncapsulateSpec pops.kyberEncaps sretPtr pkPtr coinsPtr dqPk dqC
        pkBs coinsBs pops.callStack)
  kem_ct_serialize_ok : ∀ selfPtr dq ct pa sa,
    AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx
      (kemCiphertextSerializeSpec m selfPtr dq ct pa sa)
  handshake_keys_derive_ok : ∀ sretPtr secPtr dq secBs pa sa,
    AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) ctx
      (handshakeKeysDeriveSpec pops.deriveKeys m.Heap sretPtr secPtr dq secBs pa sa pops.callStack)
  root_key_create_chain_ok : ∀ sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa,
    AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) ctx
      (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval sretPtr rkPtr tRkPtr oPrivPtr
        dqRk dqT dqP rk tRk oPriv pa sa pops.callPhys pops.callSlots pops.callStack)
  spqr_chain_params_ok : ∀ selfConn,
    AbiCallOk onExit (pl.symAddr spqrChainParamsSym) ctx (spqrChainParamsSpec selfConn)
  spqr_initial_state_ok : ∀ paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa,
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (spqrInitialStateSpec F K m.Heap m.Block paramsPtr authKeyPtr sretPtr dqP dqK params
        ePre ePre pa sa pops.callPhys pops.callSlots pops.callStack)
  session_state_new_ok : ∀ sretPtr oIk tIk rk bk pq dqO dqT dqR dqB ver ourIk theirIk
      rkBs baseKey pqSt pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateNewSym) ctx
      (sessionStateNewSpec m.Heap m.Block sretPtr oIk tIk rk bk pq dqO dqT dqR dqB
        ver ourIk theirIk rkBs baseKey pqSt pa sa pops.callPhys pops.callSlots pops.callStack)
  session_state_with_recv_ok : ∀ sretPtr selfPtr ekPtr ckPtr dqEk dqCk sd ek ck pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateWithReceiverChainSym) ctx
      (sessionStateWithReceiverChainSpec m.Heap m.Block sretPtr selfPtr ekPtr ckPtr dqEk dqCk
        sd ek ck pa sa pops.callPhys pops.callSlots pops.callStack)
  session_state_with_send_ok : ∀ sretPtr selfPtr kpPtr ckPtr dqKp dqCk sd kp ck pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateWithSenderChainSym) ctx
      (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr selfPtr kpPtr ckPtr dqKp dqCk
        sd kp ck pa sa pops.callPhys pops.callSlots pops.callStack)
  session_state_set_kyber_ct_ok : ∀ selfPtr sd ct pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateSetKyberCtSym) ctx
      (setKyberCiphertextSpec m.Heap m.Block selfPtr sd ct pa sa m.freeStackNeed)
  session_record_promote_state_ok : ∀ recPtr srcPtr prev curr newSd pa sa,
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteStateSym) ctx
      (sessionRecordPromoteStateSpec m.Heap m.Block pops.promotePrev pops.archiveCurrBounded
        recPtr srcPtr prev curr newSd pa sa pops.callPhys pops.callSlots pops.callStack)

section Helpers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}

local macro "vt_id_proof " e:ident : tactic =>
  `(tactic| exact Entails.trans ($e).hvtStores (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel)))

local macro "vt_sess_proof " e:ident : tactic =>
  `(tactic| exact Entails.trans ($e).hvtStores (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel)))

private theorem bug02_vt_is_trusted_id (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym) := by
  vt_id_proof env

private theorem bug02_vt_load_session (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym) := by
  vt_sess_proof env

private theorem bug02_vt_get_id_kp (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr getIdentityKeyPairSym) := by
  vt_id_proof env

theorem bug02_vt_get_reg_id (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr getLocalRegistrationIdSym) := by
  vt_id_proof env

theorem bug02_vt_save_id (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded (pl.symAddr saveIdentitySym) := by
  vt_id_proof env

theorem bug02_vt_store_session (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym) := by
  vt_sess_proof env

theorem bug02_cst8_off48_u64 (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    ctx ⊢ ptsToU64 (pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst8_off48AtomId)
      .discarded 0x0000000100000000#64 := by
  rw [env.hcst8Addr]
  have hro : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl :=
    Entails.trans env.hhsData1 (by unfold CliHandshakeDataCtxPart1; sep_cancel)
  have heq : cst8_off48Atom.bytes = leBytes64 0x0000000100000000#64 := by decide
  dsimp only [ptsToU64]; rw [← heq]
  exact Entails.trans hro (roDataAtomLoaded_noRelocs rfl (by decide))

theorem bug02_memcpy_uninit_ok (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx env.hmemcpy (memcpy_uninit_sym_ok dq srcBs env.hpl.sym_memcpy)

theorem bug02_dealloc_ok (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (ptr : BitVec 64) (req pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  dealloc_no_refund_in_rt_ctx m ptr req pa sa env.hpl.runtime env.hrt env.hm

theorem bug02_coins_fill_uninit_drop_ok (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coinsFillUninitDropSpec pl dqTape dstPtr nextPtr len tape) := by
  have hraw := AbiCallOk.mono_ctx env.hcoins
    (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape env.hpl.coins Entails.rfl)
  intro rb cap hsp hcap
  exact Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [coinsFillUninitSpec, coinsFillUninitDropSpec]; sep_cancel)))))
    (hraw rb cap hsp hcap)

theorem bug02_rust_no_alloc_shim_ok (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) :
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
      rustNoAllocShimSpec :=
  rust_no_alloc_shim_in_runtime_ctx env.hpl.runtime env.hrt

theorem bug02_rust_alloc_ok (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed) :=
  rust_alloc_in_runtime_ctx m pa sa env.hpl.runtime env.hrt env.hm

end Helpers

/-! ## 2. Frame Predicates (`Locals`, `WakerSlots`, `Params758`) & `+0x034c` Epilogue -/

/-- Immutable `152 = 0x98`-byte saved argument block at `spF + 0x80 .. spF + 0x118`. -/
@[expose] def Bug02InitiateLocals (pl : LinkPlacement) (spF : BitVec 64)
    (remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) : SepProp :=
  ptsToU64 (spF + 0x80#64) .full 0#64 ∗ ptsToU32 (spF + 0x88#64) .full 0#32 ∗
  ptsToUninit (spF + 0x8c#64) 4 ∗
  ptsTo (spF + 0x90#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
  ptsTo (spF + 0xa0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
  ptsTo (spF + 0xb0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
  ptsTo (spF + 0xc0#64) .full (leBytes64 bundlePtr ++ leBytes64 (spF + 0x1c6f#64)) ∗
  ptsTo (spF + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
  ptsTo (spF + 0xe0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
  ptsTo (spF + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
  ptsTo (spF + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 (spF + 0x1c6f#64)) ∗
  ptsToU64 (spF + 0x110#64) .full (bundlePtr + 0x78#64)

/-- Immutable `24`-byte `Waker` / `Context` block at `spF + 0x5c8 .. spF + 0x5e0`. -/
@[expose] def Bug02WakerSlots (pl : LinkPlacement) (spF : BitVec 64) : SepProp :=
  let wvt := pl.atomAddr
    CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId
  ptsToU64 (spF + 0x5c8#64) .full wvt ∗ ptsToU64 (spF + 0x5d0#64) .full wvt ∗
  ptsToU64 (spF + 0x5d8#64) .full 0#64

/-- Staged `InitiatorParameters` + `baseKp` + `preKeyId` + `1568`-byte `kpkClone` ownership
across `spF + 0x288 .. spF + 0x5c8` (`0x340 = 832` B) in `Bug02`'s `7392`-byte frame. -/
@[expose] def Bug02Params758 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfSession : Bool) : SepProp :=
  ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
  KeyPairAt (spF + 0x288#64) .full baseKp ∗ ptsToUninit (spF + 0x2c8#64) 0x28 ∗
  OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x2f8#64) 0x40 ∗
  IdentityKeyPairAt (spF + 0x338#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x378#64) .full baseKp ∗
  IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
  PublicKeyAt (spF + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
  PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
  ptsToU64 (spF + 0x418#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x420#64) .full 1568#64 ∗
  OptPublicKeyAt (spF + 0x428#64) .full bundle.preKeyPublic ∗
  ptsToU8 (spF + 0x449#64) .full (if selfSession then 1#8 else 0#8) ∗
  ptsToUninit (spF + 0x44a#64) 0x17e ∗
  ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568

/-- Epilogue `+0x034c..+0x0378` of `Bug02` mutated `initiate`: stores `48` B at `sretPtr`,
tears down the `7392`-byte stack frame, restores `x19..x30`, and returns. -/
theorem bug02_initiate_epilogue_34c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat}
    {sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64} {Frame Out : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug02InitiateAtom pl)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (_hsret_al : sretPtr.toNat % 8 = 0) (_hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr)
    (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗
        ptsTo (sretPtr + 8#64) .full
          (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++
           leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x34c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x118#64) 0x4b0 ∗ Bug02WakerSlots pl spF ∗
        ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c80#64) rb0 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp7296_al : (spF + 7296#64).toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_back : (rb0.sp - 7392#64) + 7392#64 = rb0.sp := by bv_omega
  b02_enter b02WinEpi, 0x34c, 0x0, hcode, hven, b02WinEpi_ok
  dsimp only [Bug02InitiateLocals, Bug02WakerSlots, SavedRegs96]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  b02_split_uninit sretPtr, 48, [16, 16, 16]
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  sym_steps to 0x2c
  sep_rw [Entails.of_eq (ptsToU64_pair_eq sretPtr rb.x26 rb.x27).symm]
  have h40 :
      (ptsToU64 (sretPtr + 8#64) .full rb.x27 ∗
       ptsTo (sretPtr + 16#64) .full (leBytes64 rb.x25 ++ leBytes64 rb.x28) ∗
       ptsTo (sretPtr + 32#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x21)) =
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++
         leBytes64 rb.x24 ++ leBytes64 rb.x21) := by
    have h2 := ptsTo_append_len (sretPtr + 16#64) (leBytes64 rb.x25 ++ leBytes64 rb.x28)
      (leBytes64 rb.x24 ++ leBytes64 rb.x21) 16 rfl (by simp)
    have h1 := ptsTo_append_len (sretPtr + 8#64) (leBytes64 rb.x27)
      ((leBytes64 rb.x25 ++ leBytes64 rb.x28) ++ (leBytes64 rb.x24 ++ leBytes64 rb.x21)) 8 rfl (by simp)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    dsimp only [ptsToU64]; rw [h2, h1]; simp only [List.append_assoc]
  sep_rw [Entails.of_eq h40]
  b02_forget [bupd_u64 (spF + 0x80#64), bupd_u32 (spF + 0x88#64),
    bupd_raw (spF + 0x90#64), bupd_raw (spF + 0xa0#64), bupd_raw (spF + 0xb0#64),
    bupd_raw (spF + 0xc0#64), bupd_raw (spF + 0xd0#64), bupd_raw (spF + 0xe0#64),
    bupd_raw (spF + 0xf0#64), bupd_raw (spF + 0x100#64), bupd_u64 (spF + 0x110#64),
    bupd_u64 (spF + 0x5c8#64), bupd_u64 (spF + 0x5d0#64), bupd_u64 (spF + 0x5d8#64),
    bupd_raw (spF + 0x1c80#64), bupd_raw (spF + 0x1c90#64), bupd_raw (spF + 0x1ca0#64),
    bupd_raw (spF + 0x1cb0#64), bupd_raw (spF + 0x1cc0#64), bupd_raw (spF + 0x1cd0#64)]
  b02_merge_uninit spF, 7392,
    [0x80, 8, 4, 4, 16, 16, 16, 16, 16, 16, 16, 16, 8, 0x4b0, 8, 8, 8, 0x16a0, 16, 16, 16, 16, 16, 16]
  dsimp only [spF]; sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd
  sym_ret; rw [hsp_back]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono_right _ hwand); sep_cancel

/-! ## 3. Private Lenses & Layout Helpers -/

section Private

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}

private theorem getD_of_drop_cons {bs rest : List (BitVec 8)} {k : Nat} {b d : BitVec 8}
    (h : bs.drop k = b :: rest) : bs.getD k d = b := by
  rw [List.getD_eq_getElem?_getD, show bs[k]? = (bs.drop k)[0]? by simp [List.getElem?_drop], h]; rfl

private theorem fold_pk_qpair (p : BitVec 64) (pk : PublicKey) (hb : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p .full (leBytes128 (word128OfBytesLE pk.bytes.toList 0) ++
      leBytes128 (word128OfBytesLE (pk.bytes.toList.drop 16) 0)) ⊢ PublicKeyAt p .full pk := by
  dsimp only [PublicKeyAt]
  rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ (by simp), pure_eq_emp hb, emp_sepConj]; exact Entails.rfl

private theorem fold_kp_qpair (p : BitVec 64) (pk : PublicKey) (sk : PrivateKey)
    (hb : p.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE pk.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (pk.bytes.toList.drop 16) 0)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE sk.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (sk.bytes.toList.drop 16) 0))) ⊢ KeyPairAt p .full ⟨pk, sk⟩ := by
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
  rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ (by simp),
      ← ptsToU128_pair_eq, ← split32_qpair _ .full _ (by simp),
      pure_eq_emp hb, pure_eq_emp (by omega), pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj]; exact Entails.rfl

private theorem fold_opk_none (p : BitVec 64) (dq : Dfrac) {pad : List (BitVec 8)}
    (hb : p.toNat + 33 ≤ 2 ^ 64) (hl : pad.length = 32) :
    (ptsToU8 p dq 0#8 ∗ ptsTo (p + 1#64) dq pad) ⊢ OptPublicKeyAt p dq none := by
  dsimp only [OptPublicKeyAt]
  exact Entails.trans (pure_sepConj_intro_left (And.intro hb hl) Entails.rfl)
    (sepExists_intro (fun tail32 =>
      ⌜p.toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗ ptsToU8 p dq 0#8 ∗ ptsTo (p + 1#64) dq tail32) pad)

private theorem optPreKeyIdAt_reloc_u64 (src dst : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32))
    (hdst : dst.toNat + 8 ≤ 2 ^ 64) :
    OptPreKeyIdAt src dq opt ⊢ ∃ₛ w : BitVec 64,
      ptsToU64 src dq w ∗ (ptsToU64 src dq w -∗ OptPreKeyIdAt src dq opt) ∗
      (ptsToU64 dst .full w -∗ OptPreKeyIdAt dst .full opt) := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]; refine sepExists_elim fun t4 => pure_sepConj_elim_left fun ⟨hs, hl4⟩ => ?_
    let bs8 := leBytes32 0#32 ++ t4
    have hjoin : ∀ (p : BitVec 64) (d : Dfrac),
        (ptsToU32 p d 0#32 ∗ ptsTo (p + 4#64) d t4) = ptsToU64 p d (word64OfBytesLE bs8 0) := fun p d => by
      have ha := (ptsTo_append (addr := p) (dq := d) (bs1 := leBytes32 0#32) (bs2 := t4) (by simp [hl4])).symm
      rw [show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl] at ha
      dsimp only [ptsToU32]; rw [ha, split_ptsTo_word64_dq p d (n := 0) (by simp [hl4]),
        List.eq_nil_of_length_eq_zero (by simp [bs8, hl4] : (bs8.drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
    rw [hjoin src dq]; refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs8 0))
    conv_lhs => rw [← sepConj_emp (ptsToU64 src dq _), ← sepConj_emp (ptsToU64 src dq _ ∗ emp)]
    rw [sepConj_assoc]; refine sepConj_mono_right _ (sepConj_mono (sepImp_intro ?_) (sepImp_intro ?_))
    · rw [emp_sepConj, ← hjoin src dq]
      exact Entails.trans (by rw [pure_eq_emp ⟨hs, hl4⟩, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ t4)
    · rw [emp_sepConj, ← hjoin dst .full]
      exact Entails.trans (by rw [pure_eq_emp ⟨hdst, hl4⟩, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ t4)
  | some id =>
    dsimp only [OptPreKeyIdAt]; refine pure_sepConj_elim_left fun hs => ?_
    let bs8 := leBytes32 1#32 ++ leBytes32 id
    have hjoin : ∀ (p : BitVec 64) (d : Dfrac),
        (ptsToU32 p d 1#32 ∗ ptsToU32 (p + 4#64) d id) = ptsToU64 p d (word64OfBytesLE bs8 0) := fun p d => by
      have ha := (ptsTo_append (addr := p) (dq := d) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)).symm
      rw [show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl] at ha
      dsimp only [ptsToU32]; rw [ha, split_ptsTo_word64_dq p d (n := 0) rfl,
        List.eq_nil_of_length_eq_zero (rfl : (bs8.drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
    rw [hjoin src dq]; refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs8 0))
    conv_lhs => rw [← sepConj_emp (ptsToU64 src dq _), ← sepConj_emp (ptsToU64 src dq _ ∗ emp)]
    rw [sepConj_assoc]; refine sepConj_mono_right _ (sepConj_mono (sepImp_intro ?_) (sepImp_intro ?_))
    · rw [emp_sepConj, ← hjoin src dq, pure_eq_emp hs, emp_sepConj]; exact Entails.rfl
    · rw [emp_sepConj, ← hjoin dst .full, pure_eq_emp hdst, emp_sepConj]; exact Entails.rfl

local macro "b02_bundle_lens_proof" : tactic =>
  `(tactic| (
    unfold PreKeyBundleOwn
    refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 =>
      pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ p1)
    refine Entails.trans ?_ (sepExists_intro _ p2)
    refine Entails.trans ?_ (sepExists_intro _ p3)
    rw [pure_eq_emp hp, emp_sepConj]; sep_perm))

private theorem preKeyBundle_verify_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (RustVecU8Own block ptr dq b.signedPreKeySig ∗ PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗
        RustVecU8Own block (ptr + 0x40#64) dq b.kyberPreKeySig ∗
        RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗
        IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) ∗
      ((RustVecU8Own block ptr dq b.signedPreKeySig ∗ PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗
        RustVecU8Own block (ptr + 0x40#64) dq b.kyberPreKeySig ∗
        RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗
        IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) -∗ PreKeyBundleOwn block ptr dq b) := by
  b02_bundle_lens_proof

private theorem preKeyBundle_spk_preKeyId (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗ OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) ∗
      ((PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗ OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) -∗
        PreKeyBundleOwn block ptr dq b) := by
  b02_bundle_lens_proof

private theorem preKeyBundle_ik_kpk (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗
        IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) ∗
      ((RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗
        IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) -∗ PreKeyBundleOwn block ptr dq b) := by
  b02_bundle_lens_proof

private theorem preKeyBundle_opk (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic ∗
      (OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic -∗ PreKeyBundleOwn block ptr dq b) := by
  b02_bundle_lens_proof

private theorem rustBoxSlice_1568_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hlen : bs.length = 1568) :
    RustBoxSliceOwn block ptr dq bs ⊢ ∃ₛ bufPtr : BitVec 64,
      ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗
      ((ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs) -∗
        RustBoxSliceOwn block ptr dq bs) := by
  unfold RustBoxSliceOwn
  refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hp16, _, hne, hbnd⟩ => ?_
  simp only [hlen, show (1568 = 0) = False by decide, ↓reduceIte] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]
  let Extra := if dq = .full then block bufPtr 1568 else emp
  refine Entails.trans
    (by dsimp only [Extra]; sep_perm :
      _ ⊢ ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗ Extra)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hp16, by decide, hne, hbnd⟩, emp_sepConj]; dsimp only [Extra]; sep_perm

private theorem repack_48_32_16 {bs32 bs16 : List (BitVec 8)}
    (h32 : bs32.length = 32) (h16 : bs16.length = 16) :
    let bs48 := bs32 ++ bs16
    (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ++
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) = bs32 ∧
    leBytes64 (word64OfBytesLE (bs48.drop 32) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 40) 0) = bs16 := by
  intro bs48
  have w0 : leBytes64 (word64OfBytesLE bs48 0) = bs32.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.take_append_of_le_length (by omega)]
  have w1 : leBytes64 (word64OfBytesLE (bs48.drop 8) 0) = (bs32.drop 8).take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32])]
  have w2 : leBytes64 (word64OfBytesLE (bs48.drop 16) 0) = (bs32.drop 16).take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32])]
  have w3 : leBytes64 (word64OfBytesLE (bs48.drop 24) 0) = bs32.drop 24 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32]),
      List.take_of_length_le (by simp [h32])]
  have hdrop32 : bs48.drop 32 = bs16 := by simp [bs48, h32]
  have w4 : leBytes64 (word64OfBytesLE (bs48.drop 32) 0) = bs16.take 8 := by
    rw [hdrop32, AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have w5 : leBytes64 (word64OfBytesLE (bs48.drop 40) 0) = bs16.drop 8 := by
    rw [show bs48.drop 40 = bs16.drop 8 by rw [show (40 : Nat) = 32 + 8 from rfl, ← List.drop_drop, hdrop32],
      AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [h16]), List.drop_zero, List.take_of_length_le (by simp [h16])]
  refine ⟨?_, by rw [w4, w5, List.take_append_drop]⟩; rw [w0, w1, w2, w3]
  have t2 : (bs32.drop 16).take 8 ++ bs32.drop 24 = bs32.drop 16 := by
    simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 16)
  have t1 : (bs32.drop 8).take 8 ++ bs32.drop 16 = bs32.drop 8 := by
    simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 8)
  rw [t2, List.append_assoc, t1, List.take_append_drop]

private theorem split_idKp_poll_some (sret dst : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (hdst : dst.toNat + 64 ≤ 2 ^ 64) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : BitVec 8, ∃ ikTail25 skHead7 mid16 : List (BitVec 8),
      ∃ w55 : BitVec 64, ∃ a63 : BitVec 8,
      ikTail25.length = 25 ∧ skHead7.length = 7 ∧ mid16.length = 16 ∧
      ((ptsToU8 sret .full 0#8 ∗ IdentityKeyPairAt (sret + 1#64) .full ourIk ourIdSk) ⊢
        ptsTo sret .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗
        ptsTo (sret + 8#64) .full ((ikTail25 ++ skHead7) ++ mid16) ∗
        ptsToU64 (sret + 0x38#64) .full w55 ∗ ptsToU8 (sret + 0x40#64) .full a63) ∧
      ((ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsTo (dst + 7#64) .full (ikTail25 ++ skHead7)) ⊢
        PublicKeyAt dst .full ourIk.publicKey ∗ ptsTo (dst + 32#64) .full skHead7) ∧
      ((ptsTo (dst + 32#64) .full skHead7 ∗ ptsTo (dst + 39#64) .full mid16 ∗
        ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ⊢
        PrivateKeyAt (dst + 32#64) .full ourIdSk) := by
  have hik32 : ourIk.publicKey.bytes.toList.length = 32 := ourIk.publicKey.bytes.2
  have hsk32 : ourIdSk.bytes.toList.length = 32 := ourIdSk.bytes.2
  rcases h_ik : ourIk.publicKey.bytes.toList with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, ikTail25⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; rw [h_ik] at hik32; simp at hik32; done)
  have hl25 : ikTail25.length = 25 := by rw [h_ik] at hik32; simp at hik32; omega
  let skBs := ourIdSk.bytes.toList
  let skHead7 := skBs.take 7; let mid16 := (skBs.drop 7).take 16
  let w55 := word64OfBytesLE (skBs.drop 23) 0; let a63 := skBs.getD 31 0#8
  have hl7 : skHead7.length = 7 := by simp [skHead7, skBs, hsk32]
  have hl16 : mid16.length = 16 := by simp [mid16, skBs, hsk32]
  have hw55 : leBytes64 w55 = (skBs.drop 23).take 8 := by
    simpa only [List.drop_zero] using
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := skBs.drop 23) (off := 0) (by simp [skBs, hsk32])
  have ha63 : [a63] = skBs.drop 31 := by
    rcases h31 : skBs.drop 31 with _ | ⟨b31, rest⟩
    · exfalso; simpa [skBs, hsk32] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [skBs, hsk32] using congrArg List.length h31
    dsimp only [a63]; rw [getD_of_drop_cons h31, hr0]
  have hsk_eq : skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63] = skBs := by
    rw [hw55, ha63]
    have t3 : (skBs.drop 23).take 8 ++ skBs.drop 31 = skBs.drop 23 := by
      simpa [List.drop_drop] using List.take_append_drop 8 (skBs.drop 23)
    have t2 : mid16 ++ skBs.drop 23 = skBs.drop 7 := by
      simpa [mid16, List.drop_drop] using List.take_append_drop 16 (skBs.drop 7)
    simp only [List.append_assoc, t3, t2, skHead7, List.take_append_drop]
  refine ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16, ?_, ?_, ?_⟩
  · dsimp only [IdentityKeyPairAt, IdentityKeyAt, KeyPairAt, PublicKeyAt, PrivateKeyAt]
    refine Entails.trans
      (by sep_perm : _ ⊢ ⌜(sret + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ (⌜(sret + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
        (⌜((sret + 1#64) + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToU8 sret .full 0#8 ∗
          ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗
          ptsTo ((sret + 1#64) + 32#64) .full ourIdSk.bytes.toList))))
      (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_)
    change (ptsTo sret .full [0#8] ∗ ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo ((sret + 1#64) + 32#64) .full skBs) ⊢ _
    rw [h_ik, show (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: ikTail25) =
      [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25 from rfl, ← hsk_eq]
    have j1 := ptsTo_append_len (sret + 1#64) ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25)
      (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63]) 32 (by simp [hl25]) (by simp [hl7, hl16])
    have j0 := ptsTo_append_len sret [0#8]
      (([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63]))
      1 rfl (by simp [hl25, hl7, hl16])
    have s1 := (ptsTo_append_len sret [0#8, a0, a1, a2, a3, a4, a5, a6]
      (((ikTail25 ++ skHead7) ++ mid16) ++ (leBytes64 w55 ++ [a63])) 8 rfl (by simp [hl25, hl7, hl16])).symm
    have s2 := (ptsTo_append_len (sret + 8#64) ((ikTail25 ++ skHead7) ++ mid16)
      (leBytes64 w55 ++ [a63]) 48 (by simp [hl25, hl7, hl16]) (by simp)).symm
    have s3 := (ptsTo_append_len (sret + 0x38#64) (leBytes64 w55) [a63] 8 rfl (by simp)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at s2 s3
    dsimp only [ptsToU64, ptsToU8]
    rw [j1, j0, show [0#8] ++ (([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) ++
        (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) =
        [0#8, a0, a1, a2, a3, a4, a5, a6] ++ (((ikTail25 ++ skHead7) ++ mid16) ++
        (leBytes64 w55 ++ [a63])) by simp [List.append_assoc], s1, s2, s3]; sep_perm
  · dsimp only [PublicKeyAt]; rw [pure_eq_emp (by omega : dst.toNat + 32 ≤ 2 ^ 64), emp_sepConj, h_ik]
    have j := ptsTo_append_len dst [a0, a1, a2, a3, a4, a5, a6] (ikTail25 ++ skHead7) 7 rfl (by simp [hl25, hl7])
    have s := (ptsTo_append_len dst ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) skHead7 32 (by simp [hl25]) (by simp [hl7])).symm
    rw [j, ← List.append_assoc, s]; exact Entails.rfl
  · dsimp only [PrivateKeyAt, ptsToU64, ptsToU8]
    rw [pure_eq_emp (by bv_omega : (dst + 32#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj]
    change _ ⊢ ptsTo (dst + 32#64) .full skBs; rw [← hsk_eq]
    have j3 := ptsTo_append_len (dst + 55#64) (leBytes64 w55) [a63] 8 rfl (by simp)
    have j2 := ptsTo_append_len (dst + 39#64) mid16 (leBytes64 w55 ++ [a63]) 16 hl16 (by simp)
    have j1 := ptsTo_append_len (dst + 32#64) skHead7 (mid16 ++ (leBytes64 w55 ++ [a63])) 7 hl7 (by simp [hl16])
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at j3 j2 j1
    rw [j3, j2, j1]; simp only [List.append_assoc]; exact Entails.rfl

private theorem obtain_bytes7 {bs : List (BitVec 8)} (h : bs.length = 7) :
    ∃ b0 b1 b2 b3 b4 b5 b6, bs = [b0, b1, b2, b3, b4, b5, b6] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩

private theorem pull_pure_mid {A : SepProp} {P : Prop} {B Q : SepProp} (h : P → A ∗ B ⊢ Q) :
    A ∗ ⌜P⌝ ∗ B ⊢ Q := by
  rw [← sepConj_assoc, sepConj_comm A, sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem params758_dh_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (PrivateKeyAt (spF + 0x358#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x398#64) .full baseKp.privateKey ∗
        PublicKeyAt (spF + 0x3b8#64) .full bundle.identityKey.publicKey ∗
        PublicKeyAt (spF + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
        OptPublicKeyAt (spF + 0x428#64) .full bundle.preKeyPublic) ∗
      ((PrivateKeyAt (spF + 0x358#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x398#64) .full baseKp.privateKey ∗
          PublicKeyAt (spF + 0x3b8#64) .full bundle.identityKey.publicKey ∗
          PublicKeyAt (spF + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
          OptPublicKeyAt (spF + 0x428#64) .full bundle.preKeyPublic) -∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  unfold Bug02Params758 IdentityKeyPairAt KeyPairAt IdentityKeyAt; conv_lhs => simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun h0 => ?_; rw [pure_eq_emp h0]; simp only [emp_sepConj]
  refine pure_sepConj_elim_left fun h1 => ?_; rw [pure_eq_emp h1]; simp only [emp_sepConj]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine pull_pure_mid fun h2 => ?_; rw [pure_eq_emp h2]; simp only [emp_sepConj]; conv_lhs => simp only [sepConj_assoc]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine pull_pure_mid fun h3 => ?_; rw [pure_eq_emp h3]; simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
  refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

private theorem curveAgr_ok_open (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (sret : BitVec 64) (sk : PrivateKey) (pk : PublicKey)
    (hok : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = false) :
    CurveAgreementResultOwn heap block pa sa sret sk pk ⊢ ∃ₛ dhPtr : BitVec 64,
      ⌜dhPtr ≠ 0#64 ∧ dhPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sret .full 0#64 ∗ ptsToU64 (sret + 8#64) .full dhPtr ∗ ptsToU64 (sret + 16#64) .full 32#64 ∗
      ptsTo dhPtr .full (x25519Ref sk.bytes pk.bytes).toList ∗ block dhPtr 32 ∗
      heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) := by
  dsimp only [CurveAgreementResultOwn]; rw [hok]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine pure_sepConj_elim_left fun _ => ?_; unfold RustBoxSliceOwn
  rw [← sepConj_assoc, sepConj_comm (ptsToU64 sret .full 0#64), sepConj_assoc, sepExists_sepConj_left]
  refine sepExists_elim fun dhPtr => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hne, hbnd⟩ => ?_
  have hl32 : (x25519Ref sk.bytes pk.bytes).toList.length = 32 := (x25519Ref sk.bytes pk.bytes).2
  simp only [hl32, show (32 = 0) = False by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ dhPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]; sep_perm

/-! ## 4. Stage 1b (`+0x0150..+0x03a8`): SPK/KPK Signatures & Empty `load_session` -/

private theorem bug02_verify_load_150_to_3a8 {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqB dqFs : Dfrac} {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)}
    {rDev : BitVec 8} {chSess : DirChanges} {bundle : PreKeyBundleData}
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hspk_sig : bundle.signedPreKeySig.length < 2 ^ 61)
    (hkpk_sig : bundle.kyberPreKeySig.length < 2 ^ 61)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hsdb : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hspk : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize
      bundle.signedPreKeySig = true)
    (hkpk : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw)
      bundle.kyberPreKeySig = true)
    (hsess : evalLoadSession sops.sessDec entries chSess rName rDev = some none)
    (hpa : 500000 + sops.sessPollPhys ≤ pa) (hsa : 96 + sops.sessPollSlots ≤ sa)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 rb)
    (hok : ∀ pa' sa' (r' : MachineRegs),
      pa - (500000 + sops.sessPollPhys) ≤ pa' → sa - (96 + sops.sessPollSlots) ≤ sa' →
      r'.sp = rb0.sp - 7392#64 → r'.x0 = (rb0.sp - 7392#64) + 0x15f0#64 → r'.x1 = 32#64 →
      r'.x19 = sretPtr → r'.x21 = (rb0.sp - 7392#64) + 0x288#64 →
      r'.x23 = (rb0.sp - 7392#64) + 0x80#64 → r'.x29 = (rb0.sp - 7392#64) + 0x1c80#64 →
      r'.simd.v0 = 0#128 → SimdCsEq rb0 r' →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x3a8#64)
        (ctx ∗ regsOwn r' ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit (rb0.sp - 7392#64) 0x80 ∗
          Bug02InitiateLocals pl (rb0.sp - 7392#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
          ptsToUninit ((rb0.sp - 7392#64) + 0x288#64) 0x340 ∗ Bug02WakerSlots pl (rb0.sp - 7392#64) ∗
          ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x16a0 ∗ SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out)) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x150#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x118#64) 0x4b0 ∗ Bug02WakerSlots pl spF ∗
        ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c80#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  intro spF
  have hbnds : spF.toNat % 16 = 0 ∧ (spF + 0x15f0#64).toNat % 8 = 0 ∧
      (spF + 0x15f0#64).toNat + 32 ≤ 2 ^ 64 ∧ (spF + 0x15f0#64).toNat + 368 ≤ 2 ^ 64 ∧
      (spF + 0x118#64).toNat + 368 ≤ 2 ^ 64 := by
    dsimp only [spF]; exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨hspF_al, h15f0_al, h15f0_32, h15f0_368, h118_368⟩
  have hc33 : mallocPhysCost 33 = 132656 ∧ mallocSlotsCost 33 = 32 := ⟨by decide, by decide⟩
  have hc1569 : mallocPhysCost 1569 = 206384 ∧ mallocSlotsCost 1569 = 32 := ⟨by decide, by decide⟩
  have hc24 : mallocPhysCost 24 = 132224 ∧ mallocSlotsCost 24 = 32 := ⟨by decide, by decide⟩
  have hpa33 : mallocPhysCost 33 ≤ pa := by omega
  have hsa33 : mallocSlotsCost 33 ≤ sa := by omega
  -- `+0x0150..+0x01f8`: SPK & KPK signature verification
  b02_enter b02Win0150, 0x150, 0x0, env.hcode, env.hpl.no_veneers, b02Win0150_ok
  refine reaches_apply_sub (preKeyBundle_verify_lens m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (rustVecU8Own_as_slice m.Block bundlePtr dqB bundle.signedPreKeySig) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨spkSigBuf, _⟩
  refine reaches_apply_sub (rustVecU8Own_as_slice m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkSigBuf, _⟩
  refine reaches_apply_sub (rustBoxSlice_1568_lens m.Block (bundlePtr + 0x58#64) dqB hkpk_len) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkRawPtr, hkpkNe, hkpkRawBnd⟩
  dsimp only [IdentityKeyAt]
  b02_split_uninit spF + 0x5e0#64, 0x16a0, [0x1010, 32, 0x670]
  sep_rw [Entails.of_eq (publicKeyAt_as_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic)]
  sym_open_inv as ⟨hbSpk32⟩
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [Bug02InitiateLocals, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x24
  have hf_src := b02_fold_pk_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic hbSpk32
  have hf_dst := b02_fold_pk_wwq ((rb0.sp - 7392#64) + 0x15f0#64) .full bundle.signedPreKeyPublic h15f0_32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_src hf_dst
  refine reaches_apply_sub hf_src (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hf_dst (by sep_frame; exact Entails.rfl) ?_)
  b02_call b02Win0150, 0x150, 0x24, env.hpl.no_veneers, (env.public_key_serialize_ok
    ((rb0.sp - 7392#64) + 0x15f0#64) .full bundle.signedPreKeyPublic pa sa)
  have hcsS1 := ‹CalleeSavedPreserved _ _›
  dsimp only [BoxSliceRegsOwn]
  have hser33 : bundle.signedPreKeyPublic.serialize.length = 33 := by simp [PublicKey.serialize]
  sym_open_inv as ⟨_, hserSpkNe, hserSpkBnd, hserSpkLen⟩
  simp only [hser33, show (33 = 0) = False by decide, ↓reduceIte] at hserSpkBnd ⊢
  b02_forget [bupd_pubKey ((rb0.sp - 7392#64) + 0x15f0#64)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [0x1010, 32, 0x670]
  sym_steps to 0x44; sym_bind_regs rPreV1
  b02_call b02Win0150, 0x150, 0x44, env.hpl.no_veneers, (env.public_key_verify_sig_ok (bundlePtr + 0x78#64)
    rPreV1.x1 spkSigBuf dqB .full dqB bundle.identityKey.publicKey
    bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33))
  have hcsV1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hretV1⟩; sym_bind_regs rPostV1
  rw [regs_eq_of_fields rPostV1 { rPostV1 with x0 := 1#64 } (h0 := hretV1)]
  have h21_ne1 : rPreV1.x21 ≠ 0#64 := by dsimp only [rPreV1]; rw [hserSpkLen, hser33]; decide
  sym_steps to 0x4c; sym_branch h21z; · exact False.elim (h21_ne1 (beq_iff_eq.mp h21z))
  b02_forget [bupd_pts rPreV1.x1 hser33]; sym_steps to 0x5c
  b02_call b02Win0150, 0x150, 0x5c, env.hpl.no_veneers,
    (bug02_dealloc_ok env rPreV1.x1 33 (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33))
  have hcsD1 := ‹CalleeSavedPreserved _ _›
  have hpa1569 : mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length) ≤ pa - mallocPhysCost 33 := by
    rw [hkpk_len]; simp only [Nat.reduceAdd]; omega
  have hsa1569 : mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length) ≤ sa - mallocSlotsCost 33 := by
    rw [hkpk_len]; simp only [Nat.reduceAdd]; omega
  have hout_max : 1 + bundle.kyberPreKeyPublicRaw.length ≤ MAX_MALLOC_REQ := by
    rw [hkpk_len]; dsimp [MAX_MALLOC_REQ]; decide
  have hkpk_bv : (1568#64 : BitVec 64) = BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length := by rw [hkpk_len]
  rw [hkpk_bv]; sym_steps to 0x6c
  b02_acall b02Win0150, 0x150, 0x6c, env.hpl.no_veneers,
    (env.hkemPubSer kpkRawPtr dqB bundle.kyberPreKeyPublicRaw (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33))
  have hcsS2 := ‹CalleeSavedPreserved _ _›; dsimp only [BoxSliceRegsOwn]
  have hser1569 : (0x08#8 :: bundle.kyberPreKeyPublicRaw).length = 1569 := by simp [hkpk_len]
  sym_open_inv as ⟨_, hserKpkNe, hserKpkBnd, hserKpkLen⟩
  simp only [hser1569, show (1569 = 0) = False by decide, ↓reduceIte] at hserKpkBnd ⊢
  sym_steps to 0x8c; sym_bind_regs rPreV2
  let paS := pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length)
  let saS := sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length)
  b02_call b02Win0150, 0x150, 0x8c, env.hpl.no_veneers, (env.public_key_verify_sig_ok (bundlePtr + 0x78#64)
    rPreV2.x1 kpkSigBuf dqB .full dqB bundle.identityKey.publicKey
    (0x08#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig paS saS)
  have hcsV2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hretV2⟩; sym_bind_regs rPostV2
  rw [regs_eq_of_fields rPostV2 { rPostV2 with x0 := 1#64 } (h0 := hretV2)]
  have h21_ne2 : rPreV2.x21 ≠ 0#64 := by dsimp only [rPreV2]; rw [hserKpkLen, hser1569]; decide
  sym_steps to 0x94; sym_branch h21z2; · exact False.elim (h21_ne2 (beq_iff_eq.mp h21z2))
  b02_forget [bupd_pts rPreV2.x1 hser1569]; sym_steps to 0xa4
  b02_call b02Win0150, 0x150, 0xa4, env.hpl.no_veneers, (bug02_dealloc_ok env rPreV2.x1 1569 paS saS)
  have hcsD2 := ‹CalleeSavedPreserved _ _›
  rw [← hkpk_bv]
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 8#64) dqB spkSigBuf ∗
      ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗
      ptsTo spkSigBuf dqB bundle.signedPreKeySig) (RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig))
    (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 0x48#64) dqB kpkSigBuf ∗
        ptsToU64 (bundlePtr + 0x50#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗
        ptsTo kpkSigBuf dqB bundle.kyberPreKeySig) (RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig))
      (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 0x58#64) dqB kpkRawPtr ∗
          ptsToU64 (bundlePtr + 0x60#64) dqB 1568#64 ∗ ptsTo kpkRawPtr dqB bundle.kyberPreKeyPublicRaw)
          (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw))
        (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap (RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig ∗
            PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗
            RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig ∗
            RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ∗
            IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey)
            (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
          (by dsimp only [IdentityKeyAt]; sep_frame; exact Entails.rfl) ?_)))
  b02_exit ctx 0x1f8#64
  -- `+0x01f8..+0x03a8`: `load_session` = `Ok(None)` & empty `SessionRecordRawOwn`
  have hpa24 : mallocPhysCost 24 ≤ paS := by dsimp only [paS]; rw [hkpk_len]; simp only [Nat.reduceAdd]; omega
  have hsa24 : mallocSlotsCost 24 ≤ saS := by dsimp only [saS]; rw [hkpk_len]; simp only [Nat.reduceAdd]; omega
  refine reaches_pers_extract (bug02_vt_load_session env) ?_; sym_open_inv
  b02_split_uninit (rb0.sp - 7392#64) + 0x118#64, 0x4b0, [0x498, 16, 8]
  b02_split_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [8, 312, 0xed0, 368, 0x520]
  b02_enter b02Win01f8, 0x1f8, 0x0, env.hcode, env.hpl.no_veneers, b02Win01f8_ok
  sym_steps to 0xc; sym_step; sym_bind_regs rCall1
  refine b02_blr (rb := rCall1) (cap := rem) (nextPc := _ + 0x10#64)
    (AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _) (env.hs.load_session_ok sessPtr remotePtr paS saS))
    hspF_al rfl (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [show rCall1.sp = rb0.sp - 7392#64 from rfl, pure_eq_emp ⟨rfl, rfl, hpa24, hsa24⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract env.hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_
  b02_rw_cs_x1 rCall1 hcs1 hvt1
  sym_steps to 0x30; sym_step; sym_bind_regs rCall2
  have hpaP_lo : sops.sessPollPhys ≤ paS - mallocPhysCost 24 := by
    dsimp only [paS]; rw [hkpk_len]; simp only [Nat.reduceAdd]; omega
  have hsaP_lo : sops.sessPollSlots ≤ saS - mallocSlotsCost 24 := by
    dsimp only [saS]; rw [hkpk_len]; simp only [Nat.reduceAdd]; omega
  refine b02_blr (rb := rCall2) (cap := rem) (nextPc := _ + 0x34#64)
    (AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _)
      (env.hs.poll_load_session_ok ((rb0.sp - 7392#64) + 0x15f0#64) r1.x0 sessPtr remotePtr .full dqR dqFs
        entries chSess rName rDev (paS - mallocPhysCost 24) (saS - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [show rCall2.sp = rb0.sp - 7392#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_368, hrn_len, hv_sess, hsdb, hpaP_lo, hsaP_lo⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  refine reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl) ?_
  rw [hsess]; dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail360, _, hl360⟩
  let bs48 := tail360.take 48; let bs312 := tail360.drop 48
  have hl48 : bs48.length = 48 := by simp [bs48, hl360]
  have hl312 : bs312.length = 312 := by simp [bs312, hl360]
  have hsp360 : ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full tail360 =
      (ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full bs48 ∗
       ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 56#64) .full bs312) := by
    have h := (ptsTo_append_len (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) bs48 bs312 48 hl48 (by omega)).symm
    simp only [bs48, bs312, List.take_append_drop, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h
  sep_rw [Entails.of_eq hsp360]
  sep_rw [Entails.of_eq (split_ptsTo_48_6x64 (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) hl48)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; b02_rw_cs rCall2 hcs2
  sym_steps to 0xcc; b02_exit ctx 0x2c4#64
  refine reaches_pers_extract env.hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  b02_enter b02Win02c4, 0x2c4, 0x0, env.hcode, env.hpl.no_veneers, b02Win02c4_ok
  sym_steps to 0x24
  b02_call b02Win02c4, 0x2c4, 0x24, env.hpl.no_veneers, (bug02_memcpy_uninit_ok env .full bs312)
  have hcsM := ‹CalleeSavedPreserved _ _›
  sym_steps to 0x34; sym_bind_regs rPreD
  refine b02_opt_drop_x20 (rb := rPreD) (rem := rem) 0x34
    (AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _) env.hs.fut_drop_noop_ok) hspF_al rfl
    (by assumption) (by rfl_kernel) (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7392#64 from rfl]
  refine reaches_forget_boxed24 r1.x0 sessPtr remotePtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne; b02_rw_cs rPreD hcsD; sym_steps to 0x50
  b02_call b02Win02c4, 0x2c4, 0x50, env.hpl.no_veneers, (bug02_dealloc_ok env r1.x0 24 pa2 sa2)
  have hcsF := ‹CalleeSavedPreserved _ _›
  b02_forget [bupd_u64 ((rb0.sp - 7392#64) + 0x5b0#64), bupd_u64 ((rb0.sp - 7392#64) + 0x5b8#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x15f0#64), bupd_u64 ((rb0.sp - 7392#64) + 0x15f8#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x1600#64), bupd_u64 ((rb0.sp - 7392#64) + 0x1608#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x1610#64), bupd_u64 ((rb0.sp - 7392#64) + 0x1618#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x1620#64), bupd_pts ((rb0.sp - 7392#64) + 0x1628#64) hl312]
  b02_repart_uninit (rb0.sp - 7392#64) + 0x118#64, 0x4b0, [0x498, 8, 8, 8], [32, 336, 0x340]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x15f0#64, 368, [8, 8, 8, 8, 8, 8, 8, 312]
  refine reaches_materialize_uninit ((rb0.sp - 7392#64) + 0x138#64) 336
    (by sep_frame; exact Entails.rfl) fun tail336 hl336 => ?_
  sym_steps to 0xb8; b02_exit ctx 0x37c#64
  b02_enter b02Win037c, 0x37c, 0x0, env.hcode, env.hpl.no_veneers, b02Win037c_ok
  sym_steps to 0x2c; sym_bind_regs rOk
  b02_forget [bupd_pts ((rb0.sp - 7392#64) + 0x5e8#64) hl312]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [8, 312, 0xed0, 368, 0x520]
  have hpack_sr :
      (ptsTo ((rb0.sp - 7392#64) + 0x118#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x128#64) .full (leBytes64 0#64 ++ leBytes64 (-1#64)) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x138#64) .full tail336) ⊢
      SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none := by
    rw [← ptsToU64_pair_eq, ← ptsToU64_pair_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    unfold SessionRecordRawOwn; rw [pure_eq_emp h118_368, emp_sepConj]
    have hv : (ptsToU64 ((rb0.sp - 7392#64) + 0x118#64) .full 0#64 ∗
        ptsToU64 ((rb0.sp - 7392#64) + 0x120#64) .full 8#64 ∗
        ptsToU64 ((rb0.sp - 7392#64) + 0x128#64) .full 0#64) ⊢
        RustVecVecU8Own m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] := by
      unfold RustVecVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
      rw [pure_eq_emp ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]
      simp only [↓reduceIte, sepConj_emp, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    have ho : (ptsToU64 ((rb0.sp - 7392#64) + 0x130#64) .full (-1#64) ∗
        ptsTo ((rb0.sp - 7392#64) + 0x138#64) .full tail336) ⊢
        OptSessionStructureOwn m.Block (((rb0.sp - 7392#64) + 0x118#64) + 0x18#64) .full none := by
      dsimp only [OptSessionStructureOwn]; refine Entails.trans ?_ (sepExists_intro _ tail336)
      rw [pure_eq_emp ⟨by bv_omega, hl336⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    exact Entails.trans (by sep_perm) (sepConj_mono hv ho)
  refine reaches_apply_sub hpack_sr (by sep_frame; exact Entails.rfl) ?_
  b02_exit ctx 0x3a8#64
  have hsimdSig : SimdCsEq rb0 _ :=
    simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs
      (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsS1) hcsV1) hcsD1) hcsS2) hcsV2) hcsD2
  have hsimdOut : SimdCsEq rb0 rOk :=
    simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimdSig hcs1) hcs2) hcsM) hcsD) hcsF
  have hpa_fin : pa - (500000 + sops.sessPollPhys) ≤ pa2 := by
    dsimp only [paS] at hpa2; rw [hkpk_len] at hpa2; simp only [Nat.reduceAdd] at hpa2; omega
  have hsa_fin : sa - (96 + sops.sessPollSlots) ≤ sa2 := by
    dsimp only [saS] at hsa2; rw [hkpk_len] at hsa2; simp only [Nat.reduceAdd] at hsa2; omega
  exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals]; sep_perm)
    (hok pa2 sa2 rOk hpa_fin hsa_fin rfl rfl rfl rfl rfl rfl rfl rfl hsimdOut)

/-! ## 5. Stage 2a (`+0x03a8..+0x05e4`): Ephemeral `baseKp` & `get_identity_key_pair` -/

private theorem bug02_stage2a_3a8_to_5e4 {Keep : SepProp} {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    {dqB dqOwn dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    (bundle : PreKeyBundleData) (tape0 : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hpa1 : 132608 + sops.keyPollPhys ≤ pa1) (hsa1 : 32 + sops.keyPollSlots ≤ sa1)
    (hsp : r1.sp = rb0.sp - 7392#64) (hx0 : r1.x0 = (rb0.sp - 7392#64) + 0x15f0#64) (hx1 : r1.x1 = 32#64)
    (hx19 : r1.x19 = sretPtr) (hx21 : r1.x21 = (rb0.sp - 7392#64) + 0x288#64)
    (hx23 : r1.x23 = (rb0.sp - 7392#64) + 0x80#64) (hx29 : r1.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hv0 : r1.simd.v0 = 0#128) (hsimd : SimdCsEq rb0 r1)
    (hok : ∀ pa2 sa2 (r3 : MachineRegs), let spF := rb0.sp - 7392#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      pa1 - (132608 + sops.keyPollPhys) ≤ pa2 → sa1 - (32 + sops.keyPollSlots) ≤ sa2 →
      r3.sp = spF → r3.x2 = bundlePtr + 0x78#64 → r3.x8 = spF + 0x288#64 → r3.x9 = spF + 0x2c8#64 →
      r3.x10 = spF + 0x2f8#64 → r3.x19 = sretPtr → r3.x22 = spF + 0x80#64 → r3.x23 = spF + 0x80#64 →
      r3.x27 = spF + 0x2ff#64 → r3.x29 = spF + 0x1c80#64 →
      r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0 →
      r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 → SimdCsEq rb0 r3 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x5e4#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          KeyPairAt (spF + 0x288#64) .full baseKp ∗ PublicKeyAt (spF + 0x2c8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x2e8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗
          IdentityKeyPairAt (spF + 0x2f8#64) .full ourIk ourIdSk ∗ ptsToUninit (spF + 0x338#64) 0x290 ∗
          Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗
          m.Heap pa2 sa2 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x3a8#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x288#64) 0x340 ∗ Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ CoinsState pl dqTape nextPtr tape0 ∗ m.Heap pa1 sa1 ∗ Keep) post := by
  intro spF
  have hbnds : spF.toNat % 16 = 0 ∧ (spF + 0x288#64).toNat + 64 ≤ 2 ^ 64 ∧
      (spF + 0x2c8#64).toNat + 32 ≤ 2 ^ 64 ∧ (spF + 0x2f0#64).toNat + 8 ≤ 2 ^ 64 ∧
      (spF + 0x2f8#64).toNat + 64 ≤ 2 ^ 64 ∧ (spF + 0xfd0#64).toNat + 32 ≤ 2 ^ 64 ∧
      (spF + 0x15f0#64).toNat % 8 = 0 ∧ (spF + 0x15f0#64).toNat + 72 ≤ 2 ^ 64 := by
    dsimp only [spF]
    exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨hspF_al, h288_64, h2c8_32, h2f0_8, h2f8_64, hfd0_32, h15f0_al, h15f0_72⟩
  have h15f0_32 : (spF + 0x15f0#64).toNat + 32 ≤ 2 ^ 64 := by omega
  have hc16 : mallocPhysCost 16 = 131840 ∧ mallocSlotsCost 16 = 32 := ⟨by decide, by decide⟩
  have hpa16 : mallocPhysCost 16 ≤ pa1 := by omega
  have hsa16 : mallocSlotsCost 16 ≤ sa1 := by omega
  -- `+0x03a8..+0x0438`: ephemeral `baseKp`
  b02_enter b02Win03a8, 0x3a8, 0x0, env.hcode, env.hpl.no_veneers, b02Win03a8_ok
  b02_split_uninit spF + 0x288#64, 0x340, [32, 32, 8, 8, 16, 8, 8, 0x2d0]
  b02_split_uninit spF + 0x5e0#64, 0x16a0, [0x9f0, 16, 16, 0x600, 16, 16, 0x670]
  let r1' : MachineRegs := { r1 with
    sp := spF, x0 := spF + 0x15f0#64, x1 := 32#64, x19 := sretPtr,
    x21 := spF + 0x288#64, x23 := spF + 0x80#64, x29 := spF + 0x1c80#64,
    simd := { r1.simd with v0 := 0#128 } }
  have hr1 : r1 = r1' := by
    cases r1 with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
      cases simd; dsimp only [r1'] at *; rw [hsp, hx0, hx1, hx19, hx21, hx23, hx29, hv0]
  rw [hr1]; dsimp only [r1', spF]
  sym_steps to 0x8
  b02_forget [bupd_u128 ((rb0.sp - 7392#64) + 0x15f0#64), bupd_u128 ((rb0.sp - 7392#64) + 0x1600#64)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x15f0#64, 32, [16, 16]
  b02_call b02Win03a8, 0x3a8, 0x8, env.hpl.no_veneers,
    (bug02_coins_fill_uninit_drop_ok env dqTape ((rb0.sp - 7392#64) + 0x15f0#64) nextPtr 32 tape0)
  have hcsC := ‹CalleeSavedPreserved _ _›; rw [drop_min_length_eq tape0 32]
  have h32 : (coinsDraw tape0 32).1.length = 32 := coinsDraw_fst_length tape0 32
  obtain ⟨b0, mid30, b31, hl30, hraw_eq, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hsp_raw := b02_split_raw32_1_30_1 ((rb0.sp - 7392#64) + 0x15f0#64) b0 b31 hl30
  rw [← hraw_eq] at hsp_raw; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp_raw
  sep_rw [Entails.of_eq hsp_raw]
  sym_steps to 0x34
  have hcl_j : ∀ v0 v31, v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7392#64) + 0x15f0#64) .full v0 ∗ ptsTo ((rb0.sp - 7392#64) + 0x15f1#64) .full mid30 ∗
       ptsToU8 ((rb0.sp - 7392#64) + 0x160f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7392#64) + 0x15f0#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := fun _ _ hv0 hv31 => by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      b02_join_clamped_32 ((rb0.sp - 7392#64) + 0x15f0#64) b0 b31 hl30 hcl_eq hv0 hv31
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ (hcl_j _ _
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  have hcl32 : (clampScalarBytes (coinsDraw tape0 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7392#64) + 0x15f0#64) .full _ hcl32)]
  sym_steps to 0x44
  have hfd0_join := (split32_qpair ((rb0.sp - 7392#64) + 0xfd0#64) .full (clampScalarBytes (coinsDraw tape0 32).1) hcl32).symm
  have h15f0_join := (split32_qpair ((rb0.sp - 7392#64) + 0x15f0#64) .full (clampScalarBytes (coinsDraw tape0 32).1) hcl32).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfd0_join h15f0_join
  sep_rw [Entails.of_eq hfd0_join]; sep_rw [Entails.of_eq h15f0_join]
  b02_forget [bupd_pts ((rb0.sp - 7392#64) + 0x15f0#64) hcl32]
  b02_call b02Win03a8, 0x3a8, 0x44, env.hpl.no_veneers,
    (env.private_key_derive_pub_ok ((rb0.sp - 7392#64) + 0x288#64) ((rb0.sp - 7392#64) + 0xfd0#64)
      .full (clampScalarBytes (coinsDraw tape0 32).1))
  have hcsDer := ‹CalleeSavedPreserved _ _›
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7392#64) + 0xfd0#64) .full _ hcl32)]
  sym_steps to 0x5c; sep_rw [Entails.of_eq hfd0_join]
  sep_rw [Entails.of_eq (show ptsTo ((rb0.sp - 7392#64) + 0x2a8#64) .full
      (leBytes128 (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ++
       leBytes128 (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7392#64) + 0x2a8#64) .full (clampScalarBytes (coinsDraw tape0 32).1) by
    rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ hcl32])]
  b02_call b02Win03a8, 0x3a8, 0x5c, env.hpl.no_veneers,
    (env.x25519_static_drop_ok ((rb0.sp - 7392#64) + 0xfd0#64) (clampScalarBytes (coinsDraw tape0 32).1))
  have hcsX := ‹CalleeSavedPreserved _ _›
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [0x9f0, 32, 0x600, 32, 0x670]
  have hf_bkp := fold_initKeyPairFromRaw32 ((rb0.sp - 7392#64) + 0x288#64) h32 h288_64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_bkp
  refine reaches_apply_sub hf_bkp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (preKeyBundle_spk_preKeyId m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (publicKeyAt_as_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic)]
  sym_open_inv as ⟨hspk_bnd⟩
  refine reaches_apply_sub (optPreKeyIdAt_reloc_u64 (bundlePtr + 0x70#64) ((rb0.sp - 7392#64) + 0x2f0#64) dqB
    bundle.preKeyId h2f0_8) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wOptId⟩; dsimp only [Bug02InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x90
  have hf_spk_s := b02_fold_pk_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic hspk_bnd
  have hf_spk_d := b02_fold_pk_wwq ((rb0.sp - 7392#64) + 0x2c8#64) .full bundle.signedPreKeyPublic h2c8_32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_spk_s hf_spk_d
  refine reaches_apply_sub hf_spk_s (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hf_spk_d (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 0x70#64) dqB wOptId)
          (OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId)) (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 7392#64) + 0x2f0#64) .full wOptId)
            (OptPreKeyIdAt ((rb0.sp - 7392#64) + 0x2f0#64) .full bundle.preKeyId)) (by sep_frame; exact Entails.rfl)
          (reaches_apply_sub (sepImp_mp_swap (PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗
              OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId)
              (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_))))
  b02_exit ctx 0x438#64
  -- `+0x0438..+0x05e4`: `get_identity_key_pair`
  refine reaches_pers_extract (bug02_vt_get_id_kp env) ?_; sym_open_inv
  b02_split_uninit (rb0.sp - 7392#64) + 0x2f8#64, 0x2d0, [0x2b8, 8, 8, 8]
  b02_split_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [0x1010, 72, 0x648]
  b02_enter b02Win0438, 0x438, 0x0, env.hcode, env.hpl.no_veneers, b02Win0438_ok
  sym_steps to 0x4; sym_step; sym_bind_regs rC
  refine b02_blr (rb := rC) (cap := rem) (nextPc := _ + 0x8#64)
    (AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _) (env.hs.get_id_kp_ok idPtr pa1 sa1))
    hspF_al rfl (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]
        rw [show rC.sp = rb0.sp - 7392#64 from rfl, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rF hcsF => ?_
  rw [show rC.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt⟩
  refine reaches_pers_extract env.hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  b02_rw_cs_x1 rC hcsF hvt
  sym_steps to 0x20; sym_step; sym_bind_regs rPoll
  refine b02_blr (rb := rPoll) (cap := rem) (nextPc := _ + 0x24#64)
    (AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _)
      (env.hs.poll_get_id_kp_ok ((rb0.sp - 7392#64) + 0x15f0#64) rF.x0 idPtr dqOwn dqFs entries chIdOwn
        (pa1 - mallocPhysCost 16) (sa1 - mallocSlotsCost 16)))
    hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by dsimp only [getIdentityKeyPairPollSpec]
        rw [show rPoll.sp = rb0.sp - 7392#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_72, hv_idkp, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rP hcsP => ?_
  rw [show rPoll.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paP, saP, hpaP', hsaP'⟩
  rw [hidkp]; dsimp only [PollReadyIdentityKeyPairResultOwn]; sym_open_inv as ⟨pad7, _, hlpad7⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16,
    hsrc, hdst_pk, hdst_sk⟩ := split_idKp_poll_some ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x2f8#64) ourIk ourIdSk h2f8_64
  rw [List.append_assoc] at hsrc; refine reaches_apply_sub hsrc (by sep_frame; exact Entails.rfl) ?_
  let bs48 := ikTail25 ++ (skHead7 ++ mid16)
  have hl48 : bs48.length = 48 := by simp [bs48, hl25, hl7, hl16]
  sep_rw [Entails.of_eq (split_ptsTo_48_6x64 (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) hl48)]
  b02_split_uninit rb0.sp - 7392#64, 0x80, [0x78, 8]
  b02_split_uninit (rb0.sp - 7392#64) + 0x2f8#64, 0x2b8, [7, 16, 16, 16, 8, 1, 0x278]
  b02_split_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x1010, [0x158, 8, 1, 7, 7, 0xea1]
  refine reaches_materialize_uninit ((rb0.sp - 7392#64) + 0x748#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit ((rb0.sp - 7392#64) + 0x2f8#64) 7 (by sep_frame; exact Entails.rfl) fun v7 hv7 => ?_
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, rfl⟩ := obtain_bytes7 hv7
  b02_rw_cs rPoll hcsP; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0xd0; b02_exit ctx 0x508#64
  refine reaches_pers_extract env.hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  b02_enter b02Win0508, 0x508, 0x0, env.hcode, env.hpl.no_veneers, b02Win0508_ok
  sym_steps to 0x34; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_0]
  sym_steps to 0x54; simp only [leBytes32_word32_4, writeSlice_7_3]; sym_bind_regs rPreD
  refine b02_opt_drop_x20 (rb := rPreD) (rem := rem) 0x54
    (AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _) env.hs.fut_drop_noop_ok) hspF_al rfl
    (by assumption) (by rfl_kernel) (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7392#64 from rfl]
  refine reaches_forget_boxed16Self rF.x0 idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne; b02_rw_cs rPreD hcsD; sym_steps to 0x70
  b02_call b02Win0508, 0x508, 0x70, env.hpl.no_veneers, (bug02_dealloc_ok env rF.x0 16 paP saP)
  have hcsDe := ‹CalleeSavedPreserved _ _›
  sym_steps to 0xa4; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_3]
  sym_steps to 0xc4; simp only [leBytes32_word32_4, writeSlice_7_0]
  obtain ⟨hrep32, hrep16⟩ := repack_48_32_16 (bs32 := ikTail25 ++ skHead7) (bs16 := mid16) (by simp [hl25, hl7]) hl16
  have hbs48_eq : (ikTail25 ++ skHead7) ++ mid16 = bs48 := List.append_assoc _ _ _
  rw [hbs48_eq] at hrep32 hrep16
  have h2ff_j : (ptsTo ((rb0.sp - 7392#64) + 0x2ff#64) .full
      (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ∗
      ptsTo ((rb0.sp - 7392#64) + 0x30f#64) .full
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0))) =
      ptsTo ((rb0.sp - 7392#64) + 0x2ff#64) .full (ikTail25 ++ skHead7) := by
    have j := ptsTo_append_len ((rb0.sp - 7392#64) + 0x2ff#64)
      (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0))
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) 16 rfl (by simp)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at j; rw [hrep32] at j; exact j
  sep_rw [Entails.of_eq h2ff_j]
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_pk hdst_sk
  refine reaches_apply_sub hdst_pk (by sep_frame; exact Entails.rfl) ?_
  have hpk_q : PublicKeyAt ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk.publicKey =
      (ptsToU128 ((rb0.sp - 7392#64) + 0x2f8#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
       ptsToU128 ((rb0.sp - 7392#64) + 0x308#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp (by dsimp only [spF] at h2f8_64; omega), emp_sepConj]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      split32_qpair ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk.publicKey.bytes.toList (by simp)
  sep_rw [Entails.of_eq hpk_q]; sym_steps to 0xdc; sym_bind_regs rOut
  sep_rw [Entails.of_eq hpk_q.symm]; rw [hrep16]
  refine reaches_apply_sub hdst_sk (by sep_frame; exact Entails.rfl) ?_
  have hfold_idkp : (PublicKeyAt ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk.publicKey ∗
      PrivateKeyAt ((rb0.sp - 7392#64) + 0x318#64) .full ourIdSk) ⊢
      IdentityKeyPairAt ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk ourIdSk := by
    dsimp only [IdentityKeyPairAt, KeyPairAt]; rw [pure_eq_emp h2f8_64, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_idkp (by sep_frame; exact Entails.rfl) ?_
  have h48_back := (split_ptsTo_48_6x64 ((rb0.sp - 7392#64) + 0x15f8#64) hl48).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h48_back
  sep_rw [Entails.of_eq h48_back]
  b02_forget [bupd_u64 ((rb0.sp - 7392#64) + 0x78#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x5b0#64), bupd_u64 ((rb0.sp - 7392#64) + 0x5b8#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x738#64), bupd_u8 ((rb0.sp - 7392#64) + 0x740#64),
    bupd_raw ((rb0.sp - 7392#64) + 0x748#64), bupd_raw ((rb0.sp - 7392#64) + 0x15f0#64),
    bupd_pts ((rb0.sp - 7392#64) + 0x15f8#64) hl48, bupd_u64 ((rb0.sp - 7392#64) + 0x1628#64),
    bupd_u8 ((rb0.sp - 7392#64) + 0x1630#64), bupd_pts ((rb0.sp - 7392#64) + 0x1631#64) hlpad7]
  b02_merge_uninit rb0.sp - 7392#64, 0x80, [0x78, 8]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x338#64, 0x290, [0x278, 8, 8, 8]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [0x158, 8, 1, 7, 7, 0xea1, 8, 48, 8, 1, 7, 0x648]
  b02_exit ctx 0x5e4#64
  have hsimdA : SimdCsEq rb0 _ := simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsC) hcsDer) hcsX
  have hsimdP : SimdCsEq rb0 rP := simdCsEq_of_cs (simdCsEq_of_cs hsimdA hcsF) hcsP
  exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals]; sep_perm)
    (hok paP saP rOut (by omega) (by omega) rfl (by dsimp only [rOut]) (by dsimp only [rOut])
      (by dsimp only [rOut]) (by dsimp only [rOut]) rfl rfl rfl (by dsimp only [rOut]) rfl
      (by dsimp only [rOut]) (by dsimp only [rOut]) (simdCsEq_of_cs (simdCsEq_of_cs hsimdP hcsD) hcsDe))

/-! ## 6. Stage 2b (`+0x05e4..+0x0b64`): `kpkClone`, `is_same_account`, & DH1–DH3 -/

local macro "b02_dh_round" env:ident "," rb0:ident "," m:ident "," secBuf:ident "," rAlloc:ident "," hsec_bnd64:ident ","
    w:ident "," sOff:term "," agrOff:term "," mcOff:num "," deOff:num ","
    skPtr:term "," pkPtr:term "," sk:term "," pk:term "," paCur:term "," saCur:term ","
    paNext:ident "," saNext:ident "," hdh:ident "," pref:term "," prefLen:term "," hpref:term ","
    dhName:ident "," hcsAgr:ident "," hcsMc:ident "," hcsDe:ident : tactic =>
  `(tactic| (
    b02_call $w, $sOff, $agrOff, ($env).hpl.no_veneers,
      (($env).private_key_calc_agr_ok ((MachineRegs.sp $rb0 - 7392#64) + 0x15f0#64) $skPtr $pkPtr .full .full $sk $pk $paCur $saCur)
    have $hcsAgr := ‹CalleeSavedPreserved _ _›
    let $dhName := (x25519Ref ($sk).bytes ($pk).bytes).toList
    refine reaches_apply_sub (curveAgr_ok_open ($m).Heap ($m).Block $paCur $saCur
      ((MachineRegs.sp $rb0 - 7392#64) + 0x15f0#64) $sk $pk (beq_false_of_ne $hdh))
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dhPtr, hdh_ne, hdh_bnd⟩; have _ := hdh_ne; have _ := hdh_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to $mcOff; sym_bind_regs rMc
    have hl_dh : ($dhName).length = 32 := List.Vector.toList_length _
    have _ : rMc.x0.toNat + (BitVec.ofNat 64 ($dhName).length).toNat ≤ 2 ^ 64 := by
      rw [hl_dh]; change rMc.x0.toNat + 32 ≤ 2 ^ 64
      have hsec_u : ($rAlloc).x0.toNat + 192 ≤ 2 ^ 64 := $hsec_bnd64
      dsimp only [rMc, $rAlloc:ident] at hsec_u ⊢; bv_omega
    have _ : rMc.x1.toNat + (BitVec.ofNat 64 ($dhName).length).toNat ≤ 2 ^ 64 := by
      rw [hl_dh]; change rMc.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rMc]; omega
    have _ : ($dhName).length = (BitVec.ofNat 64 ($dhName).length).toNat := by rw [hl_dh]; rfl
    rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 ($dhName).length } (h2 := by rw [hl_dh])]
    b02_call $w, $sOff, $mcOff, ($env).hpl.no_veneers, (bug02_memcpy_uninit_ok $env .full $dhName)
    have $hcsMc := ‹CalleeSavedPreserved _ _›
    sym_steps to $deOff
    b02_forget [bupd_pts dhPtr hl_dh]
    let $paNext := $paCur - mallocPhysCost 32; let $saNext := $saCur - mallocSlotsCost 32
    b02_call $w, $sOff, $deOff, ($env).hpl.no_veneers, (bug02_dealloc_ok $env dhPtr 32 $paNext $saNext)
    have $hcsDe := ‹CalleeSavedPreserved _ _›
    b02_forget [bupd_u64 ((MachineRegs.sp $rb0 - 7392#64) + 0x15f0#64),
      bupd_u64 ((MachineRegs.sp $rb0 - 7392#64) + 0x15f8#64), bupd_u64 ((MachineRegs.sp $rb0 - 7392#64) + 0x1600#64)]
    b02_merge_uninit (MachineRegs.sp $rb0 - 7392#64) + 0x15f0#64, 24, [8, 8, 8]
    sep_rw [Entails.of_eq (ptsTo_append_len $secBuf $pref $dhName $prefLen $hpref (by simp [hl_dh]))]))

private theorem bug02_clone_same_5e4_to_758 {Keep : SepProp} {rb0 r3 : MachineRegs}
    {rem pa2 sa2 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqL dqB : Dfrac} {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hopk_none : bundle.preKeyPublic = none)
    (hpa2 : 207872 ≤ pa2) (hsa2 : 32 ≤ sa2)
    (hsp : r3.sp = rb0.sp - 7392#64) (hx2 : r3.x2 = bundlePtr + 0x78#64)
    (hx8 : r3.x8 = (rb0.sp - 7392#64) + 0x288#64) (hx9 : r3.x9 = (rb0.sp - 7392#64) + 0x2c8#64)
    (hx10 : r3.x10 = (rb0.sp - 7392#64) + 0x2f8#64) (hx19 : r3.x19 = sretPtr)
    (hx22 : r3.x22 = (rb0.sp - 7392#64) + 0x80#64) (hx23 : r3.x23 = (rb0.sp - 7392#64) + 0x80#64)
    (hx27 : r3.x27 = (rb0.sp - 7392#64) + 0x2ff#64) (hx29 : r3.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hv0 : r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0)
    (hv1 : r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)
    (hsimd : SimdCsEq rb0 r3)
    (hok : ∀ (kpkClonePtr : BitVec 64) pa2' sa2' (r4 : MachineRegs), let spF := rb0.sp - 7392#64
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      pa2 - 207872 ≤ pa2' → sa2 - 32 ≤ sa2' → r4.sp = spF → r4.x19 = sretPtr →
      r4.x20 = spF + 0x338#64 → r4.x21 = spF + 0x378#64 → r4.x22 = spF + 0x3f8#64 →
      r4.x23 = spF + 0x80#64 → r4.x24 = spF + 0x3d8#64 → r4.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r4 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x758#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spF + 0x5e0#64) 0x3b0 ∗ ptsToUninit (spF + 0x990#64) 32 ∗
          ptsToUninit (spF + 0x9b0#64) 0xc40 ∗ ptsToUninit (spF + 0x15f0#64) 24 ∗
          ptsToUninit (spF + 0x1608#64) 0x648 ∗ ptsToUninit (spF + 0x1c50#64) 16 ∗
          ptsToUninit (spF + 0x1c60#64) 8 ∗ ptsToUninit (spF + 0x1c68#64) 0x18 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa2' sa2' ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x5e4#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spF + 0x288#64) .full baseKp ∗ PublicKeyAt (spF + 0x2c8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spF + 0x2e8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗
        IdentityKeyPairAt (spF + 0x2f8#64) .full ourIk ourIdSk ∗ ptsToUninit (spF + 0x338#64) 0x290 ∗
        ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        m.Heap pa2 sa2 ∗ Keep) post := by
  intro spF
  have hbnds : ((rb0.sp - 7392#64) + 0x428#64).toNat + 33 ≤ 2 ^ 64 ∧
      ((rb0.sp - 7392#64) + 0x338#64).toNat + 64 ≤ 2 ^ 64 ∧
      ((rb0.sp - 7392#64) + 0x378#64).toNat + 64 ≤ 2 ^ 64 ∧
      ((rb0.sp - 7392#64) + 0x3b8#64).toNat + 32 ≤ 2 ^ 64 ∧
      ((rb0.sp - 7392#64) + 0x3d8#64).toNat + 32 ≤ 2 ^ 64 ∧
      ((rb0.sp - 7392#64) + 0x3f8#64).toNat + 32 ≤ 2 ^ 64 :=
    ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨h428_33, h338_64, h378_64, h3b8_32, h3d8_32, h3f8_32⟩
  have hc1568 : mallocPhysCost 1568 ≤ 207872 ∧ mallocSlotsCost 1568 ≤ 32 := ⟨by decide, by decide⟩
  -- `+0x05e4..+0x0758`: `kpkClone`, `is_same_account`, `Bug02Params758`
  b02_enter b02Win05e4, 0x5e4, 0x0, env.hcode, env.hpl.no_veneers, b02Win05e4_ok
  b02_split_uninit spF + 0x5e0#64, 0x16a0,
    [0x180, 16, 16, 0x190, 16, 16, 0x80, 16, 16, 0x600, 16, 16, 16, 16, 0x5e0, 16, 16, 16, 16, 0x650]
  dsimp only [KeyPairAt, IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  sym_open_inv as ⟨h288_64, h288_pub, h288_priv, _, _, h2f8_pub, _⟩
  sep_rw [Entails.of_eq (split32_qpair (spF + 0x288#64) .full baseKp.publicKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spF + 0x288#64) + 32#64) .full baseKp.privateKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair (spF + 0x2c8#64) .full bundle.signedPreKeyPublic.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spF + 0x2f8#64) + 32#64) .full ourIdSk.bytes.toList (by simp))]
  refine reaches_apply_sub (preKeyBundle_ik_kpk m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (rustBoxSlice_1568_lens m.Block (bundlePtr + 0x58#64) dqB hkpk_len) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkSrcPtr, hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne; have _ := hkpk_bnd
  have hunf_ik : IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ⊢
      ⌜(bundlePtr + 0x78#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU128 (bundlePtr + 0x78#64) dqB (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
      ptsToU128 ((bundlePtr + 0x78#64) + 16#64) dqB
        (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)]; exact Entails.rfl
  refine reaches_apply_sub hunf_ik (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨hik_bnd⟩
  let r3' : MachineRegs := { r3 with
    sp := spF, x2 := bundlePtr + 0x78#64, x8 := spF + 0x288#64, x9 := spF + 0x2c8#64,
    x10 := spF + 0x2f8#64, x19 := sretPtr, x22 := spF + 0x80#64, x23 := spF + 0x80#64,
    x27 := spF + 0x2ff#64, x29 := spF + 0x1c80#64,
    simd := { r3.simd with
      v0 := word128OfBytesLE ourIk.publicKey.bytes.toList 0,
      v1 := word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 } }
  have hr3 : r3 = r3' := by
    cases r3 with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
      cases simd; dsimp only [r3'] at *; rw [hsp, hx2, hx8, hx9, hx10, hx19, hx22, hx23, hx27, hx29, hv0, hv1]
  rw [hr3]; dsimp only [r3', spF, Bug02InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x64
  b02_call b02Win05e4, 0x5e4, 0x64, env.hpl.no_veneers, (bug02_rust_no_alloc_shim_ok env)
  have hcsS0 := ‹CalleeSavedPreserved _ _›
  sym_steps to 0x70
  have hpa_1568 : mallocPhysCost 1568 ≤ pa2 := by omega
  have hsa_1568 : mallocSlotsCost 1568 ≤ sa2 := by omega
  b02_call b02Win05e4, 0x5e4, 0x70, env.hpl.no_veneers, (bug02_rust_alloc_ok env pa2 sa2)
  have hcsA0 := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hkpk_cne, _, _, hkpk_cbnd⟩
  sym_branch hcz; · exact False.elim (hkpk_cne (beq_iff_eq.mp hcz))
  sym_steps to 0x84; sym_bind_regs rMc
  have hkpk_bv : BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length = 1568#64 := by rw [hkpk_len]
  have hdst_mc : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
    rw [hkpk_bv]; change rMc.x0.toNat + 1568 ≤ 2 ^ 64; dsimp only [rMc]; omega
  have hsrc_mc : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
    rw [hkpk_bv]; exact hkpk_bnd
  have hlen_mc : bundle.kyberPreKeyPublicRaw.length = (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by
    rw [hkpk_bv, hkpk_len]; rfl
  rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length } (h2 := hkpk_bv.symm)]
  b02_call b02Win05e4, 0x5e4, 0x84, env.hpl.no_veneers, (bug02_memcpy_uninit_ok env dqB bundle.kyberPreKeyPublicRaw)
  have hcsM0 := ‹CalleeSavedPreserved _ _›
  have hfold_ik_src : (ptsToU128 (bundlePtr + 0x78#64) dqB (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
      ptsToU128 (bundlePtr + 0x88#64) dqB (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0)) ⊢
      IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp hik_bnd, emp_sepConj]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      Entails.of_eq (split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)).symm
  have hfold_ourIk : ptsTo ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk.publicKey.bytes.toList ⊢
      IdentityKeyAt ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp h2f8_pub, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_ik_src (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hfold_ourIk (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block localPtr dqL lName lDev) (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_)))
  sym_steps to 0x9c; sym_open_inv as ⟨rDev32, lDev32, hrDev32, hlDev32⟩
  b02_call b02Win05e4, 0x5e4, 0x9c, env.hpl.no_veneers,
    (env.identity_key_same_account_ok ((rb0.sp - 7392#64) + 0x2f8#64) localPtr
      (bundlePtr + 0x78#64) remotePtr .full dqL dqB dqR ourIk lName lDev32 bundle.identityKey rName rDev32)
  have hcsI := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hself_x0⟩
  refine reaches_apply_sub (by simpa only [hlDev32] using protocolAddressOwn_to_cliAddressOwn m.Block localPtr dqL lName lDev32)
    (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (by simpa only [hrDev32] using protocolAddressOwn_to_cliAddressOwn m.Block remotePtr dqR rName rDev32)
      (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 0x58#64) dqB kpkSrcPtr ∗
          ptsToU64 (bundlePtr + 0x60#64) dqB 1568#64 ∗ ptsTo kpkSrcPtr dqB bundle.kyberPreKeyPublicRaw)
          (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw))
        (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ∗
            IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey) (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
          (by sep_frame; exact Entails.rfl) ?_)))
  have h288_j := (split32_qpair ((rb0.sp - 7392#64) + 0x288#64) .full baseKp.publicKey.bytes.toList (by simp)).symm
  have h2a8_j := (split32_qpair ((rb0.sp - 7392#64) + 0x2a8#64) .full baseKp.privateKey.bytes.toList (by simp)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h288_j h2a8_j
  sep_rw [Entails.of_eq h288_j]; sep_rw [Entails.of_eq h2a8_j]
  have hfold_bkp : (ptsTo ((rb0.sp - 7392#64) + 0x288#64) .full baseKp.publicKey.bytes.toList ∗
      ptsTo ((rb0.sp - 7392#64) + 0x2a8#64) .full baseKp.privateKey.bytes.toList) ⊢
      KeyPairAt ((rb0.sp - 7392#64) + 0x288#64) .full baseKp := by
    dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
    rw [pure_eq_emp h288_64, pure_eq_emp h288_pub, pure_eq_emp h288_priv]
    simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_bkp (by sep_frame; exact Entails.rfl) ?_
  dsimp only [IdentityKeyAt]
  b02_forget [bupd_u128 ((rb0.sp - 7392#64) + 0x2c8#64), bupd_u128 ((rb0.sp - 7392#64) + 0x2d8#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x2e8#64), bupd_pubKey ((rb0.sp - 7392#64) + 0x2f8#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0x318#64), bupd_u128 ((rb0.sp - 7392#64) + 0x328#64)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x2c8#64, 0x28, [16, 16, 8]
  b02_split_uninit rb0.sp - 7392#64, 0x80, [0x78, 8]
  b02_repart_uninit (rb0.sp - 7392#64) + 0x2f8#64, 0x2d0, [32, 16, 16, 0x290],
    [0x40, 32, 32, 32, 32, 32, 32, 32, 8, 8, 1, 32, 1, 0x17e]
  refine reaches_apply_sub (preKeyBundle_opk m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  have hopk_open_src : OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic ⊢
      ∃ₛ opkPad, ⌜(bundlePtr + 0x9c#64).toNat + 33 ≤ 2 ^ 64 ∧ opkPad.length = 32⌝ ∗
        ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗ ptsTo ((bundlePtr + 0x9c#64) + 1#64) dqB opkPad := by
    rw [hopk_none]; exact Entails.rfl
  refine reaches_apply_sub hopk_open_src (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨opkPad, hopkBnd, hlOpkPad⟩
  sym_steps to 0x174; sym_bind_regs r4
  have hfold_opk_src : (ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗ ptsTo ((bundlePtr + 0x9c#64) + 1#64) dqB opkPad) ⊢
      OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic := by
    rw [hopk_none]; exact fold_opk_none (bundlePtr + 0x9c#64) dqB hopkBnd hlOpkPad
  refine reaches_apply_sub hfold_opk_src
    (by rw [show (bundlePtr + 0x9c#64) + 1#64 = bundlePtr + 0x9d#64 by bv_omega]; sep_frame; exact Entails.rfl)
    (reaches_apply_sub (sepImp_mp_swap (OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic)
        (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_materialize_uninit ((rb0.sp - 7392#64) + 0x429#64) 32 (by sep_frame; exact Entails.rfl) fun stPad hstPad => ?_
  have hfold_opk_dst : (ptsToU8 ((rb0.sp - 7392#64) + 0x428#64) .full 0#8 ∗ ptsTo ((rb0.sp - 7392#64) + 0x429#64) .full stPad) ⊢
      OptPublicKeyAt ((rb0.sp - 7392#64) + 0x428#64) .full bundle.preKeyPublic := by
    rw [hopk_none]; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      fold_opk_none ((rb0.sp - 7392#64) + 0x428#64) .full h428_33 hstPad
  have hfold_p338 : (ptsTo ((rb0.sp - 7392#64) + 0x338#64) .full
        (leBytes128 (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ++
         leBytes128 (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x358#64) .full
        (leBytes128 (word128OfBytesLE ourIdSk.bytes.toList 0) ++
         leBytes128 (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0))) ⊢
      IdentityKeyPairAt ((rb0.sp - 7392#64) + 0x338#64) .full ourIk ourIdSk := by
    dsimp only [IdentityKeyPairAt]
    have h := fold_kp_qpair ((rb0.sp - 7392#64) + 0x338#64) ourIk.publicKey ourIdSk h338_64
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  have hfold_p378 := fold_kp_qpair ((rb0.sp - 7392#64) + 0x378#64) baseKp.publicKey baseKp.privateKey h378_64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_p378
  refine reaches_apply_sub hfold_opk_dst (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hfold_p338 (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub hfold_p378 (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (fold_pk_qpair ((rb0.sp - 7392#64) + 0x3b8#64) bundle.identityKey.publicKey h3b8_32) (by sep_frame; exact Entails.rfl)
          (reaches_apply_sub (fold_pk_qpair ((rb0.sp - 7392#64) + 0x3d8#64) bundle.signedPreKeyPublic h3d8_32) (by sep_frame; exact Entails.rfl)
            (reaches_apply_sub (fold_pk_qpair ((rb0.sp - 7392#64) + 0x3f8#64) bundle.signedPreKeyPublic h3f8_32) (by sep_frame; exact Entails.rfl) ?_)))))
  b02_forget [bupd_u128 ((rb0.sp - 7392#64) + 0x760#64), bupd_u128 ((rb0.sp - 7392#64) + 0x770#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0x910#64), bupd_u128 ((rb0.sp - 7392#64) + 0x920#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0x9b0#64), bupd_u128 ((rb0.sp - 7392#64) + 0x9c0#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0xfd0#64), bupd_u128 ((rb0.sp - 7392#64) + 0xfe0#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0xff0#64), bupd_u128 ((rb0.sp - 7392#64) + 0x1000#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0x15f0#64), bupd_u128 ((rb0.sp - 7392#64) + 0x1600#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0x1610#64), bupd_u128 ((rb0.sp - 7392#64) + 0x1620#64)]
  b02_repart_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0,
    [0x180, 16, 16, 0x190, 16, 16, 0x80, 16, 16, 0x600, 16, 16, 16, 16, 0x5e0, 16, 16, 16, 16, 0x650],
    [0x3b0, 32, 0xc40, 24, 0x648, 16, 8, 0x18]
  have hss_tr : BitVec.truncate 8 (if isSameAccountBool ourIk lName bundle.identityKey rName = true then 1#64 else 0#64) =
      if isSameAccountBool ourIk lName bundle.identityKey rName = true then 1#8 else 0#8 := by
    cases isSameAccountBool ourIk lName bundle.identityKey rName <;> rfl
  rw [hself_x0, hss_tr]
  have hb64 : rMc.x0.toNat + 1568 ≤ 2 ^ 64 := by dsimp only [rMc]; omega
  have hfold_params :
      (KeyPairAt ((rb0.sp - 7392#64) + 0x288#64) .full baseKp ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x2c8#64) 0x28 ∗
       OptPreKeyIdAt ((rb0.sp - 7392#64) + 0x2f0#64) .full bundle.preKeyId ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x2f8#64) 0x40 ∗
       IdentityKeyPairAt ((rb0.sp - 7392#64) + 0x338#64) .full ourIk ourIdSk ∗
       KeyPairAt ((rb0.sp - 7392#64) + 0x378#64) .full baseKp ∗
       IdentityKeyAt ((rb0.sp - 7392#64) + 0x3b8#64) .full bundle.identityKey ∗
       PublicKeyAt ((rb0.sp - 7392#64) + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
       PublicKeyAt ((rb0.sp - 7392#64) + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x418#64) .full rMc.x0 ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x420#64) .full 1568#64 ∗
       OptPublicKeyAt ((rb0.sp - 7392#64) + 0x428#64) .full bundle.preKeyPublic ∗
       ptsToU8 ((rb0.sp - 7392#64) + 0x449#64) .full
         (if isSameAccountBool ourIk lName bundle.identityKey rName = true then 1#8 else 0#8) ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x44a#64) 0x17e ∗
       ptsTo rMc.x0 .full bundle.kyberPreKeyPublicRaw ∗ m.Block rMc.x0 1568) ⊢
      Bug02Params758 m (rb0.sp - 7392#64) rMc.x0 ourIk ourIdSk baseKp bundle
        (isSameAccountBool ourIk lName bundle.identityKey rName) := by
    dsimp only [Bug02Params758]; rw [pure_eq_emp ⟨hkpk_cne, hb64⟩, emp_sepConj]; sep_perm
  refine reaches_apply_sub hfold_params (by dsimp only [IdentityKeyAt]; sep_frame; exact Entails.rfl) ?_
  b02_exit ctx 0x758#64
  exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals]; sep_perm)
    (hok rMc.x0 (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) r4
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsS0) hcsA0) hcsM0) hcsI))

private theorem bug02_dh123_758_to_b64 {Keep : SepProp} {rb0 r4 : MachineRegs}
    {rem pa2' sa2' : Nat} {post : BitVec 64 → SepProp}
    (sretPtr kpkClonePtr : BitVec 64) (baseKp : KeyPair) (bundle : PreKeyBundleData)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (selfS : Bool)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem) (hopk_none : bundle.preKeyPublic = none)
    (hdh1 : (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList ≠ List.replicate 32 0#8)
    (hdh2 : (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList ≠ List.replicate 32 0#8)
    (hdh3 : (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList ≠ List.replicate 32 0#8)
    (hpa2' : 831488 ≤ pa2') (hsa2' : 128 ≤ sa2')
    (hsp : r4.sp = rb0.sp - 7392#64) (hx19 : r4.x19 = sretPtr)
    (hx20 : r4.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : r4.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx22 : r4.x22 = (rb0.sp - 7392#64) + 0x3f8#64) (hx23 : r4.x23 = (rb0.sp - 7392#64) + 0x80#64)
    (hx24 : r4.x24 = (rb0.sp - 7392#64) + 0x3d8#64) (hx29 : r4.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hsimd : SimdCsEq rb0 r4)
    (hok : ∀ (secBuf : BitVec 64) pa3 sa3 (r7 : MachineRegs), let spF := rb0.sp - 7392#64
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
      let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 → pa2' - 831488 ≤ pa3 → sa2' - 128 ≤ sa3 →
      r7.sp = spF → r7.x19 = sretPtr → r7.x20 = spF + 0x338#64 → r7.x21 = spF + 0x378#64 →
      r7.x22 = spF + 0x3f8#64 → r7.x23 = spF + 0x80#64 → r7.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r7 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xb64#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
          Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spF + 0x5e0#64) 0x1670 ∗
          ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c68#64) 0x18 ∗
          ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
          m.Heap pa3 sa3 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x758#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x5e0#64) 0x3b0 ∗ ptsToUninit (spF + 0x990#64) 32 ∗
        ptsToUninit (spF + 0x9b0#64) 0xc40 ∗ ptsToUninit (spF + 0x15f0#64) 24 ∗
        ptsToUninit (spF + 0x1608#64) 0x648 ∗ ptsToUninit (spF + 0x1c50#64) 16 ∗
        ptsToUninit (spF + 0x1c60#64) 8 ∗ ptsToUninit (spF + 0x1c68#64) 0x18 ∗ m.Heap pa2' sa2' ∗ Keep) post := by
  intro spF
  have h990_32 : ((rb0.sp - 7392#64) + 0x990#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have h398_32 : ((rb0.sp - 7392#64) + 0x398#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hc192 : mallocPhysCost 192 ≤ 207872 ∧ mallocSlotsCost 192 ≤ 32 := ⟨by decide, by decide⟩
  have hc32 : mallocPhysCost 32 ≤ 207872 ∧ mallocSlotsCost 32 ≤ 32 := ⟨by decide, by decide⟩
  refine reaches_apply_sub (params758_dh_lens m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  b02_enter b02Win0758, 0x758, 0x0, env.hcode, env.hpl.no_veneers, b02Win0758_ok
  rw [regs_eq_of_fields r4 { r4 with
      sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64,
      x22 := spF + 0x3f8#64, x23 := spF + 0x80#64, x24 := spF + 0x3d8#64, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  b02_call b02Win0758, 0x758, 0x0, env.hpl.no_veneers, (bug02_rust_no_alloc_shim_ok env)
  have hcsS := ‹CalleeSavedPreserved _ _›
  sym_steps to 0xc
  have hpa_192 : mallocPhysCost 192 ≤ pa2' := by omega
  have hsa_192 : mallocSlotsCost 192 ≤ sa2' := by omega
  b02_call b02Win0758, 0x758, 0xc, env.hpl.no_veneers, (bug02_rust_alloc_ok env pa2' sa2')
  have hcsA := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hsec_ne, _, _, hsec_bnd⟩
  sym_branch hsz; · exact False.elim (hsec_ne (beq_iff_eq.mp hsz))
  sym_bind_regs rAlloc; set secBuf := rAlloc.x0
  have hsec_bnd64 : secBuf.toNat + 192 ≤ 2 ^ 64 := Nat.le_trans hsec_bnd (by decide)
  b02_split_uninit secBuf, 192, [32, 32, 32, 32, 64]
  sym_steps to 0x44
  have hff32 : ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
      leBytes128 0xffffffffffffffffffffffffffffffff#128) = ptsTo secBuf .full (List.replicate 32 0xff#8) := rfl
  sep_rw [Entails.of_eq hff32]
  let paA := pa2' - mallocPhysCost 192; let saA := sa2' - mallocSlotsCost 192
  have hpaA : mallocPhysCost 32 ≤ paA := by dsimp only [paA]; omega
  have hsaA : mallocSlotsCost 32 ≤ saA := by dsimp only [saA]; omega
  b02_dh_round env, rb0, m, secBuf, rAlloc, hsec_bnd64, b02Win0758, 0x758, 0x44, 0xa4, 0xbc,
    ((rb0.sp - 7392#64) + 0x358#64), ((rb0.sp - 7392#64) + 0x3d8#64),
    ourIdSk, bundle.signedPreKeyPublic, paA, saA, paB, saB, hdh1,
    (List.replicate 32 0xff#8), 32, rfl, dh1, hcs1, hcsM1, hcsD1
  sym_steps to 0xf8; b02_exit ctx 0x850#64
  b02_enter b02Win0850, 0x850, 0x0, env.hcode, env.hpl.no_veneers, b02Win0850_ok
  b02_split_uninit (rb0.sp - 7392#64) + 0x990#64, 32, [16, 16]
  have h398_open : PrivateKeyAt ((rb0.sp - 7392#64) + 0x398#64) .full baseKp.privateKey ⊢
      ptsTo ((rb0.sp - 7392#64) + 0x398#64) .full baseKp.privateKey.bytes.toList :=
    AtomSep.sepConj_elim_right _ _
  refine reaches_apply_sub h398_open (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7392#64) + 0x398#64) .full baseKp.privateKey.bytes.toList (by simp))]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x24
  have h398_b := (split32_qpair ((rb0.sp - 7392#64) + 0x398#64) .full baseKp.privateKey.bytes.toList (by simp)).symm
  have h990_b := (split32_qpair ((rb0.sp - 7392#64) + 0x990#64) .full baseKp.privateKey.bytes.toList (by simp)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h398_b h990_b
  sep_rw [Entails.of_eq h398_b]; sep_rw [Entails.of_eq h990_b]
  have hfold_sk : ∀ p : BitVec 64, p.toNat + 32 ≤ 2 ^ 64 →
      ptsTo p .full baseKp.privateKey.bytes.toList ⊢ PrivateKeyAt p .full baseKp.privateKey := fun p hp => by
    dsimp only [PrivateKeyAt]; rw [pure_eq_emp hp, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub (hfold_sk ((rb0.sp - 7392#64) + 0x990#64) h990_32) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (hfold_sk ((rb0.sp - 7392#64) + 0x398#64) h398_32) (by sep_frame; exact Entails.rfl) ?_)
  have hpaB : mallocPhysCost 32 ≤ paB := by dsimp only [paB, paA]; omega
  have hsaB : mallocSlotsCost 32 ≤ saB := by dsimp only [saB, saA]; omega
  b02_dh_round env, rb0, m, secBuf, rAlloc, hsec_bnd64, b02Win0850, 0x850, 0x24, 0x88, 0xa0,
    ((rb0.sp - 7392#64) + 0x990#64), ((rb0.sp - 7392#64) + 0x3b8#64),
    baseKp.privateKey, bundle.identityKey.publicKey, paB, saB, paC, saC, hdh2,
    (List.replicate 32 0xff#8 ++ dh1), 64, (by simp [dh1]), dh2, hcs2, hcsM2, hcsD2
  sym_steps to 0x110; b02_exit ctx 0x960#64
  b02_enter b02Win0960, 0x960, 0x0, env.hcode, env.hpl.no_veneers, b02Win0960_ok
  sym_steps to 0x10
  have hpaC : mallocPhysCost 32 ≤ paC := by dsimp only [paC, paB, paA]; omega
  have hsaC : mallocSlotsCost 32 ≤ saC := by dsimp only [saC, saB, saA]; omega
  b02_dh_round env, rb0, m, secBuf, rAlloc, hsec_bnd64, b02Win0960, 0x960, 0x10, 0x78, 0x90,
    ((rb0.sp - 7392#64) + 0x990#64), ((rb0.sp - 7392#64) + 0x3d8#64),
    baseKp.privateKey, bundle.signedPreKeyPublic, paC, saC, pa3, sa3, hdh3,
    (List.replicate 32 0xff#8 ++ dh1 ++ dh2), 96, (by simp [dh1, dh2]), dh3, hcs3, hcsM3, hcsD3
  b02_forget [bupd_privKey ((rb0.sp - 7392#64) + 0x990#64)]
  have hopk_open : OptPublicKeyAt ((rb0.sp - 7392#64) + 0x428#64) .full bundle.preKeyPublic ⊢
      ∃ₛ opkPad, ⌜((rb0.sp - 7392#64) + 0x428#64).toNat + 33 ≤ 2 ^ 64 ∧ opkPad.length = 32⌝ ∗
        ptsToU8 ((rb0.sp - 7392#64) + 0x428#64) .full 0#8 ∗
        ptsTo (((rb0.sp - 7392#64) + 0x428#64) + 1#64) .full opkPad := by
    rw [hopk_none]; exact Entails.rfl
  refine reaches_apply_sub hopk_open (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨opkPad, hopkBnd, hlOpkPad⟩
  sym_steps to 0x204; sym_bind_regs rOut
  have hfold_opk : (ptsToU8 ((rb0.sp - 7392#64) + 0x428#64) .full 0#8 ∗
      ptsTo (((rb0.sp - 7392#64) + 0x428#64) + 1#64) .full opkPad) ⊢
      OptPublicKeyAt ((rb0.sp - 7392#64) + 0x428#64) .full bundle.preKeyPublic := by
    rw [hopk_none]; exact fold_opk_none ((rb0.sp - 7392#64) + 0x428#64) .full hopkBnd hlOpkPad
  refine reaches_apply_sub hfold_opk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (PrivateKeyAt ((rb0.sp - 7392#64) + 0x358#64) .full ourIdSk ∗
        PrivateKeyAt ((rb0.sp - 7392#64) + 0x398#64) .full baseKp.privateKey ∗
        PublicKeyAt ((rb0.sp - 7392#64) + 0x3b8#64) .full bundle.identityKey.publicKey ∗
        PublicKeyAt ((rb0.sp - 7392#64) + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
        OptPublicKeyAt ((rb0.sp - 7392#64) + 0x428#64) .full bundle.preKeyPublic)
      (Bug02Params758 m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by sep_frame; exact Entails.rfl) ?_
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x1670, [0x3b0, 32, 0xc40, 24, 0x648]
  have hlen128 : ptsTo ((rb0.sp - 7392#64) + 0x1c60#64) .full
      (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) + 96#64)) =
      ptsToU64 ((rb0.sp - 7392#64) + 0x1c60#64) .full 128#64 := rfl
  sep_rw [Entails.of_eq hlen128]; b02_exit ctx 0xb64#64
  have hsimdOut : SimdCsEq rb0 rOut :=
    simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs
      (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs
        (simdCsEq_of_cs hsimd hcsS) hcsA) hcs1) hcsM1) hcsD1) hcs2) hcsM2) hcsD2) hcs3) hcsM3) hcsD3
  exact Reaches.mono_pre (by sep_perm)
    (hok secBuf pa3 sa3 rOut hsec_ne hsec_bnd64 (by dsimp only [pa3, paC, paB, paA]; omega)
      (by dsimp only [sa3, saC, saB, saA]; omega) rfl rfl rfl rfl rfl rfl rfl hsimdOut)

end Private

/-! ## 7. Public Combined Stages 1–2 Theorem (`+0x0000..+0x0b64`) -/

/-- Steps `Bug02`'s mutated `initiate` from entry (`+0x0000`) through pre-checks
(`is_trusted_identity`, SPK/KPK sigs, `load_session = Ok(None)`), `baseKp`, `get_identity_key_pair`,
`kpkClone`, `is_same_account`, `Bug02Params758`, `192`-byte `secrets` alloc, and DH1–DH3,
arriving at `+0x0b64`. -/
theorem bug02_initiate_to_b64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Out : SepProp} {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    {dqR dqL dqB dqFs dqTape dqSp : Dfrac} {entries : FsPath → Option FsEntry}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges}
    (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = remotePtr) (hx1 : rb0.x1 = localPtr)
    (hx2 : rb0.x2 = sessPtr) (hx3 : rb0.x3 = pl.atomAddr sessionStoreVtAtom.id)
    (hx4 : rb0.x4 = idPtr) (hx5 : rb0.x5 = pl.atomAddr identityStoreVtAtom.id)
    (hx6 : rb0.x6 = bundlePtr) (hx7 : rb0.x7 = 0#64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180)
    (hspk_sig : bundle.signedPreKeySig.length < 2 ^ 61)
    (hkpk_sig : bundle.kyberPreKeySig.length < 2 ^ 61)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hopk_none : bundle.preKeyPublic = none)
    (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hsdb : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hspk : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize
      bundle.signedPreKeySig = true)
    (hkpk : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw)
      bundle.kyberPreKeySig = true)
    (hsess : evalLoadSession sops.sessDec entries chSess rName rDev = some none)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hdh1 : (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList ≠ List.replicate 32 0#8)
    (hdh2 : let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
      (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList ≠ List.replicate 32 0#8)
    (hdh3 : let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
      (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList ≠ List.replicate 32 0#8)
    (hpa0 : 1871968 + sops.pollPhys + sops.sessPollPhys + sops.keyPollPhys ≤ pa0)
    (hsa0 : 320 + sops.pollSlots + sops.sessPollSlots + sops.keyPollSlots ≤ sa0)
    (hok : ∀ (kpkClonePtr secBuf : BitVec 64) pa3 sa3 (r7 : MachineRegs),
      let spF := rb0.sp - 7392#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
      let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
      let np1 := nextPtr + BitVec.ofNat 64 (min tape.length 32)
      let tape1 := tape.drop 32
      7392 ≤ rb0.sp.toNat → secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      pa0 - (1871968 + sops.pollPhys + sops.sessPollPhys + sops.keyPollPhys) ≤ pa3 →
      sa0 - (320 + sops.pollSlots + sops.sessPollSlots + sops.keyPollSlots) ≤ sa3 →
      r7.sp = spF → r7.x19 = sretPtr → r7.x20 = spF + 0x338#64 → r7.x21 = spF + 0x378#64 →
      r7.x22 = spF + 0x3f8#64 → r7.x23 = spF + 0x80#64 → r7.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r7 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xb64#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x78 ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x118#64) .full [] none ∗
          Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x1670 ∗
          ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c68#64) 0x18 ∗
          SavedRegs96 (spF + 0x1c80#64) rb0 ∗ ptsTo secBuf .full secPrefix ∗
          ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          openatCap ∗ fsEntries dqFs entries ∗ CoinsState pl dqTape np1 tape1 ∗ m.Heap pa3 sa3)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out)) :
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 7392) ∗ ptsToUninit sretPtr 48 ∗
        ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        openatCap ∗ fsEntries dqFs entries ∗ CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  apply Reaches.assert_pure (φ := 7392 ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hf_le
  have hspF_al : (rb0.sp - 7392#64).toNat % 16 = 0 := by bv_omega
  have h15f0_al : ((rb0.sp - 7392#64) + 0x15f0#64).toNat % 8 = 0 := by bv_omega
  have h15f0_48 : ((rb0.sp - 7392#64) + 0x15f0#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hc32 : mallocPhysCost 32 = 132608 ∧ mallocSlotsCost 32 = 32 := ⟨by decide, by decide⟩
  have hpa32 : mallocPhysCost 32 ≤ pa0 := by omega
  have hsa32 : mallocSlotsCost 32 ≤ sa0 := by omega
  refine reaches_pers_extract (bug02_vt_is_trusted_id env) ?_; sym_open_inv
  refine reaches_with_b02Sub_entry env.hcode env.hpl.no_veneers (by sep_frame; exact Entails.rfl) fun _ _ => ?_
  rw [regs_eq_of_fields rb0 ({ rb0 with
      x0 := remotePtr, x1 := localPtr, x2 := sessPtr, x3 := pl.atomAddr sessionStoreVtAtom.id,
      x4 := idPtr, x5 := pl.atomAddr identityStoreVtAtom.id, x6 := bundlePtr, x7 := 0#64, x8 := sretPtr })
    (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h4 := hx4) (h5 := hx5) (h6 := hx6) (h7 := hx7) (h8 := hx8)]
  (conv => arg 3; rw [show rem + 7392 = 7392 + rem by omega])
  sym_stack_alloc 7392
  b02_split_uninit rb0.sp - 7392#64, 7392, [0x80, 0x98, 0x4b0, 0x18, 0x16a0, 0x60]
  sym_steps to 0x94; sym_step; sym_bind_regs rCall0
  b02_forget [bupd_u64 (rb0.sp - 7392#64), bupd_raw ((rb0.sp - 7392#64) + 0x5a8#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0xc80#64)]
  b02_merge_uninit rb0.sp - 7392#64, 0x80, [8, 0x78]
  b02_repart_uninit (rb0.sp - 7392#64) + 0x118#64, 0x4b0, [0x490, 2, 0x1e], [0x498, 16, 8]
  b02_repart_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [0x6a0, 8, 0xff8], [0x1010, 48, 0x660]
  have hrC0_sp : rCall0.sp = rb0.sp - 7392#64 := by dsimp only [rCall0]; bv_omega
  have hrC0_29 : rCall0.x29 = (rb0.sp - 7392#64) + 0x1c80#64 := by dsimp only [rCall0]; bv_omega
  refine b02_blr (rb := rCall0) (cap := rem) (nextPc := _ + 0x98#64)
    (AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _)
      (env.hs.is_trusted_id_ok idPtr remotePtr (bundlePtr + 0x78#64) 0#8 pa0 sa0))
    (by rw [hrC0_sp]; exact hspF_al) rfl (by dsimp [isTrustedIdentitySpec]; omega)
    (by dsimp only [isTrustedIdentitySpec]
        rw [hrC0_sp, pure_eq_emp ⟨rfl, rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun r1 hcs1 => ?_
  rw [hrC0_sp]; dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract env.hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (preKeyBundleOwn_as_ik m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1 ({ r1 with
      sp := rb0.sp - 7392#64, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id,
      x19 := sretPtr, x29 := (rb0.sp - 7392#64) + 0x1c80#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq.trans hrC0_29) (hsp := hcs1.sp_eq.trans hrC0_sp)]
  sym_steps to 0xb0; sym_step; sym_bind_regs rPoll0
  refine b02_blr (rb := rPoll0) (cap := rem) (nextPc := _ + 0xb4#64)
    (AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _)
      (env.hs.poll_is_trusted_id_ok ((rb0.sp - 7392#64) + 0x15f0#64) r1.x0 idPtr remotePtr
        (bundlePtr + 0x78#64) 0#8 .full dqR dqB dqFs entries chIdPeers rName rDev
        bundle.identityKey (pa0 - mallocPhysCost 32) (sa0 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [show rPoll0.sp = rb0.sp - 7392#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_48, hid_80, hrn_len, hv_peers, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun r2 hcs2 => ?_
  rw [show rPoll0.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  refine reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey)
      (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_
  rw [shiftAtomPl_atomAddr_ne pl bug02InitiateAtom.id b02Win0000.id
    CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId 0 (by decide)]
  have hfold_init :
      (ptsTo ((rb0.sp - 7392#64) + 0x90#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
       ptsToU32 ((rb0.sp - 7392#64) + 0x88#64) .full 0#32 ∗
       ptsTo ((rb0.sp - 7392#64) + 0xa0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
       ptsTo ((rb0.sp - 7392#64) + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
       ptsTo ((rb0.sp - 7392#64) + 0xe0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x80#64) .full 0#64 ∗
       ptsTo ((rb0.sp - 7392#64) + 0xb0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
       ptsTo ((rb0.sp - 7392#64) + 0xc0#64) .full (leBytes64 bundlePtr ++ leBytes64 (((rb0.sp - 7392#64) + 0x1c80#64) - 0x11#64)) ∗
       ptsTo ((rb0.sp - 7392#64) + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 (((rb0.sp - 7392#64) + 0x1c80#64) - 0x11#64)) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x110#64) .full (bundlePtr + 0x78#64) ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x8c#64) 4) ⊢
      Bug02InitiateLocals pl (rb0.sp - 7392#64) remotePtr localPtr sessPtr idPtr bundlePtr := by
    rw [show ((rb0.sp - 7392#64) + 0x1c80#64) - 0x11#64 = (rb0.sp - 7392#64) + 0x1c6f#64 by bv_omega]
    dsimp only [Bug02InitiateLocals]; sep_perm
  have hfold_waker :
      (ptsToU64 ((rb0.sp - 7392#64) + 0x5c8#64) .full (pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x5d0#64) .full (pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x5d8#64) .full 0#64) ⊢ Bug02WakerSlots pl (rb0.sp - 7392#64) := Entails.rfl
  have hfold_saved :
      (ptsTo ((rb0.sp - 7392#64) + 0x1c80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x1c90#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x1ca0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x1cb0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x1cc0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo ((rb0.sp - 7392#64) + 0x1cd0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 := by
    dsimp only [SavedRegs96]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hfold_init
    (by rw [show rb0.sp - 96#64 = (rb0.sp - 7392#64) + 0x1c80#64 by bv_omega]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (reaches_apply_sub hfold_waker (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub hfold_saved (by sep_frame; exact Entails.rfl) ?_))
  rw [hpeer]; dsimp only [Option.map, PollReadyBoolResultOwn]; sym_open_inv as ⟨tail39, _, hl39⟩
  let bsT : List (BitVec 8) := 1#8 :: tail39; have hlT : bsT.length = 40 := by simp [bsT, hl39]
  have hjoinT : (ptsToU8 (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full 1#8 ∗
      ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 9#64) .full tail39) =
      ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full bsT := by
    dsimp only [ptsToU8, bsT]
    have h := ptsTo_append_len (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) [1#8] tail39 1 rfl (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h
  sep_rw [Entails.of_eq hjoinT]
  sep_rw [Entails.of_eq (split_ptsTo_40_5x64 (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) hlT)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; b02_rw_cs rPoll0 hcs2
  sym_steps to 0x100; b02_exit ctx 0x100#64
  b02_enter b02Win0100, 0x100, 0x0, env.hcode, env.hpl.no_veneers, b02Win0100_ok
  refine reaches_pers_extract (Entails.trans (AtomSep.sepConj_elim_right _ _) env.hs.vt_is_trusted_id) ?_
  dsimp only [DynFutureVtableLoaded]; sym_open_inv
  sym_steps to 0x20; sym_bind_regs rPreD
  refine b02_opt_drop_x20 (rb := rPreD) (rem := rem) 0x20
    (AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _) env.hs.fut_drop_noop_ok) hspF_al rfl
    (by assumption) (by decide) (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7392#64 from rfl]
  refine reaches_forget_boxed32Trust r1.x0 idPtr remotePtr (bundlePtr + 0x78#64) 0#8 1#8
    (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne; b02_rw_cs rPreD hcsD; sym_steps to 0x3c
  b02_call b02Win0100, 0x100, 0x3c, env.hpl.no_veneers, (bug02_dealloc_ok env r1.x0 32 paT saT)
  have hcsF := ‹CalleeSavedPreserved _ _›
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_refl rb0) hcs1) hcs2
  b02_forget [bupd_u64 ((rb0.sp - 7392#64) + 0x5b0#64), bupd_u64 ((rb0.sp - 7392#64) + 0x5b8#64),
    b02_bupd_poll48_5x64 ((rb0.sp - 7392#64) + 0x15f0#64) hlT]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x118#64, 0x4b0, [0x498, 8, 8, 8]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [0x1010, 48, 0x660]
  sym_steps to 0x4c
  have hbit0 : (word64OfBytesLE bsT 0).getLsbD 0 = true := by
    have htr : (word64OfBytesLE bsT 0).toNat % 256 = (1#8).toNat := by
      simpa only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] using
        congrArg BitVec.toNat (word64_truncate8_cons 1#8 (rest := tail39) (by dsimp only [bsT] at hlT; omega))
    unfold BitVec.getLsbD; rw [Nat.testBit_zero]; simp at htr ⊢; omega
  sym_branch htbz; sym_bind_regs rSig; b02_exit ctx 0x150#64
  have hpaT' : pa0 - (200000 + sops.pollPhys) ≤ paT := by omega
  have hsaT' : sa0 - (32 + sops.pollSlots) ≤ saT := by omega
  refine Reaches.mono_pre (by sep_perm)
    (bug02_verify_load_150_to_3a8 (rb0 := rb0) (rb := rSig) (rem := rem) (pa := paT) (sa := saT)
      (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (entries := entries) (rName := rName) (rDev := rDev)
      (chSess := chSess) (bundle := bundle)
      (Frame := ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        CoinsState pl dqTape nextPtr tape)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr env hsp0 hf_le (by omega) hrn_len
      hspk_sig hkpk_sig hkpk_len hv_sess hsdb hspk hkpk hsess
      (by omega) (by omega) rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD) hcsF)
      fun pa1 sa1 rL hpa1 hsa1 hspL hx0L hx1L hx19L hx21L hx23L hx29L hv0L hsimdL => ?_)
  have hcpa1 := sub_step rfl hpaT' hpa1; have hcsa1 := sub_step rfl hsaT' hsa1
  have hpa1_lo : 1171968 + sops.keyPollPhys ≤ pa1 := le_sub_of_le (by omega) hpa0 hcpa1
  have hsa1_lo : 192 + sops.keyPollSlots ≤ sa1 := le_sub_of_le (by omega) hsa0 hcsa1
  refine Reaches.mono_pre (by sep_perm)
    (bug02_stage2a_3a8_to_5e4 (rb0 := rb0) (r1 := rL) (rem := rem) (pa1 := pa1) (sa1 := sa1)
      (dqB := dqB) (dqOwn := .full) (dqFs := dqFs) (dqTape := dqTape)
      (Keep := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
        SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr bundle tape ourIk ourIdSk env hsp0 hf_le (by omega)
      hv_idkp hidkp (by omega) (by omega)
      hspL hx0L hx1L hx19L hx21L hx23L hx29L hv0L hsimdL
      fun pa2 sa2 r3 hpa2 hsa2 hsp3 hx2_3 hx8_3 hx9_3 hx10_3 hx19_3 hx22_3 hx23_3 hx27_3 hx29_3 hv0_3 hv1_3 hsimd3 => ?_)
  have hcpa2 := sub_step rfl hcpa1 hpa2; have hcsa2 := sub_step rfl hcsa1 hsa2
  have hpa2_lo : 1039360 ≤ pa2 := le_sub_of_le (by omega) hpa0 hcpa2
  have hsa2_lo : 160 ≤ sa2 := le_sub_of_le (by omega) hsa0 hcsa2
  refine Reaches.mono_pre (by sep_perm)
    (bug02_clone_same_5e4_to_758 (rb0 := rb0) (r3 := r3) (rem := rem) (pa2 := pa2) (sa2 := sa2)
      (dqR := dqR) (dqL := dqL) (dqB := dqB) (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev)
      (Keep := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
        Bug02WakerSlots pl (rb0.sp - 7392#64) ∗ SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗
        ptsToU32 rb0.sp dqSp 0#32 ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsEntries dqFs entries ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop 32))
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      (initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32))
      bundle ourIk ourIdSk env hsp0 hf_le (by omega) hkpk_len hopk_none (by omega) (by omega)
      hsp3 hx2_3 hx8_3 hx9_3 hx10_3 hx19_3 hx22_3 hx23_3 hx27_3 hx29_3 hv0_3 hv1_3 hsimd3
      fun kpkClonePtr pa2' sa2' r4 hpa2' hsa2' hsp4 hx19_4 hx20_4 hx21_4 hx22_4 hx23_4 hx24_4 hx29_4 hsimd4 => ?_)
  have hcpa2' := sub_step rfl hcpa2 hpa2'; have hcsa2' := sub_step rfl hcsa2 hsa2'
  refine Reaches.mono_pre (by sep_perm)
    (bug02_dh123_758_to_b64 (rb0 := rb0) (r4 := r4) (rem := rem) (pa2' := pa2') (sa2' := sa2')
      sretPtr kpkClonePtr (initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32))
      bundle ourIk ourIdSk (isSameAccountBool ourIk lName bundle.identityKey rName)
      env hsp0 hf_le (by omega) hopk_none hdh1 hdh2 hdh3
      (le_sub_of_le (by omega) hpa0 hcpa2') (le_sub_of_le (by omega) hsa0 hcsa2')
      hsp4 hx19_4 hx20_4 hx21_4 hx22_4 hx23_4 hx24_4 hx29_4 hsimd4
      fun secBuf pa3 sa3 r7 hsec_ne hsec_bnd hpa3 hsa3
          hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7 =>
        Reaches.mono_pre (by sep_perm)
          (hok kpkClonePtr secBuf pa3 sa3 r7 hf_le hsec_ne hsec_bnd
            (sub_step (by omega) hcpa2' hpa3) (sub_step (by omega) hcsa2' hsa3)
            hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7))

end BugInjection.Proofs.Computational.Bug02.Initiate1

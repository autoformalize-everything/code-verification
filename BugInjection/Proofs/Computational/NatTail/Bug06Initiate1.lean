/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.InitiateHelpers -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.HandshakeInitiate1
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `Natural/Bug06` Mutated `initiate` Front Half (`0x000..0xaf4`) (`NatTail.Bug06Initiate1`)

Defines the `CliHrmLoadedCtx`-free placement/context predicates (`Bug06InitPlacement`,
`Bug06InitCtx`), happy-path domain/evaluator (`bug06InitDom`, `bug06InitEval`), shared epilogue
(`bug06_epilogue_258`), and proves the front half (`0x000..0xaf4`: prechecks without Kyber sig
check, `baseKp`, `get_identity_key_pair`, `kpkClone`, `is_same_account`, `stage_params`,
`secBuf`, and `dh1..dh3` with `opk = none`) of the patched `libsignal_cli_handshake::initiate`
compiled under `natural-06-bundle-missing-kyber-sig-check`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug06Initiate1

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow Reaches
  emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists sepExists_intro sepExists_elim pure_sepConj_intro_left
  pure_sepConj_elim_left sepImp_mp bupd_intro ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey
)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  listNatSum UninitSegments ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustBoxSliceOwn RustVecVecU8Own
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
  ProtoSessionData OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsPlacement CoinsCodeCtx CoinsState coinsDraw coinsDraw_fst_length
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt OptPublicKeyAt
  PreKeyBundleData PreKeyBundleOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  spqrInitialStateRes
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom isTrustedIdentityFutVtAtom loadSessionFutVtAtom
  getIdentityKeyPairFutVtAtom StoresTraitVtablesLoaded DynFutureVtableLoaded noopRetSpec
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
  DirValidRead dirGetOpt dirUpsert idKeyPairFileBytes regIdFileBytes
  identitiesDirBytes sessionsDirBytes evalPeerIdentity evalLoadSession
  evalGetIdentityKeyPair evalGetLocalRegId
  LoadSessionPollResultOwn PollReadyBoolResultOwn PollReadyIdentityKeyPairResultOwn
  BoxedFuture16SelfOwn BoxedFuture32TrustOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed24AddrTraitSpec
  isTrustedIdentitySpec isTrustedIdentityPollSpec
  loadSessionSpec loadSessionPollSpec
  getIdentityKeyPairSpec getIdentityKeyPairPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeInitiateSym)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 pure_eq_emp ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  SavedRegs96 reaches_materialize_uninit reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8 reaches_forget_boxed24
  reaches_forget_boxed32Trust
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initKemCoins initBuildSecrets initSpqrParams initBuildSessionState
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  reaches_forget_boxed16Self InitiateLocals reaches_forget_initiateLocals
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx
  cliAddressOwn_as_ref preKeyBundleOwn_as_ik word64_truncate8_cons sepImp_mp_swap
  publicKeyAt_as_wwq split_ptsTo_40_5x64 split_ptsTo_48_6x64 reaches_forget_poll48_5x64
  rustVecU8Own_as_slice
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (clampScalarBytes_split32 InitiateParams75c)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (reaches_mono_pre' sub_step le_sub_of_le)
open BugInjection.Proofs.Computational.NatTail.InitiateHelpers (
  InitiateWakerSlotsAt reaches_forget_wakerSlotsAt memcpy_uninit_ctx_ok
  coins_fill_uninit_drop_ctx_ok vt_slot_load_session_ok vt_slot_get_id_kp_ok
  vt_slot_is_trusted_id_ok uninit_seg obtain_bytes7 split32_qpair ptsTo_append_len
  fold_initKeyPairFromRaw32 optPreKeyIdAt_reloc_u64 preKeyBundle_spk_preKeyId
  preKeyBundle_ik_kpk preKeyBundle_opk rustBoxSlice_1568_lens repack_48_32_16
  split_idKp_poll_some curveAgr_ok_open reaches_forget_1600 reaches_forget_privKey
  params75c_dh_lens
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl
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
@[local simp] private theorem truncate8_zeroExtend64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by bv_omega

/-! ## 1. Mutant Atom Abbreviations, Placement/Context, & Happy-Path Model -/

abbrev bug06InitiateAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom

abbrev bug06Cst8Off48Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom

abbrev bug06WakerVtAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1Atom

abbrev bug06DropGlueSsAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug06DropGlueChainAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

/-- Minimal `CliHrmLoadedCtx`-free placement obligations for Bug06's mutated `initiate`. -/
structure Bug06InitPlacement (pl : LinkPlacement) : Prop where
  runtime : RuntimePlacement pl
  coins : CoinsPlacement pl
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id
  sym_initiate : pl.symAddr handshakeInitiateSym = pl.atomAddr bug06InitiateAtom.id
  no_veneers : ∀ (aid : AtomId) (off : Nat), pl.veneerAt aid off = none

/-- Minimal `CliHrmLoadedCtx`-free loaded-atom context for Bug06's mutated `initiate`. -/
structure Bug06InitCtx (pl : LinkPlacement) (ctx : SepProp) : Prop where
  initiate : ctx ⊢ CodeAtomLoaded bug06InitiateAtom pl
  memcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl
  coins : ctx ⊢ CoinsCodeCtx pl
  storesVt : ctx ⊢ StoresTraitVtablesLoaded pl
  cst8Off48 : ctx ⊢ RODataAtomLoaded bug06Cst8Off48Atom pl
  dropSs : ctx ⊢ CodeAtomLoaded bug06DropGlueSsAtom pl
  dropChain : ctx ⊢ CodeAtomLoaded bug06DropGlueChainAtom pl

/-- Straight-line happy-path domain predicate for Bug06's mutated `initiate` (no Kyber sig check). -/
@[expose] def bug06InitDom
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (_lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  lName.length ≤ 8180 ∧
  bundle.signedPreKeySig.length < 2 ^ 61 ∧
  bundle.kyberPreKeyPublicRaw.length = 1568 ∧
  bundle.preKeyPublic = none ∧
  DirValidRead entries [] chIdOwn idKeyPairFileBytes ∧
  DirValidRead entries [] chIdOwn regIdFileBytes ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  chIdPeers.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs ≠ [] → sops.sessDeserBounded bs) ∧
  evalPeerIdentity entries chIdPeers rName = some none ∧
  pops.sigVerify bundle.identityKey.publicKey
    bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true ∧
  evalLoadSession sops.sessDec entries chSess rName rDev = some none ∧
  pops.promotePrev [] none = [] ∧
  (pops.allowSampleNttExcuse ∨ Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw) ∧
  ∃ (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (sendRk : List (BitVec 8)) (sendCk : ChainKey) (pqState : List (BitVec 8))
    (localRegId : BitVec 32) (serBs : List (BitVec 8)),
    evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) ∧
    evalGetLocalRegId entries chIdOwn = some localRegId ∧
    let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
    let tape1 := tape.drop 32
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
    let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
    let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1
      (coinsDraw_fst_length (tape1.drop 128) 32)
    (dh1 == List.replicate 32 0#8) = false ∧
    (dh2 == List.replicate 32 0#8) = false ∧
    (dh3 == List.replicate 32 0#8) = false ∧
    pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) ∧
    spqrInitialStateRes F K (initSpqrParams pqrKey
      (isSameAccountBool ourIk lName bundle.identityKey rName)) = .ok pqState ∧
    let newSd := initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk
      pqState ctBs localRegId
    sops.sessSerBounded [] (some newSd) ∧
    sops.sessEnc [] (some newSd) = some serBs

/-- Pure evaluator for Bug06's mutated `initiate` (omits Kyber prekey signature verification). -/
@[expose] def bug06InitEval
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (_lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) :
    HrmEval (DirChanges × DirChanges × DirChanges) :=
  match evalPeerIdentity entries chIdPeers rName with
  | none => .err
  | some peerOpt =>
    let trusted := match peerOpt with | none => true | some known => known == bundle.identityKey
    if !trusted then .err
    else if !pops.sigVerify bundle.identityKey.publicKey
        bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig then .err
    else
      match evalLoadSession sops.sessDec entries chSess rName rDev with
      | none => .err
      | some sessOpt =>
        let (prev, curr) : List (List (BitVec 8)) × Option ProtoSessionData :=
          match sessOpt with | none => ([], none) | some (pr, cu) => (pr, cu)
        let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
        let tape1 := tape.drop 32
        match evalGetIdentityKeyPair entries chIdOwn with
        | none => .err
        | some (ourIk, ourIdSk) =>
          let selfSession := isSameAccountBool ourIk lName bundle.identityKey rName
          let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
          if dh1 == List.replicate 32 0#8 then .err
          else
            let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
            if dh2 == List.replicate 32 0#8 then .err
            else
              let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
              if dh3 == List.replicate 32 0#8 then .err
              else
                let dh4Res : Option (Option (List (BitVec 8))) :=
                  match bundle.preKeyPublic with
                  | none => some none
                  | some opkPk =>
                    let dh4 := (x25519Ref baseKp.privateKey.bytes opkPk.bytes).toList
                    if dh4 == List.replicate 32 0#8 then none else some (some dh4)
                match dh4Res with
                | none => .err
                | some dh4Opt =>
                  if bundle.kyberPreKeyPublicRaw.length != 1568 then .err
                  else
                    let (ctBs, ssBs) :=
                      pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
                    let (rk, ck, pqrKey) :=
                      pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)
                    let tape2 := tape1.drop 128
                    let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1
                      (coinsDraw_fst_length tape2 32)
                    match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
                    | .error _ => .err
                    | .ok (sendRk, sendCk) =>
                      match spqrInitialStateRes F K (initSpqrParams pqrKey selfSession) with
                      | .error _ => .err
                      | .ok pqState =>
                        match evalGetLocalRegId entries chIdOwn with
                        | none => .err
                        | some localRegId =>
                          let newSd := initBuildSessionState ourIk bundle
                            baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId
                          let chIdPeers' :=
                            dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize
                          match sops.sessEnc (pops.promotePrev prev curr) (some newSd) with
                          | none => .err
                          | some serBs =>
                            let chSess' := dirUpsert chSess (addressTextBytes rName rDev) serBs
                            .ok (chIdOwn, chIdPeers', chSess')

@[simp] theorem bug06InitEval_isPanic_false
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) :
    (bug06InitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape).isPanic = false := by
  dsimp only [bug06InitEval]
  repeat' split
  all_goals rfl

/-! ## 2. Shared Epilogue (`0x258..0x284`) & Small Local Helpers -/

set_option maxHeartbeats 400000 in
/-- Unified `+0x0258..+0x0284` return epilogue of Bug06's `initiate`. -/
theorem bug06_epilogue_258 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs} {rem : Nat}
    {sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64}
    {Frame Out : SepProp}
    (hctx : Bug06InitCtx pl ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++
         leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x258#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x128#64) 0x4b0 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode : ctx ⊢ CodeAtomLoaded bug06InitiateAtom pl := hctx.initiate
  have _ := hsp0; have _ := hf_le; have _ := hsret_al; have _ := hsret_48
  intro spF
  refine reaches_forget_initiateLocals (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_wakerSlotsAt (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x80 0xa8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x128 0x4b0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x5d8 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x5f0 0x16a0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hsret_split : ptsToUninit sretPtr 48 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
       ptsToUninit (sretPtr + 32#64) 16) := by
    rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 32) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64) (m := 16) (n := 16) (by decide),
        show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega]
  sep_rw [Entails.of_eq hsret_split]
  have hr : rb = { rb with sp := spF, x19 := sretPtr } := by
    cases rb; dsimp only at hsp hx19 ⊢; rw [hsp, hx19]
  rw [hr]; dsimp only [SavedRegs96, spF]
  sym_steps
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd
  sym_ret
  have hsret_pack :
      (ptsTo sretPtr .full (leBytes64 rb.x26 ++ leBytes64 rb.x27) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 rb.x25 ++ leBytes64 rb.x28) ∗
        ptsTo (sretPtr + 32#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x21)) ⊢
      ptsToU64 sretPtr .full rb.x26 ∗
        ptsTo (sretPtr + 8#64) .full
          (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++
           leBytes64 rb.x24 ++ leBytes64 rb.x21) := by
    have p0 := (ptsToU64_pair_eq sretPtr rb.x26 rb.x27).symm
    have a2 := (ptsTo_append (addr := sretPtr + 16#64) (dq := .full)
      (bs1 := leBytes64 rb.x25 ++ leBytes64 rb.x28)
      (bs2 := leBytes64 rb.x24 ++ leBytes64 rb.x21) (by simp)).symm
    rw [show (leBytes64 rb.x25 ++ leBytes64 rb.x28).length = 16 from rfl,
        show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega] at a2
    have a1 := (ptsTo_append (addr := sretPtr + 8#64) (dq := .full)
      (bs1 := leBytes64 rb.x27)
      (bs2 := (leBytes64 rb.x25 ++ leBytes64 rb.x28) ++ (leBytes64 rb.x24 ++ leBytes64 rb.x21))
      (by simp)).symm
    rw [show (leBytes64 rb.x27).length = 8 from rfl,
        show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega] at a1
    dsimp only [ptsToU64] at p0 ⊢
    refine Entails.of_eq ?_
    rw [p0, sepConj_assoc, a2, a1]
    simp only [List.append_assoc]
  refine Entails.trans ?_ (bupd_intro Out)
  have hdrop_ctx : ∀ P : SepProp, ctx ∗ P ⊢ P := fun P => by sep_frame
  have hsub : ∀ {P A B : SepProp}, (A ⊢ B) → (P ⊢ A ∗ Frame) → (P ⊢ B ∗ Frame) :=
    fun hab hf => Entails.trans hf (sepConj_mono_left Frame hab)
  exact Entails.trans (hdrop_ctx _) (Entails.trans (hsub hsret_pack (by sep_frame)) hwand)

private theorem bug06_opt_drop_124 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug06InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x130#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x124#64) P post := by
  have _ := hctx.initiate
  refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]
  sym_branch hdz
  · sym_bind_regs r0
    exact hcont r0
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
        d14_eq := rfl, d15_eq := rfl }
  · sym_steps; sym_step; sym_bind_regs rC
    have hcs0 : CalleeSavedPreserved rb rC :=
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
        d14_eq := rfl, d15_eq := rfl }
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x130#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))

private theorem bug06_opt_drop_2bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug06InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x2c8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x2bc#64) P post := by
  have _ := hctx.initiate
  refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]
  sym_branch hdz
  · sym_bind_regs r0
    exact hcont r0
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
        d14_eq := rfl, d15_eq := rfl }
  · sym_steps; sym_step; sym_bind_regs rC
    have hcs0 : CalleeSavedPreserved rb rC :=
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
        d14_eq := rfl, d15_eq := rfl }
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x2c8#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))

private theorem bug06_opt_drop_4ec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug06InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x4f8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x4ec#64) P post := by
  have _ := hctx.initiate
  refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]
  sym_branch hdz
  · sym_bind_regs r0
    exact hcont r0
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
        d14_eq := rfl, d15_eq := rfl }
  · sym_steps; sym_step; sym_bind_regs rC
    have hcs0 : CalleeSavedPreserved rb rC :=
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
        d14_eq := rfl, d15_eq := rfl }
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x4f8#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))

private theorem reset_poll48_slots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64) {v1 v2 w0 : BitVec 64} {bs : List (BitVec 8)}
    (hl40 : bs.length = 40) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spF + 0x128#64) 0x498 ∗ ptsToU64 (spF + 0x5c0#64) .full v1 ∗
      ptsToU64 (spF + 0x5c8#64) .full v2 ∗ ptsToUninit (spF + 0x5d0#64) 8 ∗
      ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
      (ptsToU64 (spF + 0x1600#64) .full w0 ∗
        ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) ∗
      ptsToUninit (spF + 0x1630#64) 0x660) ∗ R)
    (hk : Reaches onExit pc
      (ptsToUninit (spF + 0x128#64) 0x4b0 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_u64 (spF + 0x5c0#64) v1
    (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x5c8#64) v2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_poll48_5x64 (spF + 0x1600#64) hl40
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x128#64) 0x498 8 (by decide)
    (by rw [show (spF + 0x128#64) + 0x498#64 = spF + 0x5c0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x128#64) 0x4a0 8 (by decide)
    (by rw [show (spF + 0x128#64) + 0x4a0#64 = spF + 0x5c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x128#64) 0x4a8 8 (by decide)
    (by rw [show (spF + 0x128#64) + 0x4a8#64 = spF + 0x5d0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5f0#64) 0x1010 48 (by decide)
    (by rw [show (spF + 0x5f0#64) + 0x1010#64 = spF + 0x1600#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5f0#64) 0x1040 0x660 (by decide)
    (by rw [show (spF + 0x5f0#64) + 0x1040#64 = spF + 0x1630#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) hk

private theorem reset_load_5f0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64) {bs312 bs16a bs16b : List (BitVec 8)}
    (hl312 : bs312.length = 312) (h16a : bs16a.length = 16) (h16b : bs16b.length = 16)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5f0#64) 8 ∗ ptsTo (spF + 0x5f8#64) .full bs312 ∗
      ptsToUninit (spF + 0x730#64) 0xed0 ∗ ptsTo (spF + 0x1600#64) .full bs16a ∗
      ptsTo (spF + 0x1610#64) .full bs16b ∗ ptsToUninit (spF + 0x1620#64) 336 ∗
      ptsToUninit (spF + 0x1770#64) 0x520) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_ptsTo_len (spF + 0x5f8#64) 312 hl312
    (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (spF + 0x1600#64) 16 h16a (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x1610#64) 16 h16b (by sep_frame; exact Entails.rfl) ?_
  have hm := uninit_seg (spF + 0x5f0#64) [8, 312, 0xed0, 16, 16, 336, 0x520] (N := 0x16a0)
  dsimp only [UninitSegments] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  exact Reaches.mono_pre (by rw [hm]; sep_perm) hk

/-! ## 3. Happy-Path Prechecks (`0x000..0x340`): Trust, `spkSig`, & `load_session = none` -/

set_option maxHeartbeats 400000 in
private theorem bug06_spk_sig_154_to_1b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqB : Dfrac} {bundle : PreKeyBundleData}
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hspk_sig : bundle.signedPreKeySig.length < 2 ^ 61)
    (hspk_ok : pops.sigVerify bundle.identityKey.publicKey
      bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hpa : 150000 ≤ pa) (hsa : 32 ≤ sa)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hok : ∀ pa' sa' (r' : MachineRegs),
      pa - 150000 ≤ pa' → sa - 32 ≤ sa' →
      r'.sp = rb0.sp - 7408#64 → r'.x19 = sretPtr →
      r'.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 r' →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1b4#64)
        (ctx ∗ regsOwn r' ∗ StackBelow (rb0.sp - 7408#64) rem ∗
          InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa' sa' ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x154#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa sa ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x178
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x198
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x1b0
  have _ := hrem
  intro spF
  have h1600_32 : (spF + 0x1600#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa33 : mallocPhysCost 33 ≤ pa := Nat.le_trans (by decide : mallocPhysCost 33 ≤ 150000) hpa
  have hsa33 : mallocSlotsCost 33 ≤ sa := Nat.le_trans (by decide : mallocSlotsCost 33 ≤ 32) hsa
  have _ := hpa33; have _ := hsa33; have _ := hspk_sig
  dsimp only [PreKeyBundleOwn, IdentityKeyAt]
  sym_open_inv as ⟨padS4, padK4, padE2, hb192, hlS4, hlK4, hlE2⟩
  refine reaches_apply_sub (rustVecU8Own_as_slice m.Block bundlePtr dqB bundle.signedPreKeySig)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨spkSigBuf, hspkSigBnd⟩
  have _ := hspkSigBnd
  have h5f0 := uninit_seg (spF + 0x5f0#64) [0x1010, 32, 0x670] (N := 0x16a0)
  dsimp only [UninitSegments] at h5f0; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5f0
  sep_rw [Entails.of_eq h5f0]
  sep_rw [Entails.of_eq (publicKeyAt_as_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic)]
  sym_open_inv as ⟨hbSpk32⟩
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [InitiateLocals, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x178
  have hfold_src :
      (ptsToU64 (bundlePtr + 0x18#64) dqB (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU64 (bundlePtr + 0x20#64) dqB
          (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
        ptsToU128 (bundlePtr + 0x28#64) dqB
          (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
      PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp hbSpk32, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hfold_dst :
      (ptsToU64 ((rb0.sp - 7408#64) + 0x1600#64) .full
          (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x1608#64) .full
          (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
        ptsToU128 ((rb0.sp - 7408#64) + 0x1610#64) .full
          (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
      PublicKeyAt ((rb0.sp - 7408#64) + 0x1600#64) .full bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp h1600_32, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_src (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hfold_dst (by sep_frame; exact Entails.rfl) ?_)
  sym_call (hproto.public_key_serialize_ok ((rb0.sp - 7408#64) + 0x1600#64) .full
    bundle.signedPreKeyPublic pa sa)
  have hcsS1 := ‹CalleeSavedPreserved _ _›; dsimp only [BoxSliceRegsOwn]
  conv in (PublicKeyAt ((rb0.sp - 7408#64) + 0x1600#64) .full _) =>
    dsimp only [PublicKeyAt, List.Vector.toList]
  have hser33 : bundle.signedPreKeyPublic.serialize.length = 33 := by simp [PublicKey.serialize]
  sym_open_inv as ⟨_, _, hserSpkNe, hserSpkBnd, hserSpkLen⟩
  simp only [hser33, show (33 = 0) = False by decide, ↓reduceIte] at hserSpkBnd ⊢
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 32
    bundle.signedPreKeyPublic.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (by simpa only [spF] using h5f0.symm)]
  sym_steps to 0x198; sym_bind_regs rPreV1
  sym_call (hproto.public_key_verify_sig_ok (bundlePtr + 0x78#64) rPreV1.x1 spkSigBuf dqB .full dqB
    bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig
    (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33))
  have hcsV1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hretV1⟩; sym_bind_regs rPostV1
  rw [regs_eq_of_fields rPostV1 { rPostV1 with x0 := 1#64 } (h0 := hretV1)]
  have h21_ne1 : rPreV1.x21 ≠ 0#64 := by dsimp only [rPreV1]; rw [hserSpkLen, hser33]; decide
  sym_steps to 0x1a0; sym_branch h21z
  · exact False.elim (h21_ne1 (beq_iff_eq.mp h21z))
  · refine reaches_forget_ptsTo_len rPreV1.x1 33 hser33 (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1b0
    sym_call (dealloc_no_refund_in_rt_ctx m rPreV1.x1 33
      (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33) hpl.runtime hs.runtimeCtx hm)
    have hcsD1 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rOk
    refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 (bundlePtr + 8#64) dqB spkSigBuf ∗
        ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗
        ptsTo spkSigBuf dqB bundle.signedPreKeySig)
      (RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig))
      (by sep_frame; exact Entails.rfl) ?_
    have hfold_b : (RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig ∗
        PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗
        ptsToU32 (bundlePtr + 0x38#64) dqB bundle.signedPreKeyId ∗
        ptsTo (bundlePtr + 0x3c#64) dqB padS4 ∗
        RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig ∗
        RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ∗
        ptsToU32 (bundlePtr + 0x68#64) dqB bundle.kyberPreKeyId ∗
        ptsTo (bundlePtr + 0x6c#64) dqB padK4 ∗
        OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId ∗
        PublicKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey ∗
        ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId ∗
        OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic ∗
        ptsToU8 (bundlePtr + 0xbd#64) dqB bundle.deviceId ∗
        ptsTo (bundlePtr + 0xbe#64) dqB padE2) ⊢ PreKeyBundleOwn m.Block bundlePtr dqB bundle := by
      unfold PreKeyBundleOwn IdentityKeyAt
      refine Entails.trans ?_ (sepExists_intro _ padS4)
      refine Entails.trans ?_ (sepExists_intro _ padK4)
      refine Entails.trans ?_ (sepExists_intro _ padE2)
      rw [pure_eq_emp ⟨hb192, hlS4, hlK4, hlE2⟩, emp_sepConj]; sep_perm
    refine reaches_apply_sub hfold_b (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm)
      (hok (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33) rOk
        (by (have : mallocPhysCost 33 ≤ 150000 := by decide); omega)
        (by (have : mallocSlotsCost 33 ≤ 32 := by decide); omega)
        rfl rfl rfl
        (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsS1) hcsV1) hcsD1))

set_option maxHeartbeats 400000 in
private theorem bug06_load_sess_none_1b4_to_340 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hsdb : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hsess_none : evalLoadSession sops.sessDec entries chSess rName rDev = some none)
    (hpa : 150000 + sops.sessPollPhys ≤ pa) (hsa : 32 + sops.sessPollSlots ≤ sa)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hok : ∀ pa' sa' (r' : MachineRegs),
      pa - (150000 + sops.sessPollPhys) ≤ pa' → sa - (32 + sops.sessPollSlots) ≤ sa' →
      r'.sp = rb0.sp - 7408#64 → r'.x0 = (rb0.sp - 7408#64) + 0x1600#64 →
      r'.x1 = 32#64 → r'.x19 = sretPtr → r'.x21 = (rb0.sp - 7408#64) + 0x298#64 →
      r'.x23 = (rb0.sp - 7408#64) + 0x80#64 → r'.x29 = (rb0.sp - 7408#64) + 0x1c90#64 →
      SimdCsEq rb0 r' →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x340#64)
        (ctx ∗ regsOwn r' ∗ StackBelow (rb0.sp - 7408#64) rem ∗
          InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1b4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x128#64) 0x4b0 ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x2ac
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x2d8
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h1600_al : (spF + 0x1600#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h1600_368 : (spF + 0x1600#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h128_368 : (spF + 0x128#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa24 : mallocPhysCost 24 ≤ pa :=
    Nat.le_trans (by decide : mallocPhysCost 24 ≤ 150000) (by omega)
  have hsa24 : mallocSlotsCost 24 ≤ sa :=
    Nat.le_trans (by decide : mallocSlotsCost 24 ≤ 32) (by omega)
  refine reaches_pers_extract (vt_slot_load_session_ok hctx.storesVt) ?_; sym_open_inv
  have h4b0 := uninit_seg (spF + 0x128#64) [0x498, 16, 8] (N := 0x4b0)
  have h5f0 := uninit_seg (spF + 0x5f0#64) [8, 312, 0xed0, 368, 0x520] (N := 0x16a0)
  dsimp only [UninitSegments] at h4b0 h5f0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h4b0 h5f0
  sep_rw [Entails.of_eq h4b0]; sep_rw [Entails.of_eq h5f0]
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [InitiateLocals, spF]; sym_steps to 0x1c0; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem)
    (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x1c4#64)
    (hs.load_session_ok sessPtr remotePtr pa sa) hspF_al rfl
    (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [show rCall1.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, rfl, hpa24, hsa24⟩,
          emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1
    ({ r1 with
        sp := rb0.sp - 7408#64, x1 := pl.atomAddr loadSessionFutVtAtom.id,
        x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x1e4; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpaP : sops.sessPollPhys ≤ pa - mallocPhysCost 24 := by
    (have : mallocPhysCost 24 = 132224 := by decide); omega
  have hsaP : sops.sessPollSlots ≤ sa - mallocSlotsCost 24 := by
    (have : mallocSlotsCost 24 = 32 := by decide); omega
  refine reaches_blr_call (rb := rCall2) (cap := rem)
    (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x1e8#64)
    (hs.poll_load_session_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 sessPtr remotePtr .full dqR dqFs
      entries chSess rName rDev (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [show rCall2.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_368, hrn_len, hv_sess, hsdb, hpaP, hsaP⟩,
          emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub
    (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev))
    (by sep_frame; exact Entails.rfl) ?_
  rw [hsess_none]; dsimp only [LoadSessionPollResultOwn]
  sym_open_inv as ⟨tail360, _, hl360⟩
  have hsp360 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64 + 8#64) (dq := .full)
    (bs1 := tail360.take 48) (bs2 := tail360.drop 48) (by simp [hl360])
  rw [List.take_append_drop, show BitVec.ofNat 64 (tail360.take 48).length = 48#64 by simp [hl360],
      show ((rb0.sp - 7408#64) + 0x1600#64 + 8#64) + 48#64 = (rb0.sp - 7408#64) + 0x1638#64
        by bv_omega] at hsp360
  let bs48 := tail360.take 48; let bs312 := tail360.drop 48
  have hl48 : bs48.length = 48 := by simp [bs48, hl360]
  have hl312 : bs312.length = 312 := by simp [bs312, hl360]
  sep_rw [Entails.of_eq hsp360]
  sep_rw [Entails.of_eq (split_ptsTo_48_6x64 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) hl48)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r2
    ({ r2 with
        sp := rb0.sp - 7408#64, x19 := sretPtr,
        x20 := (rb0.sp - 7408#64) + 0x1600#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcs2.x19_eq) (h20 := hcs2.x20_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2
  sym_steps to 0x2ac
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (memcpy_uninit_ctx_ok .full bs312 hpl.sym_memcpy hctx.memcpy)
  have hcsM := ‹CalleeSavedPreserved _ _›
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  sym_steps to 0x2bc; sym_bind_regs rPreD
  refine bug06_opt_drop_2bc (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7408#64 from rfl]; dsimp only [rPreD] at hcsD
  refine reaches_forget_boxed24 r1.x0 sessPtr remotePtr 1#8 (by sep_frame; exact Entails.rfl)
    fun hfut_ne => ?_
  have _ := hfut_ne
  rw [regs_eq_of_fields rAD
    ({ rAD with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := r1.x0,
        x22 := vecNoneNicheWord, x23 := pl.atomAddr loadSessionFutVtAtom.id,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h22 := hcsD.x22_eq)
    (h23 := hcsD.x23_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  sym_steps to 0x2d8
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m r1.x0 24 pa2 sa2 hpl.runtime hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  have hf1600 : (ptsToU64 ((rb0.sp - 7408#64) + 0x1600#64) .full vecNoneNicheWord ∗
      ptsToU64 ((rb0.sp - 7408#64) + 0x1608#64) .full (word64OfBytesLE bs48 0) ∗
      ptsToU64 ((rb0.sp - 7408#64) + 0x1610#64) .full (word64OfBytesLE (bs48.drop 8) 0) ∗
      ptsToU64 ((rb0.sp - 7408#64) + 0x1618#64) .full (word64OfBytesLE (bs48.drop 16) 0) ∗
      ptsToU64 ((rb0.sp - 7408#64) + 0x1620#64) .full (word64OfBytesLE (bs48.drop 24) 0) ∗
      ptsToU64 ((rb0.sp - 7408#64) + 0x1628#64) .full (word64OfBytesLE (bs48.drop 32) 0) ∗
      ptsToU64 ((rb0.sp - 7408#64) + 0x1630#64) .full (word64OfBytesLE (bs48.drop 40) 0)) =
      (ptsToU64 ((rb0.sp - 7408#64) + 0x1600#64) .full vecNoneNicheWord ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full bs48) := by
    have hs6 := (split_ptsTo_48_6x64 ((rb0.sp - 7408#64) + 0x1608#64) hl48).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs6
    exact congrArg (ptsToU64 ((rb0.sp - 7408#64) + 0x1600#64) .full vecNoneNicheWord ∗ ·) hs6
  sep_rw [Entails.of_eq hf1600]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1608#64) 48 hl48
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1638#64) 312 hl312
    (by sep_frame; exact Entails.rfl) ?_
  have hm4b0 := uninit_seg ((rb0.sp - 7408#64) + 0x128#64) [0x498, 8, 8, 8] (N := 0x4b0)
  have hm1600 := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [8, 48, 312] (N := 368)
  have hsp1600 := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [32, 336] (N := 368)
  have hsp128 := uninit_seg ((rb0.sp - 7408#64) + 0x128#64) [32, 336, 0x340] (N := 0x4b0)
  dsimp only [UninitSegments] at hm4b0 hm1600 hsp1600 hsp128
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm4b0 hm1600 hsp1600 hsp128
  sep_rw [Entails.of_eq (hm4b0.symm.trans hsp128)]
  sep_rw [Entails.of_eq (hm1600.symm.trans hsp1600)]
  refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x148#64) 336
    (by sep_frame; exact Entails.rfl) fun tail336 hl336 => ?_
  sym_steps to 0x340
  refine reset_load_5f0 (rb0.sp - 7408#64) hl312 rfl rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOk
  have hpack_sr :
      (ptsTo ((rb0.sp - 7408#64) + 0x128#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x138#64) .full (leBytes64 0#64 ++ leBytes64 (-1#64)) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x148#64) .full tail336) ⊢
      SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none := by
    rw [← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    unfold SessionRecordRawOwn; rw [pure_eq_emp h128_368, emp_sepConj]
    have hv : (ptsToU64 ((rb0.sp - 7408#64) + 0x128#64) .full 0#64 ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x130#64) .full 8#64 ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x138#64) .full 0#64) ⊢
        RustVecVecU8Own m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] := by
      unfold RustVecVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 8#64)
      rw [pure_eq_emp ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩,
          emp_sepConj]
      simp only [↓reduceIte, sepConj_emp, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl
    have ho : (ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (-1#64) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x148#64) .full tail336) ⊢
        OptSessionStructureOwn m.Block (((rb0.sp - 7408#64) + 0x128#64) + 0x18#64) .full none := by
      dsimp only [OptSessionStructureOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail336)
      rw [pure_eq_emp ⟨by bv_omega, hl336⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    exact Entails.trans (by sep_perm) (sepConj_mono hv ho)
  refine reaches_apply_sub hpack_sr (by sep_frame; exact Entails.rfl) ?_
  have hpa_out : pa - (150000 + sops.sessPollPhys) ≤ pa2 := by
    (have : mallocPhysCost 24 = 132224 := by decide); omega
  have hsa_out : sa - (32 + sops.sessPollSlots) ≤ sa2 := by
    (have : mallocSlotsCost 24 = 32 := by decide); omega
  exact Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm)
    (hok pa2 sa2 rOk hpa_out hsa_out rfl rfl rfl rfl rfl rfl rfl
      (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsM) hcsD) hcsF)))

set_option maxHeartbeats 400000 in
/-- Happy-path prologue + prechecks (`0x000..0x340`) for Bug06's mutated `initiate`. -/
theorem bug06_prechecks_000_to_340 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep Out : SepProp} {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqB dqFs dqSp : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers chSess : DirChanges}
    {bundle : PreKeyBundleData}
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = remotePtr) (hx1 : rb0.x1 = localPtr)
    (hx2 : rb0.x2 = sessPtr) (hx3 : rb0.x3 = pl.atomAddr sessionStoreVtAtom.id)
    (hx4 : rb0.x4 = idPtr) (hx5 : rb0.x5 = pl.atomAddr identityStoreVtAtom.id)
    (hx6 : rb0.x6 = bundlePtr) (hx7 : rb0.x7 = 0#64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180)
    (hspk_sig : bundle.signedPreKeySig.length < 2 ^ 61)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hsdb : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hpeer_none : evalPeerIdentity entries chIdPeers rName = some none)
    (hspk_ok : pops.sigVerify bundle.identityKey.publicKey
      bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hsess_none : evalLoadSession sops.sessDec entries chSess rName rDev = some none)
    (hpa0 : 700000 + sops.pollPhys + sops.sessPollPhys ≤ pa0)
    (hsa0 : 128 + sops.pollSlots + sops.sessPollSlots ≤ sa0)
    (hok : ∀ pa1 sa1 (r1 : MachineRegs),
      7408 ≤ rb0.sp.toNat →
      pa0 - (700000 + sops.pollPhys + sops.sessPollPhys) ≤ pa1 →
      sa0 - (128 + sops.pollSlots + sops.sessPollSlots) ≤ sa1 →
      r1.sp = rb0.sp - 7408#64 → r1.x0 = (rb0.sp - 7408#64) + 0x1600#64 → r1.x1 = 32#64 →
      r1.x19 = sretPtr → r1.x21 = (rb0.sp - 7408#64) + 0x298#64 →
      r1.x23 = (rb0.sp - 7408#64) + 0x80#64 → r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64 →
      SimdCsEq rb0 r1 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x340#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit (rb0.sp - 7408#64) 0x80 ∗
          InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗
          InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗
          SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block (idPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 7408) ∗ ptsToUninit sretPtr 48 ∗
        ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x140
  apply Reaches.assert_pure (φ := 7408 ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hf_le
  have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := by bv_omega
  have h1600_al : ((rb0.sp - 7408#64) + 0x1600#64).toNat % 8 = 0 := by bv_omega
  have h1600_48 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hpa32 : mallocPhysCost 32 ≤ pa0 :=
    Nat.le_trans (by decide : mallocPhysCost 32 ≤ 132608) (by omega)
  have hsa32 : mallocSlotsCost 32 ≤ sa0 :=
    Nat.le_trans (by decide : mallocSlotsCost 32 ≤ 32) (by omega)
  refine reaches_pers_extract (vt_slot_is_trusted_id_ok hctx.storesVt) ?_; sym_open_inv
  rw [regs_eq_of_fields rb0
    ({ rb0 with
        x0 := remotePtr, x1 := localPtr, x2 := sessPtr,
        x3 := pl.atomAddr sessionStoreVtAtom.id, x4 := idPtr,
        x5 := pl.atomAddr identityStoreVtAtom.id, x6 := bundlePtr, x7 := 0#64, x8 := sretPtr })
    (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h4 := hx4) (h5 := hx5) (h6 := hx6)
    (h7 := hx7) (h8 := hx8)]
  (conv => arg 3; rw [show rem + 7408 = 7408 + rem by omega])
  sym_stack_alloc 7408
  have hstk := uninit_seg (rb0.sp - 7408#64) [0x80, 0xa8, 0x4b0, 0x18, 0x16a0, 0x60] (N := 7408)
  dsimp only [UninitSegments] at hstk; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hstk
  sep_rw [Entails.of_eq hstk]; sym_steps to 0x98; sym_step; sym_bind_regs rCall0
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_forget_u64 (rb0.sp - 7408#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 7408#64) 8 0x78 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x5b8#64) 2 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 0x490 2 (by decide)
    (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 0x490#64 = (rb0.sp - 7408#64) + 0x5b8#64
      by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 0x492 0x1e (by decide)
    (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 0x492#64 = (rb0.sp - 7408#64) + 0x5ba#64
      by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0xc90#64) 0#64
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x6a0 8 (by decide)
    (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x6a0#64 = (rb0.sp - 7408#64) + 0xc90#64
      by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x6a8 0xff8 (by decide)
    (by rw [show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x6a8#64 = (rb0.sp - 7408#64) + 0xc98#64
      by bv_omega]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  have h4b0_sp := uninit_seg ((rb0.sp - 7408#64) + 0x128#64) [0x498, 16, 8] (N := 0x4b0)
  have h5f0_sp := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x1010, 48, 0x660] (N := 0x16a0)
  dsimp only [UninitSegments] at h4b0_sp h5f0_sp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h4b0_sp h5f0_sp
  sep_rw [Entails.of_eq h4b0_sp]; sep_rw [Entails.of_eq h5f0_sp]
  have hrC0_sp : rCall0.sp = rb0.sp - 7408#64 := by dsimp only [rCall0]; bv_omega
  have hrC0_29 : rCall0.x29 = (rb0.sp - 7408#64) + 0x1c90#64 := by dsimp only [rCall0]; bv_omega
  refine reaches_blr_call (rb := rCall0) (cap := rem)
    (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x9c#64)
    (hs.is_trusted_id_ok idPtr remotePtr (bundlePtr + 0x78#64) 0#8 pa0 sa0)
    (by rw [hrC0_sp]; exact hspF_al) rfl (by dsimp [isTrustedIdentitySpec]; omega)
    (by dsimp only [isTrustedIdentitySpec]
        rw [hrC0_sp, pure_eq_emp ⟨rfl, rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun r1 hcs1 => ?_
  rw [hrC0_sp]; dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (preKeyBundleOwn_as_ik m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1
    ({ r1 with
        sp := rb0.sp - 7408#64, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id,
        x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq.trans hrC0_29)
    (hsp := hcs1.sp_eq.trans hrC0_sp)]
  sym_steps to 0xb4; sym_step; sym_bind_regs rPoll0
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpaP0 : sops.pollPhys ≤ pa0 - mallocPhysCost 32 := by
    (have : mallocPhysCost 32 = 132608 := by decide); omega
  have hsaP0 : sops.pollSlots ≤ sa0 - mallocSlotsCost 32 := by
    (have : mallocSlotsCost 32 = 32 := by decide); omega
  refine reaches_blr_call (rb := rPoll0) (cap := rem)
    (nextPc := pl.atomAddr bug06InitiateAtom.id + 0xb8#64)
    (hs.poll_is_trusted_id_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 idPtr remotePtr
      (bundlePtr + 0x78#64) 0#8 .full dqR dqB dqFs entries chIdPeers rName rDev bundle.identityKey
      (pa0 - mallocPhysCost 32) (sa0 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [show rPoll0.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hid_80, hrn_len, hv_peers, hpaP0, hsaP0⟩,
          emp_sepConj]; sep_frame; exact Entails.rfl) fun r2 hcs2 => ?_
  rw [show rPoll0.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  refine reaches_apply_sub
    (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp_swap (IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey)
      (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
    (by sep_frame; exact Entails.rfl) ?_
  have hfold_init :
      (ptsTo ((rb0.sp - 7408#64) + 0x90#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
        ptsToU32 ((rb0.sp - 7408#64) + 0x88#64) .full 0#32 ∗
        ptsToU32 ((rb0.sp - 7408#64) + 0x110#64) .full 0#32 ∗
        ptsTo ((rb0.sp - 7408#64) + 0xa0#64) .full
          (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
        ptsTo ((rb0.sp - 7408#64) + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
        ptsTo ((rb0.sp - 7408#64) + 0xe0#64) .full
          (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x80#64) .full 0#64 ∗
        ptsTo ((rb0.sp - 7408#64) + 0xb0#64) .full
          (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
        ptsTo ((rb0.sp - 7408#64) + 0xc0#64) .full
          (leBytes64 bundlePtr ++ leBytes64 (((rb0.sp - 7408#64) + 0x1c90#64) - 0x11#64)) ∗
        ptsTo ((rb0.sp - 7408#64) + 0xf0#64) .full
          (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 0#64) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x118#64) .full
          (leBytes64 (((rb0.sp - 7408#64) + 0x1c90#64) - 0x11#64) ++
            leBytes64 (bundlePtr + 0x78#64)) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x8c#64) 4 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x114#64) 4) ⊢
      InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr := by
    rw [show ((rb0.sp - 7408#64) + 0x1c90#64) - 0x11#64 = (rb0.sp - 7408#64) + 0x1c7f#64
      by bv_omega]
    dsimp only [InitiateLocals]; sep_perm
  have hfold_waker :
      (ptsToU64 ((rb0.sp - 7408#64) + 0x5d8#64) .full (pl.atomAddr bug06WakerVtAtom.id) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x5e0#64) .full (pl.atomAddr bug06WakerVtAtom.id) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x5e8#64) .full 0#64) ⊢
      InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) := by
    dsimp only [InitiateWakerSlotsAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hfold_saved :
      (ptsTo ((rb0.sp - 7408#64) + 0x1c90#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1ca0#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1cb0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1cc0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1cd0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1ce0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 := by
    dsimp only [SavedRegs96]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hfold_init
    (by rw [show rb0.sp - 96#64 = (rb0.sp - 7408#64) + 0x1c90#64 by bv_omega]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hfold_waker (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hfold_saved (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [hpeer_none]; dsimp only [Option.map, PollReadyBoolResultOwn]
  sym_open_inv as ⟨tail39, _, hl39⟩
  let bsT : List (BitVec 8) := 1#8 :: tail39
  have hlT : bsT.length = 40 := by simp [bsT, hl39]
  have hjoinT : (ptsToU8 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) .full 1#8 ∗
      ptsTo (((rb0.sp - 7408#64) + 0x1600#64) + 9#64) .full tail39) =
      ptsTo (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) .full bsT := by
    dsimp only [ptsToU8, bsT]
    have h := ptsTo_append (addr := ((rb0.sp - 7408#64) + 0x1600#64) + 8#64) (dq := .full)
      (bs1 := [1#8]) (bs2 := tail39) (by simp [hl39])
    rw [List.singleton_append, show ([1#8] : List (BitVec 8)).length = 1 from rfl,
        show (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) + 1#64 =
          ((rb0.sp - 7408#64) + 0x1600#64) + 9#64 by bv_omega] at h
    exact h.symm
  sep_rw [Entails.of_eq hjoinT]
  sep_rw [Entails.of_eq (split_ptsTo_40_5x64 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) hlT)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r2
    ({ r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcs2.x19_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_refl rb0) hcs1) hcs2
  sym_steps to 0x124; sym_bind_regs rPreD
  refine bug06_opt_drop_124 (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7408#64 from rfl]; dsimp only [rPreD] at hcsD
  refine reaches_forget_boxed32Trust r1.x0 idPtr remotePtr (bundlePtr + 0x78#64) 0#8 1#8
    (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  rw [regs_eq_of_fields rAD
    ({ rAD with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := r1.x0,
        x22 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x26 := resultOkNeg2Word,
        x27 := word64OfBytesLE bsT 0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h22 := hcsD.x22_eq)
    (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  sym_steps to 0x140
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m r1.x0 32 paT saT hpl.runtime hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  refine reset_poll48_slots (rb0.sp - 7408#64) hlT (by sep_frame; exact Entails.rfl) ?_
  have hbit0 : (word64OfBytesLE bsT 0).getLsbD 0 = true := by
    have htr : (word64OfBytesLE bsT 0).toNat % 256 = (1#8 : BitVec 8).toNat := by
      simpa only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] using
        congrArg BitVec.toNat (word64_truncate8_cons 1#8 (rest := tail39) (by omega))
    unfold BitVec.getLsbD; rw [Nat.testBit_zero]; simp at htr ⊢; omega
  sym_steps to 0x154; sym_bind_regs rSig
  have hpaS : 150000 ≤ paT := by (have : mallocPhysCost 32 = 132608 := by decide); omega
  have hsaS : 32 ≤ saT := by (have : mallocSlotsCost 32 = 32 := by decide); omega
  refine Reaches.mono_pre (by sep_perm)
    (bug06_spk_sig_154_to_1b4 (rb0 := rb0) (rb := rSig) (rem := rem) (pa := paT) (sa := saT)
      (dqB := dqB) (bundle := bundle)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 0x4b0 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
        SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr hpl hctx hm hproto hs hsp0 hf_le
      (by omega) hspk_sig hspk_ok hpaS hsaS rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD) hcsF)
      fun paS saS rL hpaS' hsaS' hspL hx19L hx29L hsimdL =>
        Reaches.mono_pre (by sep_perm)
          (bug06_load_sess_none_1b4_to_340 (rb0 := rb0) (rb := rL) (rem := rem)
            (pa := paS) (sa := saS) (dqR := dqR) (dqFs := dqFs) (entries := entries)
            (rName := rName) (rDev := rDev) (chSess := chSess)
            (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗
              InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id)
                ((rb0.sp - 7408#64) + 0x5d8#64) ∗
              SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
              DirOwn m.Block (idPtr + 40#64)
                (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Keep)
            sretPtr remotePtr localPtr sessPtr idPtr bundlePtr hpl hctx hm hs hsp0 hf_le
            (by omega) hrn_len hv_sess hsdb hsess_none
            (by (have : mallocPhysCost 32 = 132608 := by decide); omega)
            (by (have : mallocSlotsCost 32 = 32 := by decide); omega)
            hspL hx19L hx29L hsimdL
            fun pa1 sa1 r1 hpa1 hsa1 hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hsimd1 =>
              Reaches.mono_pre (by sep_perm)
                (hok pa1 sa1 r1 hf_le
                  (by (have : mallocPhysCost 32 = 132608 := by decide); omega)
                  (by (have : mallocSlotsCost 32 = 32 := by decide); omega)
                  hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hsimd1)))

/-! ## 4. Happy-Path Step 1 (`0x340..0x6e8`): `baseKp`, `idKp`, `kpkClone`, `stage_params` -/

private theorem drop_min_length_eq (tape : List (BitVec 8)) (n : Nat) :
    tape.drop (min tape.length n) = tape.drop n := by
  by_cases h : tape.length ≤ n
  · rw [Nat.min_eq_left h, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le h]
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]

private theorem ok_5f0_split (spF : BitVec 64) :
    ptsToUninit (spF + 0x5f0#64) 0x1010 =
      (ptsToUninit (spF + 0x5f0#64) 0x158 ∗ ptsToUninit (spF + 0x748#64) 8 ∗
        ptsToUninit (spF + 0x750#64) 1 ∗ ptsToUninit (spF + 0x751#64) 7 ∗
        ptsToUninit (spF + 0x758#64) 7 ∗ ptsToUninit (spF + 0x75f#64) 0xea1) := by
  simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
    uninit_seg (spF + 0x5f0#64) [0x158, 8, 1, 7, 7, 0xea1] (N := 0x1010)

private theorem ok_30f_join (spF : BitVec 64) {bs32 bs48 : List (BitVec 8)}
    (hrep32 : (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ++
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++
        leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) = bs32) :
    (ptsTo (spF + 0x30f#64) .full
        (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ∗
      ptsTo (spF + 0x31f#64) .full
        (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++
          leBytes64 (word64OfBytesLE (bs48.drop 24) 0))) =
    ptsTo (spF + 0x30f#64) .full bs32 := by
  have a := (ptsTo_append (addr := spF + 0x30f#64) (dq := .full)
    (bs1 := leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0))
    (bs2 := leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++
      leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) (by simp)).symm
  rw [show BitVec.ofNat 64
      (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)).length =
      16#64 from rfl,
    show (spF + 0x30f#64) + 16#64 = spF + 0x31f#64 by bv_omega, hrep32] at a
  exact a

private theorem spF_5f0_split (spF : BitVec 64) :
    ptsToUninit (spF + 0x5f0#64) 0x16a0 =
      (ptsToUninit (spF + 0x5f0#64) 0x180 ∗ ptsToUninit (spF + 0x770#64) 16 ∗
        ptsToUninit (spF + 0x780#64) 16 ∗ ptsToUninit (spF + 0x790#64) 0x190 ∗
        ptsToUninit (spF + 0x920#64) 16 ∗ ptsToUninit (spF + 0x930#64) 16 ∗
        ptsToUninit (spF + 0x940#64) 0x80 ∗ ptsToUninit (spF + 0x9c0#64) 16 ∗
        ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 0x600 ∗
        ptsToUninit (spF + 0xfe0#64) 16 ∗ ptsToUninit (spF + 0xff0#64) 16 ∗
        ptsToUninit (spF + 0x1000#64) 16 ∗ ptsToUninit (spF + 0x1010#64) 16 ∗
        ptsToUninit (spF + 0x1020#64) 0x5e0 ∗ ptsToUninit (spF + 0x1600#64) 16 ∗
        ptsToUninit (spF + 0x1610#64) 16 ∗ ptsToUninit (spF + 0x1620#64) 16 ∗
        ptsToUninit (spF + 0x1630#64) 16 ∗ ptsToUninit (spF + 0x1640#64) 0x650) := by
  simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
    uninit_seg (spF + 0x5f0#64)
      [0x180, 16, 16, 0x190, 16, 16, 0x80, 16, 16, 0x600, 16, 16, 16, 16, 0x5e0, 16, 16, 16, 16, 0x650]
      (N := 0x16a0)

private theorem cleanup_684 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64)
    (baseKp : KeyPair) (spk : PublicKey) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (kpkFieldPtr : BitVec 64)
    (h298_64 : (spF + 0x298#64).toNat + 64 ≤ 2 ^ 64)
    (h298_pub : (spF + 0x298#64).toNat + 32 ≤ 2 ^ 64)
    (h298_priv : ((spF + 0x298#64) + 32#64).toNat + 32 ≤ 2 ^ 64)
    (hperm : P ⊢
      (ptsToU128 (spF + 0x298#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x2a8#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
        ptsToU128 (spF + 0x2b8#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x2c8#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0) ∗
        ptsToU128 (spF + 0x2d8#64) .full (word128OfBytesLE spk.bytes.toList 0) ∗
        ptsToU128 (spF + 0x2e8#64) .full (word128OfBytesLE (spk.bytes.toList.drop 16) 0) ∗
        ptsToU64 (spF + 0x2f8#64) .full kpkFieldPtr ∗
        IdentityKeyAt (spF + 0x308#64) .full ourIk ∗
        ptsToU128 (spF + 0x328#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
        ptsToU128 (spF + 0x338#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗
        ptsToUninit (spF + 0x348#64) 0x290) ∗ R)
    (hk : Reaches onExit pc (KeyPairAt (spF + 0x298#64) .full baseKp ∗
      ptsToUninit (spF + 0x2d8#64) 0x28 ∗ ptsToUninit (spF + 0x308#64) 0x2d0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  have hfold_bkp :
      (ptsToU128 (spF + 0x298#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x2a8#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
        ptsToU128 (spF + 0x2b8#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x2c8#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0)) ⊢
      KeyPairAt (spF + 0x298#64) .full baseKp := by
    dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
    rw [pure_eq_emp h298_64, pure_eq_emp h298_pub, pure_eq_emp h298_priv, emp_sepConj, emp_sepConj,
      emp_sepConj, split32_qpair (spF + 0x298#64) .full _ (by simp),
      split32_qpair ((spF + 0x298#64) + 32#64) .full _ (by simp)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hfold_bkp (by sep_frame; exact Entails.rfl) ?_
  have h308_ik : IdentityKeyAt (spF + 0x308#64) .full ourIk ⊢
      ptsTo (spF + 0x308#64) .full ourIk.publicKey.bytes.toList := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; exact pure_sepConj_elim_left fun _ => Entails.rfl
  refine reaches_apply_sub h308_ik (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x2d8#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (spF + 0x2e8#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x2f8#64) kpkFieldPtr (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := ourIk.publicKey.bytes.toList) (spF + 0x308#64) 32
          (List.Vector.toList_length _) (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0x328#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x338#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)))))
  have hm2d8 := uninit_seg (spF + 0x2d8#64) [16, 16, 8] (N := 0x28)
  have hm308 := uninit_seg (spF + 0x308#64) [32, 16, 16, 0x290] (N := 0x2d0)
  dsimp only [UninitSegments] at hm2d8 hm308
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm2d8 hm308
  exact Reaches.mono_pre (by rw [hm2d8, hm308]; sep_perm) hk

private theorem reset_5f0_16a0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64)
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : BitVec 128}
    (hperm : P ⊢
      (ptsToUninit (spF + 0x5f0#64) 0x180 ∗
        ptsToU128 (spF + 0x770#64) .full v1 ∗ ptsToU128 (spF + 0x780#64) .full v2 ∗
        ptsToUninit (spF + 0x790#64) 0x190 ∗
        ptsToU128 (spF + 0x920#64) .full v3 ∗ ptsToU128 (spF + 0x930#64) .full v4 ∗
        ptsToUninit (spF + 0x940#64) 0x80 ∗
        ptsToU128 (spF + 0x9c0#64) .full v5 ∗ ptsToU128 (spF + 0x9d0#64) .full v6 ∗
        ptsToUninit (spF + 0x9e0#64) 0x600 ∗
        ptsToU128 (spF + 0xfe0#64) .full v7 ∗ ptsToU128 (spF + 0xff0#64) .full v8 ∗
        ptsToU128 (spF + 0x1000#64) .full v9 ∗ ptsToU128 (spF + 0x1010#64) .full v10 ∗
        ptsToUninit (spF + 0x1020#64) 0x5e0 ∗
        ptsToU128 (spF + 0x1600#64) .full v11 ∗ ptsToU128 (spF + 0x1610#64) .full v12 ∗
        ptsToU128 (spF + 0x1620#64) .full v13 ∗ ptsToU128 (spF + 0x1630#64) .full v14 ∗
        ptsToUninit (spF + 0x1640#64) 0x650) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm
    (reaches_forget_ptsTo_len (bs := leBytes128 v1) (spF + 0x770#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes128 v2) (spF + 0x780#64) 16 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes128 v3) (spF + 0x920#64) 16 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes128 v4) (spF + 0x930#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes128 v5) (spF + 0x9c0#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes128 v6) (spF + 0x9d0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (bs := leBytes128 v7) (spF + 0xfe0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (bs := leBytes128 v8) (spF + 0xff0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                    (reaches_forget_ptsTo_len (bs := leBytes128 v9) (spF + 0x1000#64) 16 rfl (by sep_frame; exact Entails.rfl)
                      (reaches_forget_ptsTo_len (bs := leBytes128 v10) (spF + 0x1010#64) 16 rfl (by sep_frame; exact Entails.rfl)
                        (reaches_forget_ptsTo_len (bs := leBytes128 v11) (spF + 0x1600#64) 16 rfl (by sep_frame; exact Entails.rfl)
                          (reaches_forget_ptsTo_len (bs := leBytes128 v12) (spF + 0x1610#64) 16 rfl (by sep_frame; exact Entails.rfl)
                            (reaches_forget_ptsTo_len (bs := leBytes128 v13) (spF + 0x1620#64) 16 rfl (by sep_frame; exact Entails.rfl)
                              (reaches_forget_ptsTo_len (bs := leBytes128 v14) (spF + 0x1630#64) 16 rfl (by sep_frame; exact Entails.rfl)
                                (Reaches.mono_pre (by rw [spF_5f0_split spF]; sep_perm) hk)))))))))))))))

private theorem fold_params75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey)
    (ourIdSk : PrivateKey) (selfS : Bool)
    (hf_le : spF.toNat + 0x5d8 ≤ 2 ^ 64)
    (hkpk_ne : kpkClonePtr ≠ 0#64) (hkpk_bnd : kpkClonePtr.toNat + 1568 ≤ 2 ^ 64) :
    (KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
      OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
      ptsTo (spF + 0x348#64) .full (leBytes128 (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x368#64) .full (leBytes128 (word128OfBytesLE ourIdSk.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x388#64) .full (leBytes128 (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x3a8#64) .full (leBytes128 (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x3c8#64) .full
        (leBytes128 (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x3e8#64) .full
        (leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x408#64) .full
        (leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ∗
      ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x430#64) .full 1568#64 ∗
      OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
      ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
      ptsToUninit (spF + 0x45a#64) 0x17e ∗ ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗
      m.Block kpkClonePtr 1568) ⊢
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS := by
  have _ := hf_le
  simp only [← ptsToU128_pair_eq,
    (split32_qpair _ .full ourIk.publicKey.bytes.toList (by simp)).symm,
    (split32_qpair _ .full ourIdSk.bytes.toList (by simp)).symm,
    (split32_qpair _ .full baseKp.publicKey.bytes.toList (by simp)).symm,
    (split32_qpair _ .full baseKp.privateKey.bytes.toList (by simp)).symm,
    (split32_qpair _ .full bundle.identityKey.publicKey.bytes.toList (by simp)).symm,
    (split32_qpair _ .full bundle.signedPreKeyPublic.bytes.toList (by simp)).symm]
  dsimp only [InitiateParams75c]
  rw [show KeyPairAt (spF + 0x388#64) .full baseKp =
      (⌜(spF + 0x388#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PublicKeyAt (spF + 0x388#64) .full baseKp.publicKey ∗
        PrivateKeyAt ((spF + 0x388#64) + 32#64) .full baseKp.privateKey) from rfl]
  dsimp only [IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  rw [pure_eq_emp ⟨hkpk_ne, hkpk_bnd⟩, pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
    pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
    pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
    pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

set_option maxHeartbeats 400000 in
private theorem bug06_base_kp_340_to_3c8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortP Keep : SepProp} {rb0 r1 : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    {dqB dqTape : Dfrac} (bundle : PreKeyBundleData) (tape0 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 1200 + pops.callStack ≤ rem)
    (hsp : r1.sp = rb0.sp - 7408#64) (hx0 : r1.x0 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx1 : r1.x1 = 32#64) (hx19 : r1.x19 = sretPtr)
    (hx21 : r1.x21 = (rb0.sp - 7408#64) + 0x298#64)
    (hx23 : r1.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r1)
    (hk : ∀ (r2 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      let np1 := nextPtr + BitVec.ofNat 64 (min tape0.length 32)
      let tape1 := tape0.drop 32
      r2.sp = spF → r2.x0 = idPtr → r2.x8 = pl.atomAddr identityStoreVtAtom.id →
      r2.x19 = sretPtr → r2.x20 = spF + 0x8b0#64 → r2.x21 = spF + 0x298#64 →
      r2.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r2 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x3c8#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          KeyPairAt (spF + 0x298#64) .full baseKp ∗
          PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗
          OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
          ptsToUninit (spF + 0x308#64) 0x2d0 ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          CoinsState pl dqTape np1 tape1 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x340#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x298#64) 0x340 ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape nextPtr tape0 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x340
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x37c
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x394
  have _ := hsp0; have _ := hf_le; have _ := hrem
  intro spF
  have h298_64 : (spF + 0x298#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h2d8_32 : (spF + 0x2d8#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h300_8 : (spF + 0x300#64).toNat + 8 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h298_sp := uninit_seg (spF + 0x298#64) [32, 32, 32, 8, 8, 0x2d0] (N := 0x340)
  have h5f0_sp := uninit_seg (spF + 0x5f0#64) [0x9f0, 32, 0x600, 32, 0x670] (N := 0x16a0)
  dsimp only [UninitSegments] at h298_sp h5f0_sp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h298_sp h5f0_sp
  sep_rw [Entails.of_eq h298_sp]; sep_rw [Entails.of_eq h5f0_sp]
  rw [regs_eq_of_fields r1
    ({ r1 with
        sp := spF, x0 := spF + 0x1600#64, x1 := 32#64, x19 := sretPtr,
        x21 := spF + 0x298#64, x23 := spF + 0x80#64, x29 := spF + 0x1c90#64 })
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h21 := hx21) (h23 := hx23) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (coins_fill_uninit_drop_ctx_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) nextPtr 32 tape0
    hpl.coins hctx.coins)
  have hcsC := ‹CalleeSavedPreserved _ _›; rw [drop_min_length_eq tape0 32]
  have h32 : (coinsDraw tape0 32).1.length = 32 := coinsDraw_fst_length tape0 32
  obtain ⟨b0, mid30, b31, hl30, hraw_eq, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hsp_raw : ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (coinsDraw tape0 32).1 =
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full b0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full b31) := by
    rw [hraw_eq]; dsimp only [ptsToU8]
    have a1 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full)
      (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [hl30])
    have a2 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1601#64) (dq := .full)
      (bs1 := mid30) (bs2 := [b31]) (by simp [hl30])
    rw [show BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = 1#64 from rfl,
      show ((rb0.sp - 7408#64) + 0x1600#64) + 1#64 = (rb0.sp - 7408#64) + 0x1601#64 by bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30],
      show ((rb0.sp - 7408#64) + 0x1601#64) + 30#64 = (rb0.sp - 7408#64) + 0x161f#64 by bv_omega] at a2
    rw [List.append_assoc, a1, a2]
  sep_rw [Entails.of_eq hsp_raw]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x36c
  have hjoin_cl : ∀ (v0 v31 : BitVec 8),
      v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full v0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := by
    rintro _ _ rfl rfl; rw [hcl_eq]; dsimp only [ptsToU8]
    have a1 := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full)
      (bs1 := [b0 &&& 0xf8#8]) (bs2 := mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    have a2 := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1601#64) (dq := .full)
      (bs1 := mid30) (bs2 := [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    rw [show BitVec.ofNat 64 ([b0 &&& 0xf8#8] : List (BitVec 8)).length = 1#64 from rfl,
      show ((rb0.sp - 7408#64) + 0x1600#64) + 1#64 = (rb0.sp - 7408#64) + 0x1601#64 by bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30],
      show ((rb0.sp - 7408#64) + 0x1601#64) + 30#64 = (rb0.sp - 7408#64) + 0x161f#64 by bv_omega] at a2
    rw [a2, a1, ← List.append_assoc]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (hjoin_cl _ _
      (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]
          match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
      (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth,
            BitVec.getElem_or, BitVec.getElem_and]
          match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  have hcl32 : (clampScalarBytes (coinsDraw tape0 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0x1600#64) .full _ hcl32)]
  sym_steps to 0x37c
  have hfe0_join :
      (ptsToU128 ((rb0.sp - 7408#64) + 0xfe0#64) .full
          (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ∗
        ptsToU128 ((rb0.sp - 7408#64) + 0xff0#64) .full
          (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32).symm
  sep_rw [Entails.of_eq hfe0_join]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (split32_qpair ((rb0.sp - 7408#64) + 0x1600#64) .full _ hcl32).symm)]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 32 hcl32
    (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_derive_pub_ok ((rb0.sp - 7408#64) + 0x298#64)
    ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape0 32).1))
  have hcsD := ‹CalleeSavedPreserved _ _›
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x394
  sep_rw [Entails.of_eq hfe0_join]
  sep_rw [Entails.of_eq (show ptsTo ((rb0.sp - 7408#64) + 0x2b8#64) .full
      (leBytes128 (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ++
        leBytes128 (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7408#64) + 0x2b8#64) .full (clampScalarBytes (coinsDraw tape0 32).1) by
    rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ hcl32])]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.x25519_static_drop_ok ((rb0.sp - 7408#64) + 0xfe0#64)
    (clampScalarBytes (coinsDraw tape0 32).1))
  have hcsX := ‹CalleeSavedPreserved _ _›
  sep_rw [Entails.of_eq (by simpa only [spF] using h5f0_sp.symm)]
  refine reaches_apply_sub (by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        fold_initKeyPairFromRaw32 ((rb0.sp - 7408#64) + 0x298#64) h32 h298_64)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (preKeyBundle_spk_preKeyId m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (publicKeyAt_as_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic)]
  sym_open_inv as ⟨hspk_bnd⟩
  refine reaches_apply_sub
    (optPreKeyIdAt_reloc_u64 (bundlePtr + 0x70#64) ((rb0.sp - 7408#64) + 0x300#64) dqB
      bundle.preKeyId h300_8)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wOptId⟩; dsimp only [InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x3c8; sym_bind_regs rOut
  have hfold_spk_src :
      (ptsToU64 (bundlePtr + 0x18#64) dqB (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU64 (bundlePtr + 0x20#64) dqB
          (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
        ptsToU128 (bundlePtr + 0x28#64) dqB
          (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
      PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp hspk_bnd, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hfold_spk_dst :
      (ptsToU64 ((rb0.sp - 7408#64) + 0x2d8#64) .full
          (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x2e0#64) .full
          (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
        ptsToU128 ((rb0.sp - 7408#64) + 0x2e8#64) .full
          (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
      PublicKeyAt ((rb0.sp - 7408#64) + 0x2d8#64) .full bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp h2d8_32, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_spk_src (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hfold_spk_dst (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 0x70#64) dqB wOptId)
          (OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId))
        (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 7408#64) + 0x300#64) .full wOptId)
            (OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId))
          (by sep_frame; exact Entails.rfl)
          (reaches_apply_sub (sepImp_mp_swap
              (PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗
                OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId)
              (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
            (by sep_frame; exact Entails.rfl) ?_))))
  exact Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm)
    (hk rOut rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only [rOut]; exact simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsC) hcsD) hcsX))

set_option maxHeartbeats 400000 in
private theorem bug06_idkp_3c8_to_574 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 r2 : MachineRegs} {rem pa1 sa1 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hpa1 : 132608 + sops.keyPollPhys ≤ pa1) (hsa1 : 32 + sops.keyPollSlots ≤ sa1)
    (hsp2 : r2.sp = rb0.sp - 7408#64) (hx0_2 : r2.x0 = idPtr)
    (hx8_2 : r2.x8 = pl.atomAddr identityStoreVtAtom.id) (hx19_2 : r2.x19 = sretPtr)
    (hx20_2 : r2.x20 = (rb0.sp - 7408#64) + 0x8b0#64)
    (hx21_2 : r2.x21 = (rb0.sp - 7408#64) + 0x298#64)
    (hx29_2 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd2 : SimdCsEq rb0 r2)
    (hok : ∀ pa2 sa2 (r3 : MachineRegs),
      let spF := rb0.sp - 7408#64
      pa1 - (132608 + sops.keyPollPhys) ≤ pa2 → sa1 - (32 + sops.keyPollSlots) ≤ sa2 →
      r3.sp = spF → r3.x2 = bundlePtr + 0x78#64 → r3.x8 = spF + 0x298#64 →
      r3.x9 = spF + 0x2d8#64 → r3.x10 = spF + 0x308#64 → r3.x19 = sretPtr →
      r3.x22 = spF + 0x80#64 → r3.x23 = spF + 0x80#64 → r3.x27 = spF + 0x30f#64 →
      r3.x29 = spF + 0x1c90#64 →
      r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0 →
      r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 →
      SimdCsEq rb0 r3 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x574#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          KeyPairAt (spF + 0x298#64) .full baseKp ∗
          PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗
          OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
          IdentityKeyPairAt (spF + 0x308#64) .full ourIk ourIdSk ∗
          ptsToUninit (spF + 0x348#64) 0x290 ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x3c8#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spF + 0x298#64) .full baseKp ∗
        PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗
        OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
        ptsToUninit (spF + 0x308#64) 0x2d0 ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x508
  have _ := hrem
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h1600_al : (spF + 0x1600#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h1600_72 : (spF + 0x1600#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h308_64 : (spF + 0x308#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa16 : mallocPhysCost 16 ≤ pa1 :=
    Nat.le_trans (by decide : mallocPhysCost 16 ≤ 132608) (by omega)
  have hsa16 : mallocSlotsCost 16 ≤ sa1 :=
    Nat.le_trans (by decide : mallocSlotsCost 16 ≤ 32) (by omega)
  refine reaches_pers_extract (vt_slot_get_id_kp_ok hctx.storesVt) ?_; sym_open_inv
  have h308_sp0 := uninit_seg (spF + 0x308#64) [0x2b8, 8, 8, 8] (N := 0x2d0)
  have h5f0_sp0 := uninit_seg (spF + 0x5f0#64) [0x1010, 72, 0x648] (N := 0x16a0)
  dsimp only [UninitSegments] at h308_sp0 h5f0_sp0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h308_sp0 h5f0_sp0
  sep_rw [Entails.of_eq h308_sp0]; sep_rw [Entails.of_eq h5f0_sp0]
  rw [regs_eq_of_fields r2
    ({ r2 with
        sp := spF, x0 := idPtr, x8 := pl.atomAddr identityStoreVtAtom.id,
        x19 := sretPtr, x20 := spF + 0x8b0#64, x21 := spF + 0x298#64, x29 := spF + 0x1c90#64 })
    (h0 := hx0_2) (h8 := hx8_2) (h19 := hx19_2) (h20 := hx20_2) (h21 := hx21_2)
    (h29 := hx29_2) (hsp := hsp2)]
  dsimp only [spF]; sym_steps to 0x3cc; sym_step; sym_bind_regs rC
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rC) (cap := rem)
    (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x3d0#64)
    (hs.get_id_kp_ok idPtr pa1 sa1) hspF_al rfl
    (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]
        rw [show rC.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rF hcsF => ?_
  rw [show rC.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt⟩
  refine reaches_pers_extract hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields rF
    ({ rF with
        sp := rb0.sp - 7408#64, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x19 := sretPtr,
        x20 := (rb0.sp - 7408#64) + 0x8b0#64, x21 := (rb0.sp - 7408#64) + 0x298#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt) (h19 := hcsF.x19_eq) (h20 := hcsF.x20_eq) (h21 := hcsF.x21_eq)
    (h29 := hcsF.x29_eq) (hsp := hcsF.sp_eq)]
  sym_steps to 0x3e8; sym_step; sym_bind_regs rPoll
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpaP : sops.keyPollPhys ≤ pa1 - mallocPhysCost 16 := by
    (have : mallocPhysCost 16 ≤ 132608 := by decide); omega
  have hsaP : sops.keyPollSlots ≤ sa1 - mallocSlotsCost 16 := by
    (have : mallocSlotsCost 16 ≤ 32 := by decide); omega
  refine reaches_blr_call (rb := rPoll) (cap := rem)
    (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x3ec#64)
    (hs.poll_get_id_kp_ok ((rb0.sp - 7408#64) + 0x1600#64) rF.x0 idPtr dqOwn dqFs entries chIdOwn
      (pa1 - mallocPhysCost 16) (sa1 - mallocSlotsCost 16))
    hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by dsimp only [getIdentityKeyPairPollSpec]
        rw [show rPoll.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_72, hv_idkp, hpaP, hsaP⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rP hcsP => ?_
  rw [show rPoll.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paP, saP, hpaP', hsaP'⟩
  have hsimdP : SimdCsEq rb0 rP := simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsF) hcsP
  refine reaches_pers_extract hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [hidkp]; dsimp only [PollReadyIdentityKeyPairResultOwn]
  sym_open_inv as ⟨pad7, _, hlpad7⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16,
      hsrc, hdst_pk, hdst_sk⟩ :=
    split_idKp_poll_some ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x308#64)
      ourIk ourIdSk h308_64
  rw [List.append_assoc] at hsrc
  refine reaches_apply_sub hsrc (by sep_frame; exact Entails.rfl) ?_
  let bs48 := ikTail25 ++ (skHead7 ++ mid16)
  have hl48 : bs48.length = 48 := by simp [bs48, hl25, hl7, hl16]
  sep_rw [Entails.of_eq (split_ptsTo_48_6x64 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) hl48)]
  have hsp0_split : ptsToUninit (rb0.sp - 7408#64) 0x80 =
      (ptsToUninit (rb0.sp - 7408#64) 0x78 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x78#64) 8) :=
    ptsToUninit_add (addr := rb0.sp - 7408#64) (m := 0x78) (n := 8) (by decide)
  have h308_sp := uninit_seg ((rb0.sp - 7408#64) + 0x308#64) [7, 16, 16, 16, 8, 1, 0x278] (N := 0x2b8)
  dsimp only [UninitSegments] at h308_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h308_sp
  sep_rw [Entails.of_eq hsp0_split]; sep_rw [Entails.of_eq h308_sp]
  sep_rw [Entails.of_eq (ok_5f0_split (rb0.sp - 7408#64))]
  refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x758#64) 7
    (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x308#64) 7
    (by sep_frame; exact Entails.rfl) fun v7 hv7 => ?_
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, rfl⟩ := obtain_bytes7 hv7
  rw [regs_eq_of_fields rP
    ({ rP with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x8b0#64,
        x21 := (rb0.sp - 7408#64) + 0x298#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsP.x19_eq) (h20 := hcsP.x20_eq) (h21 := hcsP.x21_eq)
    (h29 := hcsP.x29_eq) (hsp := hcsP.sp_eq)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x4cc; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_0]
  sym_steps to 0x4ec; simp only [leBytes32_word32_4, writeSlice_7_3]; sym_bind_regs rPreD
  refine bug06_opt_drop_4ec (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7408#64 from rfl]
  refine reaches_forget_boxed16Self rF.x0 idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  rw [regs_eq_of_fields rAD
    ({ rAD with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := rF.x0, x21 := rPreD.x21,
        x22 := 0#64, x23 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
        x24 := rPreD.x24, x25 := rPreD.x25, x26 := rPreD.x26, x27 := rPreD.x27, x28 := rPreD.x28,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq)
    (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq)
    (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  dsimp only [rPreD]; sym_steps to 0x508
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m rF.x0 16 paP saP hpl.runtime hs.runtimeCtx hm)
  have hcsDe := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (split_ptsTo_48_6x64 ((rb0.sp - 7408#64) + 0x1608#64) hl48).symm)]
  simp only [truncate8_zeroExtend64]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_pk hdst_sk
  dsimp only [InitiateLocals]
  sym_steps to 0x53c; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_3]
  sym_steps to 0x55c; simp only [leBytes32_word32_4, writeSlice_7_0]
  obtain ⟨hrep32, hrep16⟩ :=
    repack_48_32_16 (bs32 := ikTail25 ++ skHead7) (bs16 := mid16) (by simp [hl25, hl7]) hl16
  have hbs48_eq : bs48 = (ikTail25 ++ skHead7) ++ mid16 := (List.append_assoc _ _ _).symm
  rw [← hbs48_eq] at hrep32 hrep16
  sep_rw [Entails.of_eq (ok_30f_join (rb0.sp - 7408#64) hrep32)]
  refine reaches_apply_sub hdst_pk (by sep_frame; exact Entails.rfl) ?_
  have hpk_q : PublicKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey =
      (ptsToU128 ((rb0.sp - 7408#64) + 0x308#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
        ptsToU128 ((rb0.sp - 7408#64) + 0x318#64) .full
          (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp (by dsimp only [spF] at h308_64; omega), emp_sepConj]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      split32_qpair ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey.bytes.toList (by simp)
  sep_rw [Entails.of_eq hpk_q]; sym_steps to 0x574; sym_bind_regs rOut
  sep_rw [Entails.of_eq hpk_q.symm]; rw [hrep16]
  refine reaches_apply_sub hdst_sk (by sep_frame; exact Entails.rfl) ?_
  have hfold_idkp :
      (PublicKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey ∗
        PrivateKeyAt ((rb0.sp - 7408#64) + 0x328#64) .full ourIdSk) ⊢
      IdentityKeyPairAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk ourIdSk := by
    dsimp only [IdentityKeyPairAt, KeyPairAt]
    rw [pure_eq_emp h308_64, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.rfl
  refine reaches_apply_sub hfold_idkp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hsp0_split.symm]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x748#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u8 ((rb0.sp - 7408#64) + 0x750#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x758#64) 7 rfl
            (by sep_frame; exact Entails.rfl) ?_))))
  sep_rw [Entails.of_eq (ok_5f0_split (rb0.sp - 7408#64)).symm]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 8 rfl
    (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1608#64) 48 hl48
      (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1638#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u8 ((rb0.sp - 7408#64) + 0x1640#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1641#64) 7 hlpad7
            (by sep_frame; exact Entails.rfl) ?_))))
  have hm348 := uninit_seg ((rb0.sp - 7408#64) + 0x348#64) [0x278, 8, 8, 8] (N := 0x290)
  have hm5f0 := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x1010, 8, 48, 8, 1, 7, 0x648] (N := 0x16a0)
  have hpa_bound : pa1 - (132608 + sops.keyPollPhys) ≤ paP := by
    (have : mallocPhysCost 16 ≤ 132608 := by decide); omega
  have hsa_bound : sa1 - (32 + sops.keyPollSlots) ≤ saP := by
    (have : mallocSlotsCost 16 ≤ 32 := by decide); omega
  exact Reaches.mono_pre
    (by rw [hm348, hm5f0]; dsimp only [UninitSegments, InitiateLocals]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok paP saP rOut hpa_bound hsa_bound rfl (by dsimp only [rOut]) (by dsimp only [rOut])
      (by dsimp only [rOut]) (by dsimp only [rOut]) rfl rfl rfl (by dsimp only [rOut]) rfl
      (by dsimp only [rOut]) (by dsimp only [rOut])
      (by dsimp only [rOut]; exact simdCsEq_of_cs (simdCsEq_of_cs hsimdP hcsD) hcsDe))

set_option maxHeartbeats 400000 in
private theorem bug06_clone_stage_574_to_6e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 r3 : MachineRegs} {rem pa2 sa2 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqL dqB : Dfrac} {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 1200 + m.mallocStackNeed ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hopk_none : bundle.preKeyPublic = none)
    (hpa2 : 207872 ≤ pa2) (hsa2 : 32 ≤ sa2)
    (hsp : r3.sp = rb0.sp - 7408#64) (hx2 : r3.x2 = bundlePtr + 0x78#64)
    (hx8 : r3.x8 = (rb0.sp - 7408#64) + 0x298#64)
    (hx9 : r3.x9 = (rb0.sp - 7408#64) + 0x2d8#64)
    (hx10 : r3.x10 = (rb0.sp - 7408#64) + 0x308#64) (hx19 : r3.x19 = sretPtr)
    (hx22 : r3.x22 = (rb0.sp - 7408#64) + 0x80#64)
    (hx23 : r3.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx27 : r3.x27 = (rb0.sp - 7408#64) + 0x30f#64)
    (hx29 : r3.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hv0 : r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0)
    (hv1 : r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)
    (hsimd : SimdCsEq rb0 r3)
    (hk : ∀ (kpkClonePtr : BitVec 64) (r5 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      r5.sp = spF → r5.x19 = sretPtr → r5.x20 = spF + 0x348#64 → r5.x21 = spF + 0x388#64 →
      r5.x22 = spF + 0x408#64 → r5.x23 = spF + 0x80#64 → r5.x24 = spF + 0x3e8#64 →
      r5.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r5 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x6e8#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          m.Heap (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x574#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spF + 0x298#64) .full baseKp ∗
        PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗
        OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
        IdentityKeyPairAt (spF + 0x308#64) .full ourIk ourIdSk ∗
        ptsToUninit (spF + 0x348#64) 0x290 ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        m.Heap pa2 sa2 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x5d8
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x5e4
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x5f8
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x610
  have _ := hsp0; have _ := hf_le; have _ := hrem
  intro spF
  sep_rw [Entails.of_eq (spF_5f0_split spF)]
  dsimp only [KeyPairAt, IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  sym_open_inv as ⟨h298_64, h298_pub, h298_priv, h2d8_32, h308_64, h308_pub, h308_priv⟩
  sep_rw [Entails.of_eq (split32_qpair (spF + 0x298#64) .full baseKp.publicKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spF + 0x298#64) + 32#64) .full baseKp.privateKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair (spF + 0x2d8#64) .full bundle.signedPreKeyPublic.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spF + 0x308#64) + 32#64) .full ourIdSk.bytes.toList (by simp))]
  refine reaches_apply_sub (preKeyBundle_ik_kpk m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (rustBoxSlice_1568_lens m.Block (bundlePtr + 0x58#64) dqB hkpk_len)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkSrcPtr, hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne; have _ := hkpk_bnd
  have hunf_ik : IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ⊢
      ⌜(bundlePtr + 0x78#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU128 (bundlePtr + 0x78#64) dqB (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
      ptsToU128 ((bundlePtr + 0x78#64) + 16#64) dqB
        (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)]
    exact Entails.rfl
  refine reaches_apply_sub hunf_ik (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨hik_bnd⟩
  let r3' : MachineRegs :=
    { r3 with
        sp := spF, x2 := bundlePtr + 0x78#64, x8 := spF + 0x298#64,
        x9 := spF + 0x2d8#64, x10 := spF + 0x308#64, x19 := sretPtr, x22 := spF + 0x80#64,
        x23 := spF + 0x80#64, x27 := spF + 0x30f#64, x29 := spF + 0x1c90#64,
        simd :=
          { r3.simd with
              v0 := word128OfBytesLE ourIk.publicKey.bytes.toList 0,
              v1 := word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 } }
  have hr3 : r3 = r3' := by
    cases r3 with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
      cases simd; dsimp only [r3'] at *; subst_vars; rfl
  rw [hr3]; dsimp only [r3', spF, InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x5d8; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx)
  have hcsS := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x5e4
  have hpa_1568 : mallocPhysCost 1568 ≤ pa2 :=
    Nat.le_trans (by decide : mallocPhysCost 1568 ≤ 207872) hpa2
  have hsa_1568 : mallocSlotsCost 1568 ≤ sa2 :=
    Nat.le_trans (by decide : mallocSlotsCost 1568 ≤ 32) hsa2
  have hpure_al : 1 ≤ (1568#64 : BitVec 64).toNat ∧ (1568#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (1568#64 : BitVec 64).toNat ∧
      mallocPhysCost (1568#64 : BitVec 64).toNat ≤ pa2 ∧
      mallocSlotsCost (1568#64 : BitVec 64).toNat ≤ sa2 :=
    ⟨by decide, by decide, by decide, by decide, hpa_1568, hsa_1568⟩
  have _ := hpa_1568; have _ := hsa_1568
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hs.runtimeCtx hm)
  have hcsA := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hkpk_cne, _, _, hkpk_cbnd⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_branch hcz
  · exact False.elim (hkpk_cne (beq_iff_eq.mp hcz))
  · sym_steps to 0x5f8; sym_bind_regs rMc
    let kpkClonePtr := rMc.x0
    have hdst_mc : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
      simp [hkpk_len]; omega
    have hsrc_mc : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
      dsimp only [rMc]; simp [hkpk_len]; omega
    have hlen_mc : bundle.kyberPreKeyPublicRaw.length =
        (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by simp [hkpk_len]
    rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length }
      (h2 := by dsimp only [rMc]; rw [hkpk_len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok dqB bundle.kyberPreKeyPublicRaw hpl.sym_memcpy hctx.memcpy)
    have hcsM := ‹CalleeSavedPreserved _ _›
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)).symm)]
    have hfold_ik_src : ptsTo (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList ⊢
        IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey := by
      dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp hik_bnd, emp_sepConj]; exact Entails.rfl
    have hfold_ourIk : ptsTo ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey.bytes.toList ⊢
        IdentityKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk := by
      dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp h308_pub, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hfold_ik_src (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub hfold_ourIk (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap
            (ptsToU64 (bundlePtr + 0x58#64) dqB kpkSrcPtr ∗
              ptsToU64 ((bundlePtr + 0x58#64) + 8#64) dqB 1568#64 ∗
              ptsTo kpkSrcPtr dqB bundle.kyberPreKeyPublicRaw)
            (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw))
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block localPtr dqL lName lDev)
            (by sep_frame; exact Entails.rfl) ?_)))
    sym_open_inv as ⟨lDev32, hlDev32⟩
    refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block remotePtr dqR rName rDev)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rDev32, hrDev32⟩
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x610
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.identity_key_same_account_ok ((rb0.sp - 7408#64) + 0x308#64) localPtr
      (bundlePtr + 0x78#64) remotePtr .full dqL dqB dqR ourIk lName lDev32
      bundle.identityKey rName rDev32)
    have hcsI := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hsame_x0⟩
    refine reaches_apply_sub (hlDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block localPtr dqL lName lDev32)
      (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (hrDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block remotePtr dqR rName rDev32)
        (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap
            (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ∗
              IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey)
            (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
          (by sep_frame; exact Entails.rfl)
          (cleanup_684 (rb0.sp - 7408#64) baseKp bundle.signedPreKeyPublic ourIk ourIdSk
            (bundlePtr + 0x58#64) h298_64 h298_pub h298_priv (by sep_frame; exact Entails.rfl) ?_)))
    have hsp0_split : ptsToUninit (rb0.sp - 7408#64) 0x80 =
        (ptsToUninit (rb0.sp - 7408#64) 0x78 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x78#64) 8) :=
      ptsToUninit_add (addr := rb0.sp - 7408#64) (m := 0x78) (n := 8) (by decide)
    have h308_sp := uninit_seg ((rb0.sp - 7408#64) + 0x308#64)
      [0x40, 32, 32, 32, 32, 32, 32, 32, 8, 8, 1, 32, 1, 0x17e] (N := 0x2d0)
    dsimp only [UninitSegments] at h308_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h308_sp
    sep_rw [Entails.of_eq hsp0_split]; sep_rw [Entails.of_eq h308_sp]
    refine reaches_apply_sub (preKeyBundle_opk m.Block bundlePtr dqB bundle)
      (by sep_frame; exact Entails.rfl) ?_
    have hopk_open : OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic ⊢
        (sepExists fun tail32 =>
          ⌜(bundlePtr + 0x9c#64).toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
            ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗ ptsTo (bundlePtr + 0x9d#64) dqB tail32) := by
      rw [hopk_none]; dsimp only [OptPublicKeyAt]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    refine reaches_apply_sub hopk_open (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨tail32, hopk_bnd, hl32⟩
    refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x439#64) 32
      (by sep_frame; exact Entails.rfl) fun dst32 hdst32 => ?_
    let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
    sym_bind_regs rAfterI
    rw [regs_eq_of_fields rAfterI { rAfterI with x0 := if selfS then 1#64 else 0#64 }
      (h0 := hsame_x0)]
    sym_steps to 0x6e8
    rw [show BitVec.truncate 8 (if selfS then 1#64 else 0#64 : BitVec 64) =
      if selfS then 1#8 else 0#8 by cases selfS <;> rfl]
    sym_bind_regs rOut
    have hopk_dst : (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x439#64) .full dst32) ⊢
        OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic := by
      rw [hopk_none]; dsimp only [OptPublicKeyAt]
      refine Entails.trans ?_ (sepExists_intro _ dst32)
      rw [pure_eq_emp ⟨by bv_omega, hdst32⟩, emp_sepConj,
        show ((rb0.sp - 7408#64) + 0x438#64) + 1#64 = (rb0.sp - 7408#64) + 0x439#64 by bv_omega]
      exact Entails.rfl
    have hopk_src : (ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗
        ptsTo (bundlePtr + 0x9d#64) dqB tail32) ⊢
        OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic := by
      rw [hopk_none]; dsimp only [OptPublicKeyAt]
      refine Entails.trans ?_ (sepExists_intro _ tail32)
      rw [pure_eq_emp ⟨hopk_bnd, hl32⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl
    refine reset_5f0_16a0 (rb0.sp - 7408#64) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub hopk_dst (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub hopk_src (by sep_frame; exact Entails.rfl)
          (reaches_apply_sub (sepImp_mp_swap
              (OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic)
              (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
            (by sep_frame; exact Entails.rfl)
            (reaches_apply_sub (fold_params75c m (rb0.sp - 7408#64) kpkClonePtr baseKp bundle
                ourIk ourIdSk selfS (by bv_omega) hkpk_cne (by dsimp only [kpkClonePtr, rMc]; omega))
              (by sep_frame; exact Entails.rfl) ?_))))
    exact Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm)
      (hk kpkClonePtr rOut rfl rfl rfl rfl rfl rfl rfl rfl
        (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsS) hcsA) hcsM) hcsI)))

set_option maxHeartbeats 400000 in
/-- Combined happy-path Step 1 (`0x340..0x6e8`) for Bug06's mutated `initiate`. -/
theorem bug06_step1_340_to_6e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    {dqR dqL dqB dqOwn dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8} {chIdOwn : DirChanges}
    (bundle : PreKeyBundleData) (tape0 : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 1200 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hopk_none : bundle.preKeyPublic = none)
    (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hpa1 : 340480 + sops.keyPollPhys ≤ pa1) (hsa1 : 64 + sops.keyPollSlots ≤ sa1)
    (hsp : r1.sp = rb0.sp - 7408#64) (hx0 : r1.x0 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx1 : r1.x1 = 32#64) (hx19 : r1.x19 = sretPtr)
    (hx21 : r1.x21 = (rb0.sp - 7408#64) + 0x298#64)
    (hx23 : r1.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r1)
    (hok : ∀ (kpkClonePtr : BitVec 64) pa2 sa2 (r5 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      let np1 := nextPtr + BitVec.ofNat 64 (min tape0.length 32)
      let tape1 := tape0.drop 32
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      pa1 - (340480 + sops.keyPollPhys) ≤ pa2 → sa1 - (64 + sops.keyPollSlots) ≤ sa2 →
      r5.sp = spF → r5.x19 = sretPtr → r5.x20 = spF + 0x348#64 → r5.x21 = spF + 0x388#64 →
      r5.x22 = spF + 0x408#64 → r5.x23 = spF + 0x80#64 → r5.x24 = spF + 0x3e8#64 →
      r5.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r5 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x6e8#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          CoinsState pl dqTape np1 tape1 ∗ openatCap ∗ fsEntries dqFs entries ∗
          m.Heap pa2 sa2 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x340#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x298#64) 0x340 ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape nextPtr tape0 ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa1 sa1 ∗ Keep) post := by
  intro spF
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (bug06_base_kp_340_to_3c8 (rb0 := rb0) (r1 := r1) (rem := rem) (dqB := dqB) (dqTape := dqTape)
      (Keep := ptsToUninit spF 0x80 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr bundle tape0 hpl hctx hproto
      hsp0 hf_le (by omega) hsp hx0 hx1 hx19 hx21 hx23 hx29 hsimd
      fun r2 h2_sp h2_0 h2_8 h2_19 h2_20 h2_21 h2_29 h2_simd => ?_)
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (bug06_idkp_3c8_to_574 (rb0 := rb0) (r2 := r2) (rem := rem) (pa1 := pa1) (sa1 := sa1)
      (dqOwn := dqOwn) (dqFs := dqFs) (entries := entries) (chIdOwn := chIdOwn)
      (Keep := CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32))
      bundle ourIk ourIdSk hpl hctx hm hs hsp0 hf_le (by omega) hv_idkp hidkp
      (by omega) (by omega) h2_sp h2_0 h2_8 h2_19 h2_20 h2_21 h2_29 h2_simd
      fun pa2 sa2 r3 hpa2 hsa2 h3_sp h3_2 h3_8 h3_9 h3_10 h3_19 h3_22 h3_23 h3_27 h3_29
          hv0 hv1 h3_simd => ?_)
  exact Reaches.mono_pre (by sep_perm)
    (bug06_clone_stage_574_to_6e8 (rb0 := rb0) (r3 := r3) (rem := rem) (pa2 := pa2) (sa2 := sa2)
      (dqR := dqR) (dqL := dqL) (dqB := dqB) (rName := rName) (lName := lName)
      (rDev := rDev) (lDev := lDev)
      (Keep := DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗
        openatCap ∗ fsEntries dqFs entries ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32))
      bundle ourIk ourIdSk hpl hctx hm hproto hs hsp0 hf_le (by omega) hkpk_len hopk_none
      (by omega) (by omega) h3_sp h3_2 h3_8 h3_9 h3_10 h3_19 h3_22 h3_23 h3_27 h3_29
      hv0 hv1 h3_simd
      fun kpkClonePtr r5 h5_sp h5_19 h5_20 h5_21 h5_22 h5_23 h5_24 h5_29 h5_simd =>
        Reaches.mono_pre (by sep_perm)
          (hok kpkClonePtr (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) r5
            (by (have : mallocPhysCost 1568 ≤ 207872 := by decide); omega)
            (by (have : mallocSlotsCost 1568 ≤ 32 := by decide); omega)
            h5_sp h5_19 h5_20 h5_21 h5_22 h5_23 h5_24 h5_29 h5_simd))

/-! ## 5. Happy-Path Step 2 (`0x6e8..0xaf4`): `secBuf` + `dh1..dh3` (`opk = none`) -/

set_option maxHeartbeats 600000 in
/-- Happy-path Step 2 (`0x6e8..0xaf4`): allocates `secBuf (192 B)`, computes `dh1..dh3` (all
non-zero), skips `dh4` (`opk = none`), and reaches `0xaf4` with `secPrefix` (`128 B`). -/
theorem bug06_step2_6e8_to_af4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Frame : SepProp} {rb0 r5 : MachineRegs} {rem pa2 sa2 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hopk_none : bundle.preKeyPublic = none)
    (hdh1 : ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList ==
      List.replicate 32 0#8) = false)
    (hdh2 : ((x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false)
    (hdh3 : ((x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList ==
      List.replicate 32 0#8) = false)
    (hpa2 : 1039360 ≤ pa2) (hsa2 : 160 ≤ sa2)
    (hsp : r5.sp = rb0.sp - 7408#64) (hx19 : r5.x19 = sretPtr)
    (hx20 : r5.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : r5.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r5.x22 = (rb0.sp - 7408#64) + 0x408#64)
    (hx23 : r5.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx24 : r5.x24 = (rb0.sp - 7408#64) + 0x3e8#64)
    (hx29 : r5.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r5)
    (hok : ∀ (secBuf : BitVec 64) pa3 sa3 (r7 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
      let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      pa2 - 1039360 ≤ pa3 → sa2 - 160 ≤ sa3 →
      r7.sp = spF → r7.x19 = sretPtr → r7.x20 = spF + 0x348#64 → r7.x21 = spF + 0x388#64 →
      r7.x22 = spF + 0x408#64 → r7.x23 = spF + 0x80#64 → r7.x29 = spF + 0x1c90#64 →
      SimdCsEq rb0 r7 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xaf4#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spF + 0x5f0#64) 0x1670 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗
          ptsToUninit (spF + 0x1c78#64) 0x18 ∗
          ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
          m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Frame) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x6e8#64)
      (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗
        ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ m.Heap pa2 sa2 ∗ Frame) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x6e8
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x6f4
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x72c
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x78c
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x7a4
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x804
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x868
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x880
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x900
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x968
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x980
  have _ := hsp0; have _ := hf_le; have _ := hrem
  have hc192 : mallocPhysCost 192 ≤ 207872 ∧ mallocSlotsCost 192 ≤ 32 := ⟨by decide, by decide⟩
  have hc32 : mallocPhysCost 32 ≤ 207872 ∧ mallocSlotsCost 32 ≤ 32 := ⟨by decide, by decide⟩
  intro spF
  have h5f0_sp := uninit_seg (spF + 0x5f0#64) [0x3b0, 16, 16, 0xc40, 24, 0x648, 16, 8, 0x18] (N := 0x16a0)
  dsimp only [UninitSegments] at h5f0_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5f0_sp
  sep_rw [Entails.of_eq h5f0_sp]
  refine reaches_apply_sub (params75c_dh_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r5
    ({ r5 with
        sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64,
        x22 := spF + 0x408#64, x23 := spF + 0x80#64, x24 := spF + 0x3e8#64,
        x29 := spF + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23)
    (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx)
  have hcsS := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x6f4; sym_bind_regs rReq
  rw [regs_eq_of_fields rReq { rReq with x0 := 192#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
  have hpa192 : mallocPhysCost (192#64 : BitVec 64).toNat ≤ pa2 := by
    change mallocPhysCost 192 ≤ pa2; omega
  have hsa192 : mallocSlotsCost (192#64 : BitVec 64).toNat ≤ sa2 := by
    change mallocSlotsCost 192 ≤ sa2; omega
  have hpure_al : 1 ≤ (192#64 : BitVec 64).toNat ∧ (192#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (192#64 : BitVec 64).toNat ∧
      mallocPhysCost (192#64 : BitVec 64).toNat ≤ pa2 ∧
      mallocSlotsCost (192#64 : BitVec 64).toNat ≤ sa2 :=
    ⟨by decide, by decide, by decide, by decide, hpa192, hsa192⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hs.runtimeCtx hm)
  have hcsA := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hsec_ne, _, _, hsec_bnd0⟩
  have hsec_bnd : _ + 192 ≤ 2 ^ 64 := Nat.add_le_add_right hsec_bnd0 192
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_branch hsz
  · exact False.elim (hsec_ne (beq_iff_eq.mp hsz))
  · sym_bind_regs rAl; let secBuf := rAl.x0
    have hsec_sp := uninit_seg secBuf [32, 32, 32, 32, 64] (N := 192)
    dsimp only [UninitSegments] at hsec_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsec_sp
    sep_rw [Entails.of_eq hsec_sp]; sym_steps to 0x72c
    have hff : ∀ v : BitVec 128, v = BitVec.allOnes 128 →
        leBytes128 v ++ leBytes128 v = List.replicate 32 0xff#8 := by rintro _ rfl; decide
    rw [hff _ (by decide)]
    have hpaA_ge : pa2 - 207872 ≤ pa2 - mallocPhysCost 192 := Nat.sub_le_sub_left hc192.1 pa2
    have hsaA_ge : sa2 - 32 ≤ sa2 - mallocSlotsCost 192 := Nat.sub_le_sub_left hc192.2 sa2
    generalize hpaA_eq : pa2 - mallocPhysCost 192 = paA at hpaA_ge ⊢
    generalize hsaA_eq : sa2 - mallocSlotsCost 192 = saA at hsaA_ge ⊢
    clear hpure_al hpaA_eq hsaA_eq
    have hsimdA : SimdCsEq rb0 _ := simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsS) hcsA)
    -- DH1
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64)
      ((rb0.sp - 7408#64) + 0x368#64) ((rb0.sp - 7408#64) + 0x3e8#64) .full .full
      ourIdSk bundle.signedPreKeyPublic paA saA)
    have hcs1 := ‹CalleeSavedPreserved _ _›
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    have hl1len : dh1.length = 32 := List.Vector.toList_length _
    refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paA saA
        ((rb0.sp - 7408#64) + 0x1600#64) ourIdSk bundle.signedPreKeyPublic hdh1)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh1Ptr, hdh1_ne, hdh1_bnd⟩; have _ := hdh1_ne; have _ := hdh1_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x78c; sym_bind_regs rM1
    have _ : rM1.x0.toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 := by
      rw [hl1len]; change rM1.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM1]; bv_omega
    have _ : rM1.x1.toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 := by
      rw [hl1len]; change rM1.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM1]; omega
    have _ : dh1.length = (BitVec.ofNat 64 dh1.length).toNat := by rw [hl1len]; rfl
    rw [regs_eq_of_fields rM1 { rM1 with x2 := BitVec.ofNat 64 dh1.length } (h2 := by rw [hl1len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok .full dh1 hpl.sym_memcpy hctx.memcpy)
    have hcsM1 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x7a4
    refine reaches_forget_ptsTo_len dh1Ptr 32 (bs := dh1) hl1len
      (by sep_frame; exact Entails.rfl) ?_
    have hpaB_ge : paA - 207872 ≤ paA - mallocPhysCost 32 := Nat.sub_le_sub_left hc32.1 paA
    have hsaB_ge : saA - 32 ≤ saA - mallocSlotsCost 32 := Nat.sub_le_sub_left hc32.2 saA
    generalize hpaB_eq : paA - mallocPhysCost 32 = paB at hpaB_ge ⊢
    generalize hsaB_eq : saA - mallocSlotsCost 32 = saB at hsaB_ge ⊢
    clear hpaB_eq hsaB_eq
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_rt_ctx m dh1Ptr 32 paB saB hpl.runtime hs.runtimeCtx hm)
    have hcsD1 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_1600 (p := (rb0.sp - 7408#64) + 0x1600#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8) dh1 32 rfl (by simp [hl1len]))]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x7e0
    -- DH2
    refine reaches_apply_sub (show PrivateKeyAt ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey ⊢
        ⌜((rb0.sp - 7408#64) + 0x3a8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsTo ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey.bytes.toList from Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨h3a8_bnd⟩
    sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0x3a8#64) .full
      baseKp.privateKey.bytes.toList (by simp))]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x804
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (split32_qpair ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey.bytes.toList (by simp)).symm)]
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (split32_qpair ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey.bytes.toList (by simp)).symm)]
    refine reaches_apply_sub (show ptsTo ((rb0.sp - 7408#64) + 0x3a8#64) .full
        baseKp.privateKey.bytes.toList ⊢
        PrivateKeyAt ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey by
      dsimp only [PrivateKeyAt]; rw [pure_eq_emp h3a8_bnd, emp_sepConj]; exact Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (show ptsTo ((rb0.sp - 7408#64) + 0x9a0#64) .full
        baseKp.privateKey.bytes.toList ⊢
        PrivateKeyAt ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey by
      dsimp only [PrivateKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64)
      ((rb0.sp - 7408#64) + 0x9a0#64) ((rb0.sp - 7408#64) + 0x3c8#64) .full .full
      baseKp.privateKey bundle.identityKey.publicKey paB saB)
    have hcs2 := ‹CalleeSavedPreserved _ _›
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    have hl2len : dh2.length = 32 := List.Vector.toList_length _
    refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paB saB
        ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.identityKey.publicKey hdh2)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh2Ptr, hdh2_ne, hdh2_bnd⟩; have _ := hdh2_ne; have _ := hdh2_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x868; sym_bind_regs rM2
    have _ : rM2.x0.toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 := by
      rw [hl2len]; change rM2.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM2]; bv_omega
    have _ : rM2.x1.toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 := by
      rw [hl2len]; change rM2.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM2]; omega
    have _ : dh2.length = (BitVec.ofNat 64 dh2.length).toNat := by rw [hl2len]; rfl
    rw [regs_eq_of_fields rM2 { rM2 with x2 := BitVec.ofNat 64 dh2.length } (h2 := by rw [hl2len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok .full dh2 hpl.sym_memcpy hctx.memcpy)
    have hcsM2 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x880
    refine reaches_forget_ptsTo_len dh2Ptr 32 (bs := dh2) hl2len
      (by sep_frame; exact Entails.rfl) ?_
    have hpaC_ge : paB - 207872 ≤ paB - mallocPhysCost 32 := Nat.sub_le_sub_left hc32.1 paB
    have hsaC_ge : saB - 32 ≤ saB - mallocSlotsCost 32 := Nat.sub_le_sub_left hc32.2 saB
    generalize hpaC_eq : paB - mallocPhysCost 32 = paC at hpaC_ge ⊢
    generalize hsaC_eq : saB - mallocSlotsCost 32 = saC at hsaC_ge ⊢
    clear hpaC_eq hsaC_eq
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_rt_ctx m dh2Ptr 32 paC saC hpl.runtime hs.runtimeCtx hm)
    have hcsD2 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x8f0
    refine reaches_forget_1600 (p := (rb0.sp - 7408#64) + 0x1600#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8 ++ dh1) dh2 64
      (by simp [dh1]) (by simp [hl2len]))]
    -- DH3
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x900
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64)
      ((rb0.sp - 7408#64) + 0x9a0#64) ((rb0.sp - 7408#64) + 0x3e8#64) .full .full
      baseKp.privateKey bundle.signedPreKeyPublic paC saC)
    have hcs3 := ‹CalleeSavedPreserved _ _›
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    have hl3len : dh3.length = 32 := List.Vector.toList_length _
    refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paC saC
        ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.signedPreKeyPublic hdh3)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh3Ptr, hdh3_ne, hdh3_bnd⟩; have _ := hdh3_ne; have _ := hdh3_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x968; sym_bind_regs rM3
    have _ : rM3.x0.toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 := by
      rw [hl3len]; change rM3.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM3]; bv_omega
    have _ : rM3.x1.toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 := by
      rw [hl3len]; change rM3.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM3]; omega
    have _ : dh3.length = (BitVec.ofNat 64 dh3.length).toNat := by rw [hl3len]; rfl
    rw [regs_eq_of_fields rM3 { rM3 with x2 := BitVec.ofNat 64 dh3.length } (h2 := by rw [hl3len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok .full dh3 hpl.sym_memcpy hctx.memcpy)
    have hcsM3 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x980
    refine reaches_forget_ptsTo_len dh3Ptr 32 (bs := dh3) hl3len
      (by sep_frame; exact Entails.rfl) ?_
    have hpa4_ge : paC - 207872 ≤ paC - mallocPhysCost 32 := Nat.sub_le_sub_left hc32.1 paC
    have hsa4_ge : saC - 32 ≤ saC - mallocSlotsCost 32 := Nat.sub_le_sub_left hc32.2 saC
    generalize hpa4_eq : paC - mallocPhysCost 32 = pa4 at hpa4_ge ⊢
    generalize hsa4_eq : saC - mallocSlotsCost 32 = sa4 at hsa4_ge ⊢
    clear hpa4_eq hsa4_eq
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_rt_ctx m dh3Ptr 32 pa4 sa4 hpl.runtime hs.runtimeCtx hm)
    have hcsD3 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x9f8
    refine reaches_forget_1600 (p := (rb0.sp - 7408#64) + 0x1600#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8 ++ dh1 ++ dh2) dh3 96
      (by simp [dh1, dh2]) (by simp [hl3len]))]
    -- OPK = none -> jump to 0xaf4
    refine reaches_apply_sub (show OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full
        bundle.preKeyPublic ⊢
        ∃ₛ tail32, ⌜((rb0.sp - 7408#64) + 0x438#64).toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
          ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗
          ptsTo (((rb0.sp - 7408#64) + 0x438#64) + 1#64) .full tail32 by
      rw [hopk_none]; exact Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨tail32, hopk_bnd, htail32⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xaf4; sym_bind_regs rOut
    refine reaches_apply_sub (show (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x439#64) .full tail32) ⊢
        OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic by
      rw [hopk_none]; dsimp only [OptPublicKeyAt]; refine Entails.trans ?_ (sepExists_intro _ tail32)
      rw [pure_eq_emp ⟨hopk_bnd, htail32⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_privKey (p := (rb0.sp - 7408#64) + 0x9a0#64) (sk := baseKp.privateKey)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap
      (PrivateKeyAt ((rb0.sp - 7408#64) + 0x368#64) .full ourIdSk ∗
        PrivateKeyAt ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x3c8#64) .full bundle.identityKey.publicKey ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
        OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic)
      (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
      (by sep_frame; exact Entails.rfl) ?_
    have h5f0_1670 := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x3b0, 32, 0xc40, 24, 0x648] (N := 0x1670)
    dsimp only [UninitSegments] at h5f0_1670
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5f0_1670
    refine reaches_apply_sub (Entails.of_eq h5f0_1670.symm) (by sep_frame; exact Entails.rfl) ?_
    have hsimdOut : SimdCsEq rb0 rOut :=
      simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs
        (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs
          hsimdA hcs1) hcsM1) hcsD1) hcs2) hcsM2) hcsD2) hcs3) hcsM3) hcsD3)
    have hsub5 : ∀ (a b c d e k : Nat),
        a - k ≤ b → b - k ≤ c → c - k ≤ d → d - k ≤ e → a - 5 * k ≤ e := by
      intro a b c d e k h1 h2 h3 h4; omega
    have hpa4_out : pa2 - 1039360 ≤ pa4 :=
      hsub5 pa2 paA paB paC pa4 207872 hpaA_ge hpaB_ge hpaC_ge hpa4_ge
    have hsa4_out : sa2 - 160 ≤ sa4 :=
      hsub5 sa2 saA saB saC sa4 32 hsaA_ge hsaB_ge hsaC_ge hsa4_ge
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) = 192#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) + 96#64 = 128#64 from rfl]
    exact reaches_mono_pre'
      (hok secBuf pa4 sa4 rOut hsec_ne hsec_bnd hpa4_out hsa4_out
        rfl rfl rfl rfl rfl rfl rfl hsimdOut)
      (by dsimp only [ptsToU64]; sep_perm)

end BugInjection.Proofs.Computational.NatTail.Bug06Initiate1

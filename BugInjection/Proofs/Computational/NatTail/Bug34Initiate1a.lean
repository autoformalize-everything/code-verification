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
public import BugInjection.Proofs.Computational.NatTail.InitiateHelpers -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeInitiate1
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `Natural/Bug34` Mutated `initiate` Part 1a (`0x000..0x3b4`) (`NatTail.Bug34Initiate1a`)

Defines the `CliHrmLoadedCtx`-free placement/context predicates (`Bug34InitPlacement`,
`Bug34InitCtx`), happy-path domain/evaluator (`bug34InitDom`, `bug34InitEval`, where
`aliceBaseKey := sendKp.publicKey.serialize`), mutant `kem_public_key_serialize` leaf,
shared epilogue (`bug34_epilogue_350`), and happy-path prechecks (`0x000..0x3b4`: trust,
both SPK and Kyber signature checks, and `load_session = none`) for
`natural-34-initiator-session-ratchet-key-as-base-key`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a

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
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustBoxSliceOwn RustVecVecU8Own
  PublicKeyAt IdentityKeyAt ProtoSessionData OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsPlacement CoinsCodeCtx coinsDraw coinsDraw_fst_length
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt OptPublicKeyAt
  PreKeyBundleData PreKeyBundleOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrInitialStateRes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom isTrustedIdentityFutVtAtom loadSessionFutVtAtom
  StoresTraitVtablesLoaded DynFutureVtableLoaded noopRetSpec
  DirValidRead dirGetOpt dirUpsert idKeyPairFileBytes regIdFileBytes
  identitiesDirBytes sessionsDirBytes evalPeerIdentity evalLoadSession
  evalGetIdentityKeyPair evalGetLocalRegId
  LoadSessionPollResultOwn PollReadyBoolResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed24AddrTraitSpec isTrustedIdentitySpec isTrustedIdentityPollSpec
  loadSessionSpec loadSessionPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeInitiateSym)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  max_malloc_req_lt_pow63 getLsbD_63_false_of_toNat_lt
  reaches_contradict_false reaches_pure_4th
  kemPublicKeySerializeSpec kemPublicKeySerializeSpec_frameX16 kemPublicKeySerializeSpec_frameX30
)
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
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_boxed24
  reaches_forget_boxed32Trust
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initKemCoins initBuildSecrets initSpqrParams initBuildSessionState
  InitiateLocals reaches_forget_initiateLocals
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx
  cliAddressOwn_as_ref preKeyBundleOwn_as_ik word64_truncate8_cons sepImp_mp_swap
  publicKeyAt_as_wwq split_ptsTo_40_5x64 split_ptsTo_48_6x64 reaches_forget_poll48_5x64
  rustVecU8Own_as_slice
)
open BugInjection.Proofs.Computational.NatTail.InitiateHelpers (
  InitiateWakerSlotsAt reaches_forget_wakerSlotsAt memcpy_uninit_ctx_ok
  vt_slot_load_session_ok vt_slot_is_trusted_id_ok uninit_seg
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  kemPublicKeySerializeSpec_frameX16 kemPublicKeySerializeSpec_frameX30

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl

/-! ## 1. Mutant Atom Abbreviations, Placement/Context, & Happy-Path Model -/

abbrev bug34InitiateAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom

abbrev bug34KemPubSerAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug34Cst8Off48Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom

abbrev bug34WakerVtAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1Atom

abbrev bug34DropGlueSsAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug34DropGlueChainAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

/-- Minimal `CliHrmLoadedCtx`-free placement obligations for Bug34's mutated `initiate`. -/
structure Bug34InitPlacement (pl : LinkPlacement) : Prop where
  runtime : RuntimePlacement pl
  coins : CoinsPlacement pl
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id
  sym_initiate : pl.symAddr handshakeInitiateSym = pl.atomAddr bug34InitiateAtom.id
  no_veneers : ∀ (aid : AtomId) (off : Nat), pl.veneerAt aid off = none

/-- Minimal `CliHrmLoadedCtx`-free loaded-atom context for Bug34's mutated `initiate`. -/
structure Bug34InitCtx (pl : LinkPlacement) (ctx : SepProp) : Prop where
  initiate : ctx ⊢ CodeAtomLoaded bug34InitiateAtom pl
  kemPubSer : ctx ⊢ CodeAtomLoaded bug34KemPubSerAtom pl
  memcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl
  coins : ctx ⊢ CoinsCodeCtx pl
  storesVt : ctx ⊢ StoresTraitVtablesLoaded pl
  cst8Off48 : ctx ⊢ RODataAtomLoaded bug34Cst8Off48Atom pl
  dropSs : ctx ⊢ CodeAtomLoaded bug34DropGlueSsAtom pl
  dropChain : ctx ⊢ CodeAtomLoaded bug34DropGlueChainAtom pl

/-- Bug34 session state: identical to clean `initBuildSessionState` except
`aliceBaseKey := sendKp.publicKey.serialize` (ratchet key stored as base key). -/
@[expose] def bug34BuildSessionState (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair) (sendRk : List (BitVec 8))
    (ck sendCk : ChainKey) (pqState ctBs : List (BitVec 8))
    (localRegId : BitVec 32) : ProtoSessionData :=
  { initBuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId with
      aliceBaseKey := sendKp.publicKey.serialize }

/-- Straight-line happy-path domain predicate for Bug34's mutated `initiate`. -/
@[expose] def bug34InitDom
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
  bundle.kyberPreKeySig.length < 2 ^ 61 ∧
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
  pops.sigVerify bundle.identityKey.publicKey
    (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true ∧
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
    let newSd := bug34BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk
      pqState ctBs localRegId
    sops.sessSerBounded [] (some newSd) ∧
    sops.sessEnc [] (some newSd) = some serBs

/-- Pure evaluator for Bug34's mutated `initiate` (`aliceBaseKey := sendKp.publicKey.serialize`). -/
@[expose] def bug34InitEval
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
    else if !pops.sigVerify bundle.identityKey.publicKey
        (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig then .err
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
                    let sendKp := initKeyPairFromRaw32
                      (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length (tape1.drop 128) 32)
                    match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
                    | .error _ => .err
                    | .ok (sendRk, sendCk) =>
                      match spqrInitialStateRes F K (initSpqrParams pqrKey selfSession) with
                      | .error _ => .err
                      | .ok pqState =>
                        match evalGetLocalRegId entries chIdOwn with
                        | none => .err
                        | some localRegId =>
                          let newSd := bug34BuildSessionState ourIk bundle baseKp.publicKey sendKp
                            sendRk ck sendCk pqState ctBs localRegId
                          let chIdPeers' :=
                            dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize
                          let prev' := pops.promotePrev prev curr
                          match sops.sessEnc prev' (some newSd) with
                          | none => .err
                          | some serBs =>
                            .ok (chIdOwn, chIdPeers',
                              dirUpsert chSess (addressTextBytes rName rDev) serBs)

/-! ## 2. Mutant `kem_public_key_serialize`, Shared Epilogue (`0x350`), & Drop Helpers -/

theorem bug34_kem_pub_ser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr bug34KemPubSerAtom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) := by
  have _ := hctx.kemPubSer
  have _ := hpl.no_veneers bug34KemPubSerAtom.id 0x34
  have _ := hpl.no_veneers bug34KemPubSerAtom.id 0x44
  have _ := hpl.no_veneers bug34KemPubSerAtom.id 0x68
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt_ctx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt_ctx hm
  have hmc := memcpy_uninit_ctx_ok (onExit := onExit) dq rawBs hpl.sym_memcpy hctx.memcpy
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [kemPublicKeySerializeSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hraw_bnd, hout_max, hphys, hslots⟩ => ?_
  subst hx0
  let outLen := 1 + rawBs.length
  have hout_lt63 : outLen < 2 ^ 63 := Nat.lt_of_le_of_lt hout_max max_malloc_req_lt_pow63
  have hraw_lt63 : rawBs.length < 2 ^ 63 := by dsimp [outLen] at hout_lt63; omega
  have hout_eq : BitVec.ofNat 64 rawBs.length + 1#64 = BitVec.ofNat 64 outLen := by
    apply BitVec.eq_of_toNat_eq
    dsimp [outLen] at hout_lt63 ⊢
    simp only [BitVec.toNat_ofNat]
    change (rawBs.length % 2 ^ 64 + 1) % 2 ^ 64 = (1 + rawBs.length) % 2 ^ 64
    omega
  have hout_toNat : (BitVec.ofNat 64 rawBs.length + 1#64).toNat = outLen := by
    rw [hout_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hout_bv_lt63 : (BitVec.ofNat 64 outLen).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_lt63
  sym_stack_alloc 48
  sym_steps
  rw [hx1]
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_branch hbr_tbz
    · sym_steps
      sym_call hshim
      sym_steps
      have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      have hpure_alloc : 1 ≤ (BitVec.ofNat 64 rawBs.length + 1#64).toNat ∧
          (BitVec.ofNat 64 rawBs.length + 1#64).toNat ≤ MAX_MALLOC_REQ ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
            (BitVec.ofNat 64 rawBs.length + 1#64).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 rawBs.length + 1#64).toNat ≤ physAvail ∧
          mallocSlotsCost (BitVec.ofNat 64 rawBs.length + 1#64).toNat ≤ slotsAvail := by
        rw [halign1, hout_toNat]; exact ⟨by omega, hout_max, by omega, by omega, hphys, hslots⟩
      sym_call halloc
      rw [hout_toNat]
      sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom
        simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · refine reaches_pure_4th fun ⟨hptr_nz, _, _, hptr_bnd⟩ => ?_
        have hsplit_u : ptsToUninit rb_ret.x0 outLen =
            (ptsToUninit rb_ret.x0 1 ∗ ptsToUninit (rb_ret.x0 + 1#64) rawBs.length) :=
          ptsToUninit_add (addr := rb_ret.x0) (m := 1) (n := rawBs.length)
            (by dsimp [outLen] at hptr_bnd; omega)
        sep_rw [Entails.of_eq hsplit_u]
        have h8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 8#8 := rfl
        sym_steps
        rw [h8]
        sym_branch hbr_z
        · have hz : rawBs.length = 0 := by
            simp only [beq_iff_eq] at hbr_z
            have ht := congrArg BitVec.toNat hbr_z
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
          have hnil : rawBs = [] := List.eq_nil_of_length_eq_zero hz
          subst hnil
          simp only [List.length_nil, AtomSep.ptsToUninit_zero]
          sym_steps; sym_stack_free; sym_ret
          dsimp only [BoxSliceRegsOwn, outLen] at *
          simp only [List.length_cons, List.length_nil, Nat.succ_ne_zero, ↓reduceIte]
          sym_pack_post
        · have hnz : rawBs.length ≠ 0 := by
            intro hz; rw [List.eq_nil_of_length_eq_zero hz] at hbr_z; simp at hbr_z
          let bufPtr := rb_ret.x0
          have hbuf_nz : bufPtr ≠ 0#64 := hptr_nz
          have hbuf_bnd : bufPtr.toNat + outLen ≤ 2 ^ 64 := hptr_bnd
          sym_steps
          have hdst_mc : (bufPtr + 1#64).toNat + (BitVec.ofNat 64 rawBs.length).toNat ≤ 2 ^ 64 := by
            have hadd1 : (bufPtr + 1#64).toNat = bufPtr.toNat + 1 := by
              rw [BitVec.toNat_add]
              change (bufPtr.toNat + 1) % 2 ^ 64 = bufPtr.toNat + 1
              dsimp [outLen] at hbuf_bnd; omega
            rw [hadd1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            dsimp [outLen] at hbuf_bnd; omega
          have hsrc_mc : rb.x0.toNat + (BitVec.ofNat 64 rawBs.length).toNat ≤ 2 ^ 64 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hraw_bnd
          have hlen_mc : rawBs.length = (BitVec.ofNat 64 rawBs.length).toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          sym_call hmc
          sym_steps; sym_stack_free; sym_ret
          dsimp only [BoxSliceRegsOwn, outLen] at *
          have hcons_eq : (ptsTo bufPtr .full [8#8] ∗ ptsTo (bufPtr + 1#64) .full rawBs) =
              ptsTo bufPtr .full (0x08#8 :: rawBs) := by
            have happ := ptsTo_append (addr := bufPtr) (dq := .full)
              (bs1 := [0x08#8]) (bs2 := rawBs) (by simp; omega)
            simpa using happ.symm
          sep_rw [Entails.of_eq hcons_eq]
          simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [hout_eq, show rawBs.length + 1 = 1 + rawBs.length by omega]
          sym_pack_post
    · exfalso
      rw [hout_eq, getLsbD_63_false_of_toNat_lt hout_bv_lt63] at hbr_tbz
      simp at hbr_tbz

/-- Shared epilogue at `+0x350` of Bug34's mutated `initiate` (frame size `7392 = 0x1ce0`,
`spF = spB + 0x10`, writes `(x25, x26, x27, x21, x23, x24)` to `sretPtr`). -/
theorem bug34_epilogue_350 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame Out : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (hctx : Bug34InitCtx pl ctx) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr) (hsimd : SimdCsEq rb0 rb)
    (hwand : ptsToU64 sretPtr .full rb.x25 ∗
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 rb.x26 ++ leBytes64 rb.x27 ++ leBytes64 rb.x21 ++
         leBytes64 rb.x23 ++ leBytes64 rb.x24) ∗ Frame ⊢ Out) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x350#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit (spB + 0x10#64) 0x70 ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spB + 0x128#64) 0x4b0 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spB + 0x1c90#64) rb0 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  have _ := hctx.initiate
  have _ := hsp0; have _ := hf_le; have _ := hsret_al; have _ := hsret_48
  intro spB
  refine reaches_forget_initiateLocals (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_wakerSlotsAt (by sep_frame; exact Entails.rfl) ?_
  have hm := uninit_seg (spB + 0x10#64) [0x70, 0xa8, 0x4b0, 0x18, 0x16a0] (N := 7296)
  dsimp only [UninitSegments] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  have hm' : ptsToUninit (rb0.sp - 7392#64) 7296 =
      (ptsToUninit (spB + 0x10#64) 0x70 ∗ ptsToUninit (spB + 0x80#64) 0xa8 ∗
        ptsToUninit (spB + 0x128#64) 0x4b0 ∗ ptsToUninit (spB + 0x5d8#64) 0x18 ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0) := by
    rw [show rb0.sp - 7392#64 = spB + 0x10#64 by dsimp only [spB]; bv_omega]; exact hm
  refine reaches_apply_sub (Entails.of_eq hm'.symm) (by sep_frame; exact Entails.rfl) ?_
  have hsret_split : ptsToUninit sretPtr 48 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
       ptsToUninit (sretPtr + 32#64) 16) := by
    rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 32) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64) (m := 16) (n := 16) (by decide),
        show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega]
  sep_rw [Entails.of_eq hsret_split]
  have hr : rb = { rb with sp := rb0.sp - 7392#64, x19 := sretPtr } := by
    cases rb; dsimp only at hsp hx19 ⊢; rw [hsp, hx19]
  rw [hr]; dsimp only [SavedRegs96, spB]
  rw [show (rb0.sp - 7408#64) + 0x1c90#64 = (rb0.sp - 7392#64) + 0x1c80#64 by bv_omega]
  sym_steps
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd
  sym_ret
  have hsret_pack :
      (ptsTo sretPtr .full (leBytes64 rb.x25 ++ leBytes64 rb.x26) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 rb.x27 ++ leBytes64 rb.x21) ∗
        ptsTo (sretPtr + 32#64) .full (leBytes64 rb.x23 ++ leBytes64 rb.x24)) ⊢
      ptsToU64 sretPtr .full rb.x25 ∗
        ptsTo (sretPtr + 8#64) .full
          (leBytes64 rb.x26 ++ leBytes64 rb.x27 ++ leBytes64 rb.x21 ++
           leBytes64 rb.x23 ++ leBytes64 rb.x24) := by
    have p0 := (ptsToU64_pair_eq sretPtr rb.x25 rb.x26).symm
    have a2 := (ptsTo_append (addr := sretPtr + 16#64) (dq := .full)
      (bs1 := leBytes64 rb.x27 ++ leBytes64 rb.x21)
      (bs2 := leBytes64 rb.x23 ++ leBytes64 rb.x24) (by simp)).symm
    rw [show (leBytes64 rb.x27 ++ leBytes64 rb.x21).length = 16 from rfl,
        show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega] at a2
    have a1 := (ptsTo_append (addr := sretPtr + 8#64) (dq := .full)
      (bs1 := leBytes64 rb.x26)
      (bs2 := (leBytes64 rb.x27 ++ leBytes64 rb.x21) ++ (leBytes64 rb.x23 ++ leBytes64 rb.x24))
      (by simp)).symm
    rw [show (leBytes64 rb.x26).length = 8 from rfl,
        show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega] at a1
    dsimp only [ptsToU64] at p0 ⊢
    refine Entails.of_eq ?_
    rw [p0, sepConj_assoc, a2, a1]
    simp only [List.append_assoc]
  refine Entails.trans ?_ (bupd_intro Out)
  have hdrop_ctx : ∀ P : SepProp, ctx ∗ P ⊢ P := fun P => by sep_frame
  have hsub : ∀ {P A B : SepProp}, (A ⊢ B) → (P ⊢ A ∗ Frame) → (P ⊢ B ∗ Frame) :=
    fun hab hf => Entails.trans hf (sepConj_mono_left Frame hab)
  exact Entails.trans (hdrop_ctx _)
    (Entails.trans (hsub hsret_pack (by sep_frame))
      (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) hwand))

private theorem bug34_opt_drop_124 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug34InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x130#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x124#64) P post := by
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
      (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x130#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))

private theorem bug34_opt_drop_2fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug34InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x308#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x2fc#64) P post := by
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
      (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x308#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))

private theorem reset_poll48_slots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spB : BitVec 64) {v1 v2 w0 : BitVec 64} {bs : List (BitVec 8)}
    (hl40 : bs.length = 40) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spB + 0x128#64) 0x498 ∗ ptsToU64 (spB + 0x5c0#64) .full v1 ∗
      ptsToU64 (spB + 0x5c8#64) .full v2 ∗ ptsToUninit (spB + 0x5d0#64) 8 ∗
      ptsToUninit (spB + 0x5f0#64) 0x1010 ∗
      (ptsToU64 (spB + 0x1600#64) .full w0 ∗
        ptsToU64 (spB + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spB + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spB + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spB + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spB + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) ∗
      ptsToUninit (spB + 0x1630#64) 0x660) ∗ R)
    (hk : Reaches onExit pc
      (ptsToUninit (spB + 0x128#64) 0x4b0 ∗ ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_u64 (spB + 0x5c0#64) v1
    (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_u64 (spB + 0x5c8#64) v2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_poll48_5x64 (spB + 0x1600#64) hl40
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spB + 0x128#64) 0x498 8 (by decide)
    (by rw [show (spB + 0x128#64) + 0x498#64 = spB + 0x5c0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spB + 0x128#64) 0x4a0 8 (by decide)
    (by rw [show (spB + 0x128#64) + 0x4a0#64 = spB + 0x5c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spB + 0x128#64) 0x4a8 8 (by decide)
    (by rw [show (spB + 0x128#64) + 0x4a8#64 = spB + 0x5d0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spB + 0x5f0#64) 0x1010 48 (by decide)
    (by rw [show (spB + 0x5f0#64) + 0x1010#64 = spB + 0x1600#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spB + 0x5f0#64) 0x1040 0x660 (by decide)
    (by rw [show (spB + 0x5f0#64) + 0x1040#64 = spB + 0x1630#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) hk

private theorem reset_load_5f0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spB : BitVec 64) {bs312 bs16a bs16b : List (BitVec 8)}
    (hl312 : bs312.length = 312) (h16a : bs16a.length = 16) (h16b : bs16b.length = 16)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spB + 0x5f0#64) 8 ∗ ptsTo (spB + 0x5f8#64) .full bs312 ∗
      ptsToUninit (spB + 0x730#64) 0xed0 ∗ ptsTo (spB + 0x1600#64) .full bs16a ∗
      ptsTo (spB + 0x1610#64) .full bs16b ∗ ptsToUninit (spB + 0x1620#64) 336 ∗
      ptsToUninit (spB + 0x1770#64) 0x520) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_ptsTo_len (spB + 0x5f8#64) 312 hl312
    (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (spB + 0x1600#64) 16 h16a (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spB + 0x1610#64) 16 h16b (by sep_frame; exact Entails.rfl) ?_
  have hm := uninit_seg (spB + 0x5f0#64) [8, 312, 0xed0, 16, 16, 336, 0x520] (N := 0x16a0)
  dsimp only [UninitSegments] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  exact Reaches.mono_pre (by rw [hm]; sep_perm) hk

/-! ## 3. Happy-Path Prechecks (`0x000..0x3b4`): Trust, SPK & Kyber Sigs, `load_session = none` -/

set_option maxHeartbeats 400000 in
private theorem bug34_verify_sigs_154_to_1fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqB : Dfrac} {bundle : PreKeyBundleData}
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hspk_sig : bundle.signedPreKeySig.length < 2 ^ 61)
    (hkpk_sig : bundle.kyberPreKeySig.length < 2 ^ 61)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hspk_ok : pops.sigVerify bundle.identityKey.publicKey
      bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hkpk_ok : pops.sigVerify bundle.identityKey.publicKey
      (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true)
    (hpa : 350000 ≤ pa) (hsa : 64 ≤ sa)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hok : ∀ pa' sa' (r' : MachineRegs),
      pa - 350000 ≤ pa' → sa - 64 ≤ sa' →
      r'.sp = rb0.sp - 7392#64 → r'.x19 = sretPtr →
      r'.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 r' →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1fc#64)
        (ctx ∗ regsOwn r' ∗ StackBelow (rb0.sp - 7392#64) rem ∗
          InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa' sa' ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x154#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 7392#64) rem ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa sa ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x178
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x198
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1b0
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1c0
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1e0
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1f8
  have _ := hrem
  intro spB
  have h1600_32 : (spB + 0x1600#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spB]; bv_omega
  have hpa33 : mallocPhysCost 33 ≤ pa := Nat.le_trans (by decide : mallocPhysCost 33 ≤ 132656) (by omega)
  have hsa33 : mallocSlotsCost 33 ≤ sa := Nat.le_trans (by decide : mallocSlotsCost 33 ≤ 32) (by omega)
  have _ := hpa33; have _ := hsa33; have _ := hspk_sig; have _ := hkpk_sig
  dsimp only [PreKeyBundleOwn]
  sym_open_inv as ⟨padS4, padK4, padE2, hb192, hlS4, hlK4, hlE2⟩
  refine reaches_apply_sub (rustVecU8Own_as_slice m.Block bundlePtr dqB bundle.signedPreKeySig)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨spkSigBuf, hspkSigBnd⟩; have _ := hspkSigBnd
  refine reaches_apply_sub (rustVecU8Own_as_slice m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkSigBuf, hkpkSigBnd⟩; have _ := hkpkSigBnd
  dsimp only [RustBoxSliceOwn]
  sym_open_inv as ⟨kpkRawPtr, _, _, hkpkNe, hkpkRawBnd⟩
  have hkpk_ne0 : bundle.kyberPreKeyPublicRaw.length ≠ 0 := by omega
  simp only [hkpk_ne0, ↓reduceIte]; dsimp only [IdentityKeyAt]
  let KpkBoxExtra := if dqB = .full then m.Block kpkRawPtr bundle.kyberPreKeyPublicRaw.length else emp
  have hrepack_bundle : (ptsToU64 (bundlePtr + 8#64) dqB spkSigBuf ∗
      ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗
      ptsTo spkSigBuf dqB bundle.signedPreKeySig ∗
      ((ptsToU64 (bundlePtr + 8#64) dqB spkSigBuf ∗
        ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗
        ptsTo spkSigBuf dqB bundle.signedPreKeySig) -∗
        RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig) ∗
      PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗
      ptsToU32 (bundlePtr + 0x38#64) dqB bundle.signedPreKeyId ∗
      ptsTo (bundlePtr + 0x3c#64) dqB padS4 ∗
      ptsToU64 (bundlePtr + 0x48#64) dqB kpkSigBuf ∗
      ptsToU64 (bundlePtr + 0x50#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗
      ptsTo kpkSigBuf dqB bundle.kyberPreKeySig ∗
      ((ptsToU64 (bundlePtr + 0x48#64) dqB kpkSigBuf ∗
        ptsToU64 (bundlePtr + 0x50#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗
        ptsTo kpkSigBuf dqB bundle.kyberPreKeySig) -∗
        RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig) ∗
      ptsToU64 (bundlePtr + 0x58#64) dqB kpkRawPtr ∗
      ptsToU64 (bundlePtr + 0x60#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length) ∗
      ptsTo kpkRawPtr dqB bundle.kyberPreKeyPublicRaw ∗ KpkBoxExtra ∗
      ptsToU32 (bundlePtr + 0x68#64) dqB bundle.kyberPreKeyId ∗
      ptsTo (bundlePtr + 0x6c#64) dqB padK4 ∗
      OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId ∗
      PublicKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey ∗
      ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId ∗
      OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic ∗
      ptsToU8 (bundlePtr + 0xbd#64) dqB bundle.deviceId ∗
      ptsTo (bundlePtr + 0xbe#64) dqB padE2) ⊢ PreKeyBundleOwn m.Block bundlePtr dqB bundle := by
    have hw1 := sepImp_mp_swap (ptsToU64 (bundlePtr + 8#64) dqB spkSigBuf ∗
      ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗
      ptsTo spkSigBuf dqB bundle.signedPreKeySig)
      (RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig)
    have hw2 := sepImp_mp_swap (ptsToU64 (bundlePtr + 0x48#64) dqB kpkSigBuf ∗
      ptsToU64 (bundlePtr + 0x50#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗
      ptsTo kpkSigBuf dqB bundle.kyberPreKeySig)
      (RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig)
    have hbox : (ptsToU64 (bundlePtr + 0x58#64) dqB kpkRawPtr ∗
        ptsToU64 (bundlePtr + 0x60#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length) ∗
        ptsTo kpkRawPtr dqB bundle.kyberPreKeyPublicRaw ∗ KpkBoxExtra) ⊢
        RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw := by
      unfold RustBoxSliceOwn
      refine Entails.trans ?_ (sepExists_intro _ kpkRawPtr)
      rw [pure_eq_emp ⟨by omega, by omega, hkpkNe, hkpkRawBnd⟩, emp_sepConj]
      dsimp only [KpkBoxExtra]; simp only [hkpk_ne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      sep_perm
    refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hw1) ?_)
    refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hw2) ?_)
    refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hbox) ?_)
    unfold PreKeyBundleOwn IdentityKeyAt
    refine Entails.trans ?_ (sepExists_intro _ padS4)
    refine Entails.trans ?_ (sepExists_intro _ padK4)
    refine Entails.trans ?_ (sepExists_intro _ padE2)
    rw [pure_eq_emp ⟨hb192, hlS4, hlK4, hlE2⟩, emp_sepConj]; sep_perm
  have h5f0 := uninit_seg (spB + 0x5f0#64) [0x1010, 32, 0x670] (N := 0x16a0)
  dsimp only [UninitSegments] at h5f0; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5f0
  sep_rw [Entails.of_eq h5f0]
  sep_rw [Entails.of_eq (publicKeyAt_as_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic)]
  sym_open_inv as ⟨hbSpk32⟩
  rw [regs_eq_of_fields rb
    { rb with sp := spB + 0x10#64, x19 := sretPtr, x29 := spB + 0x1c90#64 }
    (h19 := hx19) (h29 := hx29) (hsp := by rw [hsp]; dsimp only [spB]; bv_omega)]
  dsimp only [InitiateLocals, spB]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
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
  sep_rw [Entails.of_eq (by simpa only [spB] using h5f0.symm)]
  sym_steps to 0x198; sym_bind_regs rPreV1
  sym_call (hproto.public_key_verify_sig_ok (bundlePtr + 0x78#64) rPreV1.x1 spkSigBuf dqB .full dqB
    bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig
    (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33))
  have hcsV1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hretV1⟩; sym_bind_regs rPostV1
  rw [regs_eq_of_fields rPostV1 { rPostV1 with x0 := 1#64 } (h0 := hretV1)]
  have hsimdV1 : SimdCsEq rb0 rPreV1 := simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsS1
  have h21_ne1 : rPreV1.x21 ≠ 0#64 := by dsimp only [rPreV1]; rw [hserSpkLen, hser33]; decide
  sym_steps to 0x1a0; sym_branch h21z
  · exact False.elim (h21_ne1 (beq_iff_eq.mp h21z))
  · refine reaches_forget_ptsTo_len rPreV1.x1 33 hser33 (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1b0
    sym_call (dealloc_no_refund_in_rt_ctx m rPreV1.x1 33
      (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33) hpl.runtime hs.runtimeCtx hm)
    have hcsD1 := ‹CalleeSavedPreserved _ _›
    have hpa1569 : mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length) ≤ pa - mallocPhysCost 33 := by
      rw [hkpk_len]; simp only [Nat.reduceAdd]
      (have : mallocPhysCost 1569 = 206384 := by decide)
      (have : mallocPhysCost 33 = 132656 := by decide); omega
    have hsa1569 : mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length) ≤ sa - mallocSlotsCost 33 := by
      rw [hkpk_len]; simp only [Nat.reduceAdd]
      (have : mallocSlotsCost 1569 = 32 := by decide)
      (have : mallocSlotsCost 33 = 32 := by decide); omega
    have hout_max : 1 + bundle.kyberPreKeyPublicRaw.length ≤ MAX_MALLOC_REQ := by
      rw [hkpk_len]; dsimp [MAX_MALLOC_REQ]; decide
    have _ := hpa1569; have _ := hsa1569; have _ := hout_max
    sym_steps to 0x1c0
    sym_call (bug34_kem_pub_ser_ok m kpkRawPtr dqB bundle.kyberPreKeyPublicRaw
      (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33) hpl hctx hs.runtimeCtx hm)
    have hcsS2 := ‹CalleeSavedPreserved _ _›; dsimp only [BoxSliceRegsOwn]
    have hser1569 : (0x08#8 :: bundle.kyberPreKeyPublicRaw).length = 1569 := by simp [hkpk_len]
    sym_open_inv as ⟨_, hserKpkNe, hserKpkBnd, hserKpkLen⟩
    simp only [hser1569, show (1569 = 0) = False by decide, ↓reduceIte] at hserKpkBnd ⊢
    sym_steps to 0x1e0; sym_bind_regs rPreV2
    sym_call (hproto.public_key_verify_sig_ok (bundlePtr + 0x78#64) rPreV2.x1 kpkSigBuf dqB .full dqB
      bundle.identityKey.publicKey (0x08#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig
      (pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length))
      (sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length)))
    have hcsV2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hretV2⟩; sym_bind_regs rPostV2
    rw [regs_eq_of_fields rPostV2 { rPostV2 with x0 := 1#64 } (h0 := hretV2)]
    let paOut := pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length)
    let saOut := sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length)
    have hpaOut : pa - 350000 ≤ paOut := by
      dsimp only [paOut]; rw [hkpk_len]; simp only [Nat.reduceAdd]
      (have : mallocPhysCost 33 = 132656 := by decide)
      (have : mallocPhysCost 1569 = 206384 := by decide); omega
    have hsaOut : sa - 64 ≤ saOut := by
      dsimp only [saOut]; rw [hkpk_len]; simp only [Nat.reduceAdd]
      (have : mallocSlotsCost 33 = 32 := by decide)
      (have : mallocSlotsCost 1569 = 32 := by decide); omega
    have hsimdV2 : SimdCsEq rb0 rPreV2 :=
      simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimdV1 hcsV1) hcsD1) hcsS2
    have h21_ne2 : rPreV2.x21 ≠ 0#64 := by dsimp only [rPreV2]; rw [hserKpkLen, hser1569]; decide
    sym_steps to 0x1e8; sym_branch h21z2
    · exact False.elim (h21_ne2 (beq_iff_eq.mp h21z2))
    · refine reaches_forget_ptsTo_len rPreV2.x1 1569 hser1569 (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1f8
      sym_call (dealloc_no_refund_in_rt_ctx m rPreV2.x1 1569 paOut saOut hpl.runtime hs.runtimeCtx hm)
      have hcsD2 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rOk
      refine reaches_apply_sub hrepack_bundle (by dsimp only [KpkBoxExtra]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm)
        (hok paOut saOut rOk hpaOut hsaOut
          (by dsimp only [rOk]; bv_omega) rfl rfl
          (simdCsEq_of_cs (simdCsEq_of_cs hsimdV2 hcsV2) hcsD2))

set_option maxHeartbeats 400000 in
private theorem bug34_load_sess_none_1fc_to_3b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hsdb : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hsess_none : evalLoadSession sops.sessDec entries chSess rName rDev = some none)
    (hpa : 150000 + sops.sessPollPhys ≤ pa) (hsa : 32 + sops.sessPollSlots ≤ sa)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hok : ∀ pa' sa' (r' : MachineRegs),
      pa - (150000 + sops.sessPollPhys) ≤ pa' → sa - (32 + sops.sessPollSlots) ≤ sa' →
      r'.sp = rb0.sp - 7392#64 → r'.x0 = (rb0.sp - 7408#64) + 0x1600#64 →
      r'.x1 = 32#64 → r'.x19 = sretPtr → r'.x21 = (rb0.sp - 7408#64) + 0x298#64 →
      r'.x28 = (rb0.sp - 7408#64) + 0x80#64 → r'.x29 = (rb0.sp - 7408#64) + 0x1c90#64 →
      SimdCsEq rb0 r' →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x3b4#64)
        (ctx ∗ regsOwn r' ∗ StackBelow (rb0.sp - 7392#64) rem ∗
          InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1fc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 7392#64) rem ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spB + 0x128#64) 0x4b0 ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x2ec
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x318
  intro spB
  have hspF_al : (rb0.sp - 7392#64).toNat % 16 = 0 := by bv_omega
  have h1600_al : (spB + 0x1600#64).toNat % 8 = 0 := by dsimp only [spB]; bv_omega
  have h1600_368 : (spB + 0x1600#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spB]; bv_omega
  have h128_368 : (spB + 0x128#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spB]; bv_omega
  have hpa24 : mallocPhysCost 24 ≤ pa :=
    Nat.le_trans (by decide : mallocPhysCost 24 ≤ 150000) (by omega)
  have hsa24 : mallocSlotsCost 24 ≤ sa :=
    Nat.le_trans (by decide : mallocSlotsCost 24 ≤ 32) (by omega)
  refine reaches_pers_extract (vt_slot_load_session_ok hctx.storesVt) ?_; sym_open_inv
  have h4b0 := uninit_seg (spB + 0x128#64) [0x498, 16, 8] (N := 0x4b0)
  have h5f0 := uninit_seg (spB + 0x5f0#64) [8, 312, 0xed0, 368, 0x520] (N := 0x16a0)
  dsimp only [UninitSegments] at h4b0 h5f0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h4b0 h5f0
  sep_rw [Entails.of_eq h4b0]; sep_rw [Entails.of_eq h5f0]
  rw [regs_eq_of_fields rb
    { rb with sp := spB + 0x10#64, x19 := sretPtr, x29 := spB + 0x1c90#64 }
    (h19 := hx19) (h29 := hx29) (hsp := by rw [hsp]; dsimp only [spB]; bv_omega)]
  dsimp only [InitiateLocals, spB]
  sym_steps to 0x208; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hrC1_sp : rCall1.sp = rb0.sp - 7392#64 := by dsimp only [rCall1]; bv_omega
  refine reaches_blr_call (rb := rCall1) (cap := rem)
    (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x20c#64)
    (hs.load_session_ok sessPtr remotePtr pa sa) (by rw [hrC1_sp]; exact hspF_al) rfl
    (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [hrC1_sp, pure_eq_emp ⟨rfl, rfl, hpa24, hsa24⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [hrC1_sp]
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1
    ({ r1 with
        sp := (rb0.sp - 7408#64) + 0x10#64, x1 := pl.atomAddr loadSessionFutVtAtom.id,
        x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq)
    (hsp := hcs1.sp_eq)]
  sym_steps to 0x22c; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hrC2_sp : rCall2.sp = rb0.sp - 7392#64 := by dsimp only [rCall2]; bv_omega
  have hpaP : sops.sessPollPhys ≤ pa - mallocPhysCost 24 := by
    (have : mallocPhysCost 24 = 132224 := by decide); omega
  have hsaP : sops.sessPollSlots ≤ sa - mallocSlotsCost 24 := by
    (have : mallocSlotsCost 24 = 32 := by decide); omega
  refine reaches_blr_call (rb := rCall2) (cap := rem)
    (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x230#64)
    (hs.poll_load_session_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 sessPtr remotePtr .full dqR dqFs
      entries chSess rName rDev (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24))
    (by rw [hrC2_sp]; exact hspF_al) rfl (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [hrC2_sp,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_368, hrn_len,
            hv_sess, hsdb, hpaP, hsaP⟩,
          emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [hrC2_sp]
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
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr,
        x20 := (rb0.sp - 7408#64) + 0x1600#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcs2.x19_eq) (h20 := hcs2.x20_eq)
    (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2
  sym_steps to 0x2ec
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (memcpy_uninit_ctx_ok .full bs312 hpl.sym_memcpy hctx.memcpy)
  have hcsM := ‹CalleeSavedPreserved _ _›
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  sym_steps to 0x2fc; sym_bind_regs rPreD
  have hrPD_sp : rPreD.sp = rb0.sp - 7392#64 := by dsimp only [rPreD]; bv_omega
  refine bug34_opt_drop_2fc (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok
    (by rw [hrPD_sp]; exact hspF_al) rfl
    (by rw [hrPD_sp]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [hrPD_sp]; dsimp only [rPreD] at hcsD
  refine reaches_forget_boxed24 r1.x0 sessPtr remotePtr 1#8 (by sep_frame; exact Entails.rfl)
    fun hfut_ne => ?_
  have _ := hfut_ne
  rw [regs_eq_of_fields rAD
    ({ rAD with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := r1.x0,
        x22 := vecNoneNicheWord, x28 := pl.atomAddr loadSessionFutVtAtom.id,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h22 := hcsD.x22_eq)
    (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  sym_steps to 0x318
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
  sym_steps to 0x3b4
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
    (hok pa2 sa2 rOk hpa_out hsa_out
      (by dsimp only [rOk]; bv_omega) rfl rfl rfl
      rfl rfl rfl
      (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsM) hcsD) hcsF)))

set_option maxHeartbeats 400000 in
/-- Happy-path prologue + prechecks (`0x000..0x3b4`) for Bug34's mutated `initiate`. -/
theorem bug34_prechecks_000_to_3b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep Out : SepProp} {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqB dqFs dqSp : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers chSess : DirChanges}
    {bundle : PreKeyBundleData}
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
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
    (hkpk_sig : bundle.kyberPreKeySig.length < 2 ^ 61)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hsdb : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hpeer_none : evalPeerIdentity entries chIdPeers rName = some none)
    (hspk_ok : pops.sigVerify bundle.identityKey.publicKey
      bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hkpk_ok : pops.sigVerify bundle.identityKey.publicKey
      (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true)
    (hsess_none : evalLoadSession sops.sessDec entries chSess rName rDev = some none)
    (hpa0 : 700000 + sops.pollPhys + sops.sessPollPhys ≤ pa0)
    (hsa0 : 128 + sops.pollSlots + sops.sessPollSlots ≤ sa0)
    (hok : ∀ pa1 sa1 (r1 : MachineRegs),
      7408 ≤ rb0.sp.toNat →
      pa0 - (700000 + sops.pollPhys + sops.sessPollPhys) ≤ pa1 →
      sa0 - (128 + sops.pollSlots + sops.sessPollSlots) ≤ sa1 →
      r1.sp = rb0.sp - 7392#64 → r1.x0 = (rb0.sp - 7408#64) + 0x1600#64 → r1.x1 = 32#64 →
      r1.x19 = sretPtr → r1.x21 = (rb0.sp - 7408#64) + 0x298#64 →
      r1.x28 = (rb0.sp - 7408#64) + 0x80#64 → r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64 →
      SimdCsEq rb0 r1 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x3b4#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x10#64) 0x70 ∗
          InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗
          InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗
          SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block (idPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out)) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 7392) ∗ ptsToUninit sretPtr 48 ∗
        ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x140
  apply Reaches.assert_pure (φ := rem + 7392 ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hf_le_rem
  have hf_le : 7408 ≤ rb0.sp.toNat := by omega
  have hspF_al : (rb0.sp - 7392#64).toNat % 16 = 0 := by bv_omega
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
  (conv => arg 3; rw [show rem + 7392 = 7392 + rem by omega])
  sym_stack_alloc 7392
  have hstk0 := uninit_seg ((rb0.sp - 7408#64) + 0x10#64) [0x70, 0xa8, 0x4b0, 0x18, 0x16a0, 0x60] (N := 7392)
  dsimp only [UninitSegments] at hstk0; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hstk0
  have hstk : ptsToUninit (rb0.sp - 7392#64) 7392 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x10#64) 0x70 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x80#64) 0xa8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 0x4b0 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5d8#64) 0x18 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1c90#64) 0x60) := by
    rw [show rb0.sp - 7392#64 = (rb0.sp - 7408#64) + 0x10#64 by bv_omega]; exact hstk0
  sep_rw [Entails.of_eq hstk]; sym_steps to 0x98; sym_step; sym_bind_regs rCall0
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x10#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x10#64) 8 0x68 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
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
  have hrC0_sp : rCall0.sp = rb0.sp - 7392#64 := by dsimp only [rCall0]; bv_omega
  have hrC0_29 : rCall0.x29 = (rb0.sp - 7408#64) + 0x1c90#64 := by dsimp only [rCall0]; bv_omega
  refine reaches_blr_call (rb := rCall0) (cap := rem)
    (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x9c#64)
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
        sp := (rb0.sp - 7408#64) + 0x10#64, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id,
        x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq.trans hrC0_29)
    (hsp := by rw [hcs1.sp_eq, hrC0_sp]; bv_omega)]
  sym_steps to 0xb4; sym_step; sym_bind_regs rPoll0
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hrP0_sp : rPoll0.sp = rb0.sp - 7392#64 := by dsimp only [rPoll0]; bv_omega
  have hpaP0 : sops.pollPhys ≤ pa0 - mallocPhysCost 32 := by
    (have : mallocPhysCost 32 = 132608 := by decide); omega
  have hsaP0 : sops.pollSlots ≤ sa0 - mallocSlotsCost 32 := by
    (have : mallocSlotsCost 32 = 32 := by decide); omega
  refine reaches_blr_call (rb := rPoll0) (cap := rem)
    (nextPc := pl.atomAddr bug34InitiateAtom.id + 0xb8#64)
    (hs.poll_is_trusted_id_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 idPtr remotePtr
      (bundlePtr + 0x78#64) 0#8 .full dqR dqB dqFs entries chIdPeers rName rDev bundle.identityKey
      (pa0 - mallocPhysCost 32) (sa0 - mallocSlotsCost 32))
    (by rw [hrP0_sp]; exact hspF_al) rfl (by dsimp [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [hrP0_sp,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hid_80, hrn_len,
            hv_peers, hpaP0, hsaP0⟩,
          emp_sepConj]; sep_frame; exact Entails.rfl) fun r2 hcs2 => ?_
  rw [hrP0_sp]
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
      (ptsToU64 ((rb0.sp - 7408#64) + 0x5d8#64) .full (pl.atomAddr bug34WakerVtAtom.id) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x5e0#64) .full (pl.atomAddr bug34WakerVtAtom.id) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x5e8#64) .full 0#64) ⊢
      InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) := by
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
    ({ r2 with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcs2.x19_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_refl rb0) hcs1) hcs2
  sym_steps to 0x124; sym_bind_regs rPreD
  have hrPD_sp : rPreD.sp = rb0.sp - 7392#64 := by dsimp only [rPreD]; bv_omega
  refine bug34_opt_drop_124 (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok
    (by rw [hrPD_sp]; exact hspF_al) rfl
    (by rw [hrPD_sp]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [hrPD_sp]; dsimp only [rPreD] at hcsD
  refine reaches_forget_boxed32Trust r1.x0 idPtr remotePtr (bundlePtr + 0x78#64) 0#8 1#8
    (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  rw [regs_eq_of_fields rAD
    ({ rAD with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := r1.x0,
        x22 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x25 := resultOkNeg2Word,
        x26 := word64OfBytesLE bsT 0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h22 := hcsD.x22_eq)
    (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h29 := hcsD.x29_eq)
    (hsp := hcsD.sp_eq)]
  sym_steps to 0x140
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m r1.x0 32 paT saT hpl.runtime hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  refine reset_poll48_slots (rb0.sp - 7408#64) hlT (by sep_frame; exact Entails.rfl) ?_
  have hbit0 : (word64OfBytesLE bsT 0).getLsbD 0 = true := by
    have htr : (word64OfBytesLE bsT 0).toNat % 256 = (1#8 : BitVec 8).toNat := by
      have h8 := word64_truncate8_cons 1#8 (rest := tail39) (by omega)
      simpa only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] using congrArg BitVec.toNat h8
    unfold BitVec.getLsbD; rw [Nat.testBit_zero]; simp at htr ⊢; omega
  have _ := hbit0
  sym_steps to 0x154; sym_bind_regs rV
  have hpaT_ge : 500000 + sops.sessPollPhys ≤ paT := by
    (have : mallocPhysCost 32 = 132608 := by decide); omega
  have hsaT_ge : 96 + sops.sessPollSlots ≤ saT := by
    (have : mallocSlotsCost 32 = 32 := by decide); omega
  have hrV_sp : rV.sp = rb0.sp - 7392#64 := by dsimp only [rV]; bv_omega
  exact Reaches.mono_pre
    (by rw [show StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem = StackBelow (rb0.sp - 7392#64) rem
          by rw [show (rb0.sp - 7408#64) + 0x10#64 = rb0.sp - 7392#64 by bv_omega]]; sep_perm)
    (bug34_verify_sigs_154_to_1fc (rb0 := rb0) (rb := rV) (rem := rem) (pa := paT) (sa := saT)
      (dqB := dqB) (bundle := bundle)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x10#64) 0x70 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x128#64) 0x4b0 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
        SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      hpl hctx hm hproto hs hsp0 hf_le (by omega) hspk_sig hkpk_sig hkpk_len hspk_ok hkpk_ok
      (by omega) (by omega) hrV_sp rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD) hcsF)
      fun paS saS rS hpaS hsaS hSsp hS19 hS29 hSsimd =>
        Reaches.mono_pre (by sep_perm)
          (bug34_load_sess_none_1fc_to_3b4 (rb0 := rb0) (rb := rS) (rem := rem)
            (pa := paS) (sa := saS) (dqR := dqR) (dqFs := dqFs) (entries := entries)
            (rName := rName) (rDev := rDev) (chSess := chSess)
            (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x10#64) 0x70 ∗
              InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id)
                ((rb0.sp - 7408#64) + 0x5d8#64) ∗
              SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
              DirOwn m.Block (idPtr + 40#64)
                (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Keep)
            sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
            hpl hctx hm hs hsp0 hf_le (by omega) hrn_len hv_sess hsdb hsess_none
            (by omega) (by omega) hSsp hS19 hS29 hSsimd
            fun pa1 sa1 r1 hpa1 hsa1 h1sp h1x0 h1x1 h1x19 h1x21 h1x28 h1x29 h1simd =>
              Reaches.mono_pre (by sep_perm)
                (hok pa1 sa1 r1 hf_le
                  (by (have : mallocPhysCost 32 = 132608 := by decide); omega)
                  (by (have : mallocSlotsCost 32 = 32 := by decide); omega)
                  h1sp h1x0 h1x1 h1x19 h1x21 h1x28 h1x29 h1simd)))

end BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a

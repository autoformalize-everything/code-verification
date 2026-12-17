/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
import ProofLib
import VerifiedLibraries.MuslRust
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.HandshakeInitiate0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
import BugInjection.Proofs.Computational.NatTail.SharedInitCarrier
import BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a
import BugInjection.Proofs.Computational.NatTail.Bug34Initiate2b
import BugInjection.Proofs.Computational.NatTail.Bug34Carve

/-!
# Computational Disproof Carrier of `Natural/Bug34` (`natural-34-initiator-session-ratchet-key-as-base-key`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`natural-34-initiator-session-ratchet-key-as-base-key` (`initialize_alice_session_record` stores
the sending ratchet public key instead of the ephemeral base key in `alice_base_key`).

## Proof Structure
1. **Static ELF64 carving (`NatTail.Bug34Carve`):** carves `mutantCliElfBytes` against `bug34Pl`,
   discharging `CliNonProtocolLoaded`, clean `ProtocolFullLoadedCtx`, `Bug34InitCtx`, and
   `LibsignalCliStaticWritable`.
2. **Patched machine-code contract (`NatTail.Bug34Initiate{1a,1b,2a,2b}`):** proves
   `bug34_handshake_initiate_ok` (`handshakeInitiateSpec` on `bug34InitDom` / `bug34InitEval`),
   establishing that the mutant `initiate` writes `aliceBaseKey := sendKp.publicKey.serialize`.
3. **Whole-process execution (`MutantStartup` + `MainRun` + `MainExec`):** drives
   `_start → __init_libc → .init_array → main → .fini_array → exit` on `nat34InitInp`
   (honest bundle with `ek = 0^32`, `srk = 0x08 ‖ 0^31`), proving unconditional
   `cliRun elf nat34InitInp = some (.exited 0 [] fsBug)` where `fsBug` stores the mutated session
   record at `sessions/<bob>`.
4. **Pure separation (`NatTail.SharedInitCarrier`):** Curve25519 Edwards-coordinate algebra proves
   `ek.publicKey.serialize ≠ srk.publicKey.serialize`, separating the serialized session record
   from clean `pqInitModel` (`nat34_expected_ne_bug34`) and refuting `CliPqxdhBinaryCorrect`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Natural.Bug34

open Arm64
open Arm64.Process (bytesOfString initFsState)
open AtomSep (
  SepProp Entails VaGranularity emp stdoutStream stderrStream fsEntries
  pure_elim pure_intro sepConj_elim_left pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepConj_emp sepConj_mono sepConj_mono_right
  sepExists_sepConj_left
)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey KeyPair PublicKey SessionState currentVersion
  initializeInitiatorSession rootCreateChain
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.LibsignalSpqrV1 (
  Direction libsignalChainParams libsignalSpqrParams spqrV1Init spqrV1Init_eq
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (
  RecordExtras bytesField djbKey encPendingKyberX encStateUnderExtras encodeRecordUnderExtras
  initiateInput initiateKemCoins initiateState initiatorRecordExtras keyPairOf kyberKey
  lenField modelPrims msgField ofU8 pqxdhSpqrSession toU8
  u8Vec uint32Field vecU8
)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess bundleDir cliProcessInputs cliRun encodeDir filesOf fsView
  partyAddress pqInitInputs pqInitModel pqxdhExpectedOutcome
  publicBundleOf realCrypto realPEParams realPqxdhPrims sessionFile
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolFullLoadedCtx_to_core protocolFullLoadedCtx_to_crypto
  protocolFullLoadedCtx_to_codecsCore protocolFullLoadedCtx_to_codecsCoreNoTryFrom
  protocolFullLoadedCtx_to_codecs protocolFullLoadedCtx_to_pqxdhCanon
  protocolFullLoadedCtx_to_session protocolFullLoadedCtx_to_allocDrop
  protocolFullLoadedCtx_to_findRecvChain protocolFullLoadedCtx_to_ratchetPqxdh
  protocolFullLoadedCtx_to_sessionSerialize protocolFullLoadedCtx_to_setSessionState
)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (
  signal_message_new_valid_sym_ok smNewStackNeed
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeDelimited encodeOptPendingKyber encodePendingKyber encodePrevSessions
  encodeProto3Bytes encodeProto3U32 encodeRecordStructure encodeSessionStructure
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  PreKeyBundleData addressTextBytes parseCliAddress CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrInitialStateRes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps CliHrmContracts cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initKemCoins initBuildSecrets initSpqrParams
  handshakeInitPhys handshakeInitSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (spqr_encodeVarint_eq)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  cliRunDom cliRunEval cliRunPhys cliRunSlots cliRunStack
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  coinsPathBytes commitStoresEntries mainStackNeed MainCalleeDeps
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortTidEnv CliAbortRunEnv CliAbortPre
  cliAbortTidEnv_to_runEnv cliAbortRunEnv_with_fsEntries
  CliMainStartupCtx CliMainSpatialPre
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  bundleFilesFlat_publicBundle isSameAccountBool_validPair validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  SessionDataParts bundleAllValidRead_pqInitFor bundleDataOfFields dirValidRead_pqInputsFor
  publicBundleOf_withinCap_and_parse
  reachPqFor_encodeRecord_le_1209331_of_eq readBundleData?_eq_some_of_parse_publicBundleFor
  sessionDataBounded_of_parts sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for evalLoadSession_pqInputsFor ext_dirValidRead_nil
  keyToBytes32_bytesToKey32 storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExec_valid_of_run defaultHrmModelOps
  mainValidPhys_default_le mainValidSlots_default_le
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable
  pqInputsFor_coins_entry publicBundle_files_loadable sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ReachablePqxdhSessionFor encodeDirFor_partyAddress pqInitInputsFRawFor
  pqInitInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps hrmStackMax hrmStack_bounds
  mkCliParseExtDeps mkCliStoresExtDeps mkCliExtStoresSpqr
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliCallocStack cliHookStack cliKeyCodecPhys cliKeyCodecSlots
  cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets cliStoresSpqrOps
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
  cliOtrMaxPhys cliOtrMaxSlots
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full
  nonProtocol_to_core nonProtocol_to_runtime nonProtocol_to_wire nonProtocol_to_cliAll
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  cliPanicLocContracts_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_nonProtocol cliSpqrSendPanicExtDeps_of_nonProtocol
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_mCtx mainCtx_to_maxLogOff protocolExtWire_of_loaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  protocolCoreSubCtxs_of_full
  cli_protocolExtWire_of_nonProtocol cli_decode_varint_slow_of_nonProtocol
  cli_kem_pub_key_len_of_nonProtocol cli_service_id_parse_of_nonProtocol
  cli_protocol_addr_fmt_of_nonProtocol cli_identity_key_decode_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol cli_pre_key_record_deserialize_of_nonProtocol
  cliExtProtocol_of_nonProtocol
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges (x25519Ref_clampScalar)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  natKB natKlrPub natMeA natMeB natSpkPriv realCrypto_x25519_ne_zero
)
open BugInjection.Proofs.Computational.NatTail.SharedInitCarrier (
  natXInit natBundleBInit natStA0 nat_stA0_in_domain natKlrPub_kyber_term
  nat06_spkSig_verifies natBundleBInit_kpkSig_verifies nat_rootCreateChain_honest
  nat34EkRaw nat34SrkRaw nat34Tape nat34InitInp
  nat34_expected_ne_bug34 binaryRefinementRefuted_of_init_ne
)
open BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a (
  bug34BuildSessionState bug34InitDom bug34InitEval
)
open BugInjection.Proofs.Computational.NatTail.Bug34Initiate2b (
  bug34_handshake_initiate_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug34Carve (
  bug34FullPlacement bug34InitPlacement bug34LoadedCtx bug34Pl bug34TlsLayout bug34WritableInit
  bug34_carve_static bug34_cliStoresDirPut_ok bug34_edwardsTorsionFree_ok bug34_initCtx_ok
  bug34_nonProtocol_loaded_ok bug34_parse_ok bug34_protocolFull_loaded_ok
  bug34_ratchetPanicLoc_loaded_ok bug34_writable_ok
)

private theorem initKeyPairFromRaw32_eq_keyPairOf (raw32 : List (BitVec 8)) (h32 : raw32.length = 32) :
    initKeyPairFromRaw32 raw32 h32 = keyPairOf realCrypto ⟨raw32, h32⟩ := rfl

attribute [local irreducible] CryptoGames.RFC7748.x25519Ref
  CryptoGames.RFC7748.x25519PubFromSecretRef CryptoGames.MLKEM.kyber1024EncapsVec
  CryptoGames.SHA512.sha512CompressState CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec

private noncomputable def nat34ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := False
    spqrRecvTerminates := fun _ _ => False }

private noncomputable def nat34HrmStack : Nat :=
  hrmStackMax nat34ProtocolOps cliStoresSpqrOps

private noncomputable def nat34Hops : CliHrmModelOps :=
  { defaultHrmModelOps nat34ProtocolOps cliStoresSpqrOps nat34HrmStack with
    initDom := bug34InitDom realCrypto.F realPqxdhPrims.K nat34ProtocolOps cliStoresSpqrOps
    initEval := bug34InitEval realCrypto.F realPqxdhPrims.K nat34ProtocolOps cliStoresSpqrOps
    decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
    encDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decSignalDom := fun _ _ _ _ _ _ _ _ _ _ => False }

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private theorem coinsDraw_eq_take_of_le (tape : List (BitVec 8)) (len : Nat) (hle : len ≤ tape.length) :
    (coinsDraw tape len).1 = tape.take len := by
  unfold coinsDraw; dsimp only
  rw [Nat.min_eq_right hle, Nat.sub_self, List.replicate_zero, List.append_nil]

private theorem initKemCoins_eq_initiateKemCoins
    (t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen) :
    initKemCoins (t.toList.drop 32) = (initiateKemCoins t).toList := by
  have ht_len : t.toList.length = 192 := t.toList_length
  unfold initiateKemCoins; rw [List.Vector.toList_ofFn]
  apply List.ext_getElem
  · simp [initKemCoins]
  · intro i hi1 _
    have hi32 : i < 32 := by simpa [initKemCoins] using hi1
    dsimp only [initKemCoins] at hi1 ⊢
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [coinsDraw_eq_take_of_le _ 4 (by simp [List.length_drop, ht_len]; omega), List.drop_drop]
    have hlt : 32 + 4 * i < t.toList.length := by omega
    rcases hd : t.toList.drop (32 + 4 * i) with _ | ⟨b, _⟩
    · have : 0 < (t.toList.drop (32 + 4 * i)).length := by simp [List.length_drop, ht_len]; omega
      rw [hd] at this; simp at this
    · have h0 : (t.toList.drop (32 + 4 * i))[0]? = some b := by simp [hd]
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt] at h0
      injection h0 with hb; subst hb
      simp [List.Vector.get_eq_get_toList, List.get_eq_getElem]

private theorem spqrInitialStateRes_a2b_false (pqrKey : List (BitVec 8)) (h32 : pqrKey.length = 32) :
    spqrInitialStateRes realCrypto.F realPqxdhPrims.K (initSpqrParams pqrKey false) =
      .ok ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 pqrKey)) := by
  have hpar : initSpqrParams pqrKey false = libsignalSpqrParams false .a2b (bytesToKey32 pqrKey) := by
    unfold initSpqrParams libsignalSpqrParams libsignalChainParams Direction.ofSpqrDirection
    simp [keyToBytes32_bytesToKey32 h32]
  rw [hpar]; unfold spqrInitialStateRes
  obtain ⟨st, hok, heq, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b (bytesToKey32 pqrKey)
  rw [hok]
  change Except.ok st = Except.ok (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b (bytesToKey32 pqrKey))
  rw [heq]

private theorem hkdfDerive96_lengths (s : SignalPqxdh.Bytes) :
    let dk := (modelPrims natXInit realPEParams).hkdfDerive96 s
    (ofU8 dk.rootKey).length = 32 ∧ (ofU8 dk.chainKey).length = 32 ∧ (ofU8 dk.pqrKey).length = 32 := by
  dsimp only [modelPrims, SignalPqxdh.hkdfDerive96Ref, SignalPqxdh.hkdfExpand96Ref,
    SignalPqxdh.hmacSha256Ref, SignalPqxdh.sha256Ref]
  simp [SignalPqxdh.fitBytesRef_length]

private theorem u8Vec_toU8 (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    u8Vec n (toU8 bs) = ⟨bs, h⟩ :=
  Subtype.ext (by simp [u8Vec, CryptoVerification.E2E.fitVec, h])

private theorem u8Vec_vecU8 {n : Nat} (v : List.Vector (BitVec 8) n) :
    u8Vec n (vecU8 v) = v := by
  rcases v with ⟨bs, h⟩; exact u8Vec_toU8 bs n h

private theorem x25519Ref_ne_zero32 (a b : List.Vector (BitVec 8) 32) :
    ((x25519Ref (keyPairOf realCrypto a).privateKey.bytes
        (keyPairOf realCrypto b).publicKey.bytes).toList == List.replicate 32 0#8) = false := by
  rw [beq_eq_false_iff_ne]
  intro h0
  have h0' : (realPEParams.C.X (CryptoGames.Ratchet.clampScalar a)
      (realPEParams.C.pubKey (CryptoGames.Ratchet.clampScalar b))).toList =
      (List.Vector.replicate 32 0#8).toList := h0
  exact realCrypto_x25519_ne_zero a b (Subtype.ext h0')

private theorem encodeProto3Bytes_eq_bytesField (tag : Nat) (tb : BitVec 8)
    (ht : CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited = [tb])
    (bs : List (BitVec 8)) :
    encodeProto3Bytes tb bs = bytesField tag bs := by
  cases bs <;> simp [encodeProto3Bytes, bytesField, lenField, ht, spqr_encodeVarint_eq]

private theorem encodeDelimited_eq_lenField (tag : Nat) (tb : BitVec 8)
    (ht : CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited = [tb])
    (bs : List (BitVec 8)) :
    encodeDelimited tb bs = lenField tag bs := by
  simp [encodeDelimited, lenField, ht, spqr_encodeVarint_eq]

private theorem lenField_inj (tag : Nat) {a b : List (BitVec 8)}
    (h : lenField tag a = lenField tag b) : a = b := by
  unfold lenField at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := congrArg CryptoVerification.LibsignalProtoCodec.decodeVarint h1
  rw [CryptoVerification.LibsignalProtoCodec.decodeVarint_encodeVarint,
      CryptoVerification.LibsignalProtoCodec.decodeVarint_encodeVarint] at h2
  exact (Prod.mk.inj (Option.some.inj h2)).2

private theorem encodeOptPendingKyber_eq (b : Bool)
    (opt : Option CryptoGames.LibsignalSessionApi.PendingKyberPreKey) :
    encodeOptPendingKyber ((if b then opt else none).map .ofModel) =
      msgField 14 (if b then opt.map encPendingKyberX else none) := by
  cases b with
  | false => rfl
  | true =>
    cases opt with
    | none => rfl
    | some k =>
      simp only [↓reduceIte, Option.map, msgField, encodeOptPendingKyber, encodePendingKyber,
        encPendingKyberX, LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingKyberData.ofModel]
      rw [encodeDelimited_eq_lenField 14 0x72#8 rfl, encodeProto3Bytes_eq_bytesField 2 0x12#8 rfl]
      congr 1; congr 1
      unfold encodeProto3U32 uint32Field
      rw [show CryptoVerification.LibsignalProtoCodec.encodeKey 1 .varint = [0x08#8] from rfl,
        spqr_encodeVarint_eq]
      rfl

private theorem encodeRecordStructure_aliceBaseKey_subst (x : RecordExtras)
    (g : GhostState (List (BitVec 8))) (k2 : List (BitVec 8))
    (h0 : encodeRecordStructure [] (some (.ofSession (pqSessionOf x g))) =
      encodeRecordUnderExtras (fun _ => x) g) :
    let x' : RecordExtras := { x with aliceBaseKey := k2 }
    encodeRecordStructure [] (some (.ofSession (pqSessionOf x' g))) =
      encodeRecordUnderExtras (fun _ => x') g := by
  dsimp only
  unfold encodeRecordStructure encodePrevSessions encodeRecordUnderExtras msgField at h0 ⊢
  dsimp only at h0 ⊢
  rw [List.append_nil, encodeDelimited_eq_lenField 1 0x0a#8 rfl] at h0 ⊢
  have hs0 := lenField_inj 1 h0
  congr 1
  unfold encodeSessionStructure encStateUnderExtras ProtoSessionData.ofSession pqSessionOf at hs0 ⊢
  dsimp only at hs0 ⊢
  rw [encodeProto3Bytes_eq_bytesField 13 0x6a#8 rfl, encodeOptPendingKyber_eq,
      encodeProto3Bytes_eq_bytesField 15 0x7a#8 rfl] at hs0 ⊢
  have h1 := List.append_cancel_right hs0
  have h2 := List.append_cancel_right h1
  have hpref := List.append_cancel_right h2
  rw [hpref]

private theorem encodeRecordUnderExtras_aliceBaseKey_len (x : RecordExtras)
    (g : GhostState (List (BitVec 8))) {k2 : List (BitVec 8)}
    (hl : k2.length = x.aliceBaseKey.length) (hne1 : x.aliceBaseKey ≠ []) (hne2 : k2 ≠ []) :
    (encodeRecordUnderExtras (fun _ => { x with aliceBaseKey := k2 }) g).length =
      (encodeRecordUnderExtras (fun _ => x) g).length := by
  have hbf : (bytesField 13 k2).length = (bytesField 13 x.aliceBaseKey).length := by
    simp [bytesField, lenField, hne1, hne2, hl]
  have hbody : (encStateUnderExtras { x with aliceBaseKey := k2 } g.session).length =
      (encStateUnderExtras x g.session).length := by
    unfold encStateUnderExtras; simp only [List.length_append, hbf]
  simp only [encodeRecordUnderExtras, msgField, lenField, List.length_append, hbody]

private theorem filesOf_append_sessionB
    (pre : List (String × List (BitVec 8))) (bs : List (BitVec 8)) :
    filesOf (pre ++ [(sessionFile (partyAddress .B), bs)]) (sessionFile (partyAddress .B)) =
      some bs := by
  have hnorm : Arm64.normalizePath (sessionFile (partyAddress .B)) =
      ["sessions", (partyAddress .B).text] :=
    (LibsignalBinary.Proofs.Cli.MainBridge2.normalizePath_encodeDir_paths .B 0#32).2.2.2.2.2.1
  have hns : ["sessions", (partyAddress .B).text] ∉
      CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath :=
    fun hm =>
      (by decide : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
        q.head? ≠ some "sessions") _ hm rfl
  unfold filesOf fsView Arm64.Process.initFsState
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry, Arm64.FsState.setFd,
    Arm64.FsState.setFile, Arm64.FsState.setEntry, hnorm, hns, ↓reduceIte,
    List.isEmpty_cons, Bool.false_eq_true, List.foldl_append, List.foldl_cons, List.foldl_nil,
    beq_self_eq_true]

private theorem encodeDir_natStA0_session (idB : IdentityKey) (x : RecordExtras)
    (g : GhostState (List (BitVec 8))) :
    ∃ hdr : List (String × List (BitVec 8)),
      encodeDir realPEParams { natStA0 with peerId := some idB, session := some (x, g) } =
        hdr ++ [(sessionFile (partyAddress .B), encodeRecordUnderExtras (fun _ => x) g)] :=
  ⟨[(CryptoVerification.SignalSession.addressFile,
      CryptoVerification.SignalSession.textBytes (partyAddress .A).text),
    (CryptoVerification.SignalSession.identityKeyPairFile,
      CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf realPEParams.C natMeA.idPriv).publicKey.bytes, natMeA.idPriv.toList⟩),
    (CryptoVerification.SignalSession.registrationIdFile,
      CryptoVerification.SignalSession.le32 natMeA.regId),
    (CryptoVerification.SignalSession.identityFile (CryptoVerification.E2E.partyAddressName .B),
      idB.serialize)],
   by simp [encodeDir, natStA0, CryptoGames.Party.other]⟩

private theorem nat34_init_run_ok :
    let fs0 := initFsState (cliProcessInputs nat34InitInp)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    ∃ (x : RecordExtras) (g : GhostState (List (BitVec 8)))
      (st' : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState),
      initiateState natXInit realPEParams .A natMeA natBundleBInit nat34Tape = some (x, g) ∧
      x.aliceBaseKey = (keyPairOf realPEParams.C nat34EkRaw).publicKey.serialize ∧
      cliRunDom nat34Hops fs0.entries (.init rName rDev (bytesOfString bundleDir)) {} [] nat34Tape.toList ∧
      cliRunEval nat34Hops fs0.entries (.init rName rDev (bytesOfString bundleDir)) {} [] nat34Tape.toList =
        .ok (st', []) ∧
      LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st' ∧
      fsView { fs0 with entries := commitStoresEntries fs0.entries st' } (sessionFile (partyAddress .B)) =
        some (encodeRecordUnderExtras
          (fun _ => { x with aliceBaseKey := (keyPairOf realPEParams.C nat34SrkRaw).publicKey.serialize })
          g) := by
  intro fs0 rName rDev
  let files := (publicBundleOf natBundleBInit).files bundleDir
  let cmd : Cmd := .init (partyAddress .B) bundleDir
  let lName := bytesOfString (partyAddress .A).name
  let lDev := BitVec.ofNat 8 (partyAddress .A).device
  have hEqInp : pqInitInputsFRawFor realPEParams (partyAddress .A) (partyAddress .B) natStA0 files nat34Tape =
      nat34InitInp :=
    pqInitInputsFor_partyAddress realPEParams natStA0 natBundleBInit nat34Tape
  have hpair := validAddressPair_partyAddress
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr nat_stA0_in_domain
  have hflat := bundleFilesFlat_publicBundle natBundleBInit
  obtain ⟨hcap, hparse_b⟩ := publicBundleOf_withinCap_and_parse natBundleBInit
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B)
    (st := natStA0) (cmd := cmd) (extra := files) (coins := nat34Tape.toList) (stdin := []) hpair (by simp [cmd]) hflat
  have hst_ev := storesEval_pqInputsFor hpair hdomFor (cmd := cmd) (extra := files)
    (coins := nat34Tape.toList) (stdin := []) (by simp [cmd]) hflat
  have hload_s := evalLoadSession_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomFor
    (cmd := cmd) (extra := files) (coins := nat34Tape.toList) (stdin := []) (by simp [cmd]) hflat
  have hb_all := bundleAllValidRead_pqInitFor (W := realPEParams) (aA := partyAddress .A)
    (aB := partyAddress .B) (st := natStA0) (peer := partyAddress .B) (extra := files)
    (coins := nat34Tape.toList) (stdin := []) hpair hflat
  have hrd := readBundleData?_eq_some_of_parse_publicBundleFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := natStA0) (peer := partyAddress .B)
    (extra := files) (coins := nat34Tape.toList) (stdin := []) hpair hflat hcap hparse_b rDev
  have hdeser : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt fs0.entries
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes []
        (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs := by
    intro bs hg hne
    dsimp only [fs0] at hg; rw [← hEqInp] at hg
    exact sessDeserBounded_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomFor
      (cmd := cmd) (extra := files) (coins := nat34Tape.toList) (stdin := []) (by simp [cmd]) hflat hg hne
  dsimp only [pqInitInputsFRawFor, LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty] at hEqInp
  have hfs_eq : fs0 = initFsState (cliProcessInputs (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor
      realPEParams (partyAddress .A) (partyAddress .B) natStA0 cmd files nat34Tape.toList [])) := by
    dsimp only [fs0]; rw [← hEqInp]; rfl
  dsimp only at hdvr hst_ev hload_s
  rw [← hfs_eq] at hdvr hst_ev hload_s
  dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty, natStA0,
    CryptoGames.Party.other] at hst_ev hload_s
  dsimp only [cmd] at hfs_eq
  rw [← hfs_eq] at hb_all hrd
  let bd := bundleDataOfFields natBundleBInit rDev
  have hspk_ok : nat34ProtocolOps.sigVerify bd.identityKey.publicKey
      bd.signedPreKeyPublic.serialize bd.signedPreKeySig = true := by
    change cliProtocolOps.sigVerify ⟨natBundleBInit.idPub⟩
      (PublicKey.serialize ⟨natBundleBInit.spkPub⟩) natBundleBInit.spkSig.toList = true
    rw [cliProtocolFullLawsFor_holds.sigVerify_eq natXInit ⟨natBundleBInit.idPub⟩
      (PublicKey.serialize ⟨natBundleBInit.spkPub⟩) natBundleBInit.spkSig.toList
      (by simp [PublicKey.serialize])]
    exact nat06_spkSig_verifies
  have hkpk_sig_m : (modelPrims natXInit realPEParams).sigVerify (vecU8 natBundleBInit.idPub)
      (SignalPqxdh.encodeKEM (vecU8 natBundleBInit.kpkPub)) (vecU8 natBundleBInit.kpkSig) = true :=
    natBundleBInit_kpkSig_verifies
  have hkpk_ok : nat34ProtocolOps.sigVerify bd.identityKey.publicKey
      (8#8 :: bd.kyberPreKeyPublicRaw) bd.kyberPreKeySig = true := by
    change cliProtocolOps.sigVerify ⟨natBundleBInit.idPub⟩
      (8#8 :: natBundleBInit.kpkPub.toList) natBundleBInit.kpkSig.toList = true
    rw [cliProtocolFullLawsFor_holds.sigVerify_eq natXInit ⟨natBundleBInit.idPub⟩
      (8#8 :: natBundleBInit.kpkPub.toList) natBundleBInit.kpkSig.toList
      (by simp [natBundleBInit.kpkPub.toList_length])]
    exact hkpk_sig_m
  have ht192 : nat34Tape.toList.length = 192 := nat34Tape.toList_length
  have htake_ek : nat34Tape.toList.take 32 = nat34EkRaw.toList := by decide
  have hdrop_srk : (nat34Tape.toList.drop 160).take 32 = nat34SrkRaw.toList := by decide
  have hbase_kp : initKeyPairFromRaw32 (coinsDraw nat34Tape.toList 32).1 (coinsDraw_fst_length nat34Tape.toList 32) =
      keyPairOf realCrypto nat34EkRaw := by
    rw [initKeyPairFromRaw32_eq_keyPairOf]
    apply congrArg (keyPairOf realCrypto); apply Subtype.ext
    exact (coinsDraw_eq_take_of_le _ 32 (by omega)).trans htake_ek
  let idA := keyPairOf realCrypto natMeA.idPriv
  let baseKp := keyPairOf realCrypto nat34EkRaw
  have hdh1 : ((x25519Ref idA.privateKey.bytes bd.signedPreKeyPublic.bytes).toList ==
      List.replicate 32 0#8) = false :=
    x25519Ref_ne_zero32 natMeA.idPriv natSpkPriv
  have hdh2 : ((x25519Ref baseKp.privateKey.bytes bd.identityKey.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false :=
    x25519Ref_ne_zero32 nat34EkRaw natMeB.idPriv
  have hdh3 : ((x25519Ref baseKp.privateKey.bytes bd.signedPreKeyPublic.bytes).toList ==
      List.replicate 32 0#8) = false :=
    x25519Ref_ne_zero32 nat34EkRaw natSpkPriv
  have h32_kc : (initKemCoins (nat34Tape.toList.drop 32)).length = 32 := by simp [initKemCoins]
  let kemOut := realPqxdhPrims.encaps natKlrPub (initiateKemCoins nat34Tape)
  have hkem_eq : nat34ProtocolOps.kyberEncaps bd.kyberPreKeyPublicRaw (initKemCoins (nat34Tape.toList.drop 32)) =
      (kemOut.1.toList, kemOut.2.toList) := by
    change cliProtocolOps.kyberEncaps natKlrPub.toList (initKemCoins (nat34Tape.toList.drop 32)) = _
    rw [cliProtocolFullLawsFor_holds.kyberEncaps_eq natKlrPub.toList _ natKlrPub.toList_length h32_kc,
        show (⟨natKlrPub.toList, natKlrPub.toList_length⟩ : List.Vector _ 1568) = natKlrPub from Subtype.ext rfl,
        show (⟨initKemCoins (nat34Tape.toList.drop 32), h32_kc⟩ : List.Vector _ 32) = initiateKemCoins nat34Tape from
          Subtype.ext (initKemCoins_eq_initiateKemCoins nat34Tape)]
  let dh1 := (x25519Ref idA.privateKey.bytes bd.signedPreKeyPublic.bytes).toList
  let dh2 := (x25519Ref baseKp.privateKey.bytes bd.identityKey.publicKey.bytes).toList
  let dh3 := (x25519Ref baseKp.privateKey.bytes bd.signedPreKeyPublic.bytes).toList
  let secrets := toU8 (initBuildSecrets dh1 dh2 dh3 none kemOut.2.toList)
  let dk := (modelPrims natXInit realPEParams).hkdfDerive96 secrets
  have hder_eq : ∀ s, nat34ProtocolOps.deriveKeys s =
      let dk' := (modelPrims natXInit realPEParams).hkdfDerive96 (toU8 s)
      (ofU8 dk'.rootKey, ⟨bytesToKey32 (ofU8 dk'.chainKey), 0#32⟩, ofU8 dk'.pqrKey) :=
    fun s => cliProtocolFullLawsFor_holds.deriveKeys_eq natXInit s
  obtain ⟨hrk32, _, hpqr32⟩ := hkdfDerive96_lengths secrets
  have hsend_kp : initKeyPairFromRaw32 (coinsDraw ((nat34Tape.toList.drop 32).drop 128) 32).1
      (coinsDraw_fst_length ((nat34Tape.toList.drop 32).drop 128) 32) =
      keyPairOf realCrypto nat34SrkRaw := by
    rw [initKeyPairFromRaw32_eq_keyPairOf]
    apply congrArg (keyPairOf realCrypto); apply Subtype.ext
    change (coinsDraw ((nat34Tape.toList.drop 32).drop 128) 32).1 = nat34SrkRaw.toList
    rw [List.drop_drop, coinsDraw_eq_take_of_le _ 32 (by simp [List.length_drop, ht192])]
    exact hdrop_srk
  have hsend_gen : KeyPair.generate realCrypto (bytesToKey32 ((nat34Tape.toList.drop 160).take 32)) =
      keyPairOf realCrypto nat34SrkRaw := by
    rw [hdrop_srk]; unfold KeyPair.generate
    exact congrArg (keyPairOf realCrypto) (Subtype.ext (keyToBytes32_bytesToKey32 nat34SrkRaw.toList_length))
  let sendKp := keyPairOf realCrypto nat34SrkRaw
  have hcc_hon := nat_rootCreateChain_honest
    (bytesToKey32 (ofU8 dk.rootKey)) nat34SrkRaw natSpkPriv
  rcases hcc_ex : rootCreateChain realCrypto (bytesToKey32 (ofU8 dk.rootKey))
      bd.signedPreKeyPublic sendKp.privateKey with _ | ⟨sendRk, sendCk⟩
  · change rootCreateChain realPEParams.C (bytesToKey32 (ofU8 dk.rootKey))
      (keyPairOf realPEParams.C natSpkPriv).publicKey
      (keyPairOf realPEParams.C nat34SrkRaw).privateKey = _ at hcc_ex
    rw [hcc_hon] at hcc_ex; cases hcc_ex
  have hcc_eval : nat34ProtocolOps.createChainEval (ofU8 dk.rootKey) bd.signedPreKeyPublic sendKp.privateKey =
      .ok (keyToBytes32 sendRk, sendCk) := by
    change cliProtocolOps.createChainEval (ofU8 dk.rootKey) bd.signedPreKeyPublic sendKp.privateKey = _
    have hc := cliProtocolFullLawsFor_holds.createChainEval_eq (bytesToKey32 (ofU8 dk.rootKey))
      bd.signedPreKeyPublic sendKp.privateKey
    rw [keyToBytes32_bytesToKey32 hrk32, hcc_ex] at hc
    exact hc
  have hself : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      ⟨idA.publicKey⟩ lName bd.identityKey rName = false :=
    isSameAccountBool_validPair hpair .A ⟨idA.publicKey⟩ bd.identityKey
  have hspqr : spqrInitialStateRes realCrypto.F realPqxdhPrims.K
      (initSpqrParams (ofU8 dk.pqrKey) (LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
        ⟨idA.publicKey⟩ lName bd.identityKey rName)) =
      .ok ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey))) := by
    rw [hself]; exact spqrInitialStateRes_a2b_false (ofU8 dk.pqrKey) hpqr32
  let pqState := (pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey))
  let x_out := initiatorRecordExtras natMeA natBundleBInit baseKp.publicKey kemOut.1
  let s_out := (((SessionState.new currentVersion ⟨idA.publicKey⟩ ⟨⟨natBundleBInit.idPub⟩⟩ sendRk pqState).addReceiverChain
    ⟨natBundleBInit.spkPub⟩ ⟨bytesToKey32 (ofU8 dk.chainKey), 0⟩).setSenderChain sendKp sendCk).setUnacknowledgedPreKeyMessage
  let g_out : GhostState (List (BitVec 8)) := ⟨.A, s_out, 0, [0]⟩
  have hinit_ok : initiateState natXInit realPEParams .A natMeA natBundleBInit nat34Tape = some (x_out, g_out) := by
    have hkem_m : (modelPrims natXInit realPEParams).kemEncaps (vecU8 natBundleBInit.kpkPub)
        (vecU8 (initiateKemCoins nat34Tape)) = some (vecU8 kemOut.2, vecU8 kemOut.1) := by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, SignalPqxdh.kyberPkLen]
      simp only [show ((vecU8 natBundleBInit.kpkPub).length == 1568) = true by
        simp [vecU8, natBundleBInit.kpkPub.toList_length], ↓reduceIte, u8Vec_vecU8]; rfl
    have hx_idA : (modelPrims natXInit realPEParams).x25519
        (vecU8 (keyPairOf realCrypto natMeA.idPriv).privateKey.bytes)
        (vecU8 natBundleBInit.spkPub) = toU8 dh1 := by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [u8Vec_vecU8, u8Vec_vecU8, show realPEParams.C.X = x25519Ref from rfl,
        x25519Ref_clampScalar]; rfl
    have hx_b1 : (modelPrims natXInit realPEParams).x25519 (toU8 (nat34Tape.toList.take 32))
        (vecU8 natBundleBInit.idPub) = toU8 dh2 := by
      rw [htake_ek]
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, baseKp, keyPairOf]
      rw [u8Vec_toU8 _ 32 nat34EkRaw.toList_length, u8Vec_vecU8]; rfl
    have hx_b2 : (modelPrims natXInit realPEParams).x25519 (toU8 (nat34Tape.toList.take 32))
        (vecU8 natBundleBInit.spkPub) = toU8 dh3 := by
      rw [htake_ek]
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, baseKp, keyPairOf]
      rw [u8Vec_toU8 _ 32 nat34EkRaw.toList_length, u8Vec_vecU8]; rfl
    have hx_bpub : (modelPrims natXInit realPEParams).x25519Base (toU8 (nat34Tape.toList.take 32)) =
        vecU8 baseKp.publicKey.bytes := by
      rw [htake_ek]
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, baseKp, keyPairOf]
      rw [u8Vec_toU8 _ 32 nat34EkRaw.toList_length]; rfl
    have hne_u8 (bs : List (BitVec 8)) (h : (bs == List.replicate 32 0#8) = false) :
        (toU8 bs != List.replicate 32 (0 : UInt8)) = true := by
      rw [bne_iff_ne]; intro heq
      have : bs = List.replicate 32 0#8 := by
        have := congrArg ofU8 heq
        simpa [ofU8, toU8, List.map_map, Function.comp_def] using this
      rw [this] at h; simp at h
    have hsec_eq : SignalPqxdh.buildSecrets (toU8 dh1) (toU8 dh2) (toU8 dh3) none (vecU8 kemOut.2) = secrets := by
      unfold secrets initBuildSecrets SignalPqxdh.buildSecrets SignalPqxdh.F_X25519
      simp [toU8, vecU8]
    unfold initiateState SignalPqxdh.Model.initiateKeys initiateInput
    rw [show realPEParams.C = realCrypto from rfl]
    dsimp only [bind, Option.bind, pure, guard]
    have hsig1 : (modelPrims natXInit realPEParams).sigVerify (vecU8 natBundleBInit.idPub)
        (SignalPqxdh.encodeEC (vecU8 natBundleBInit.spkPub)) (vecU8 natBundleBInit.spkSig) = true :=
      nat06_spkSig_verifies
    have hopk_none : Option.map (fun x => (modelPrims natXInit realPEParams).x25519
        (toU8 (nat34Tape.toList.take 32)) x.2)
        (Option.map (fun x => (CryptoVerification.E2E.u32 x.1, vecU8 x.2)) natBundleBInit.opk) =
        none := rfl
    simp only [↓reduceIte, hsig1, hkpk_sig_m, hkem_m, hx_idA, hx_b1, hx_b2, hx_bpub,
      hne_u8 dh1 hdh1, hne_u8 dh2 hdh2, hne_u8 dh3 hdh3, hopk_none, hsec_eq,
      show SignalPqxdh.dhOptNonZero none = true from rfl]
    unfold initializeInitiatorSession; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hsend_gen]
    have hcc_eq : rootCreateChain realCrypto
        (bytesToKey32 (ofU8 ((modelPrims natXInit realPEParams).hkdfDerive96 secrets).rootKey))
        ⟨natBundleBInit.spkPub⟩ (keyPairOf realCrypto nat34SrkRaw).privateKey =
        .ok (sendRk, sendCk) := hcc_ex
    rw [hcc_eq]; dsimp only [x_out, g_out, s_out, pqState]
    rw [u8Vec_vecU8, u8Vec_vecU8]
  have hR_out : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      natMeA x_out g_out :=
    ReachablePqxdhSessionFor.initiate natXInit .A natMeA natBundleBInit nat34Tape x_out g_out hinit_ok
  let x_bug : RecordExtras := { x_out with aliceBaseKey := sendKp.publicKey.serialize }
  let newSd := bug34BuildSessionState ⟨idA.publicKey⟩ bd baseKp.publicKey sendKp
    (keyToBytes32 sendRk) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk pqState kemOut.1.toList natMeA.regId
  have hsd_eq : newSd = ProtoSessionData.ofSession (pqSessionOf x_bug g_out) := rfl
  have hsenc0 : encodeRecordStructure [] (some (.ofSession (pqSessionOf x_out g_out))) =
      encodeRecordUnderExtras (fun _ => x_out) g_out :=
    Option.some.inj (cliProtocolFullLawsFor_holds.sessEnc_curr hR_out rfl)
  have hsenc : cliStoresSpqrOps.sessEnc [] (some newSd) =
      some (encodeRecordUnderExtras (fun _ => x_bug) g_out) := by
    rw [hsd_eq]
    exact congrArg some (encodeRecordStructure_aliceBaseKey_subst x_out g_out sendKp.publicKey.serialize hsenc0)
  have hparts_bug : SessionDataParts newSd := by
    have hp := sessionDataParts_reachPqFor hR_out rfl
    refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
    change sendKp.publicKey.serialize.length = 33
    simp [PublicKey.serialize]
  have hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some newSd) :=
    cliProtocolFullLawsFor_holds.sessSerBounded_of_bounded [] newSd (by decide) nofun
      (sessionDataBounded_of_parts hparts_bug)
  have hrec_le : (encodeRecordUnderExtras (fun _ => x_bug) g_out).length ≤
      Arm64.FS_SAFE_MAX_FILESIZE := by
    have hlen_eq : (encodeRecordUnderExtras (fun _ => x_bug) g_out).length =
        (encodeRecordUnderExtras (fun _ => x_out) g_out).length :=
      encodeRecordUnderExtras_aliceBaseKey_len x_out g_out
        (by simp [x_out, initiatorRecordExtras, PublicKey.serialize])
        (by simp [x_out, initiatorRecordExtras, PublicKey.serialize])
        (by simp [PublicKey.serialize])
    have := reachPqFor_encodeRecord_le_1209331_of_eq hR_out rfl
    unfold Arm64.FS_SAFE_MAX_FILESIZE; omega
  have hdom_init : bug34InitDom realCrypto.F realPqxdhPrims.K nat34ProtocolOps cliStoresSpqrOps
      fs0.entries rName rDev lName lDev [] [] [] bd nat34Tape.toList := by
    refine ⟨by decide, by decide, by simp [bd, bundleDataOfFields], by simp [bd, bundleDataOfFields],
      by simp [bd, bundleDataOfFields], rfl,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, hdeser, hst_ev.2.2.2.1, hspk_ok, hkpk_ok,
      hload_s, rfl, Or.inr natKlrPub_kyber_term,
      ⟨idA.publicKey⟩, idA.privateKey, keyToBytes32 sendRk, sendCk, pqState, natMeA.regId,
      encodeRecordUnderExtras (fun _ => x_bug) g_out, hst_ev.2.1, hst_ev.2.2.1, ?_⟩
    dsimp (config := { zetaDelta := false }) only
    simp only [hbase_kp, hkem_eq, hder_eq, hsend_kp]
    exact ⟨hdh1, hdh2, hdh3, hcc_eval, hspqr, hser_bnd, hsenc⟩
  have hev_init : bug34InitEval realCrypto.F realPqxdhPrims.K nat34ProtocolOps cliStoresSpqrOps
      fs0.entries rName rDev lName lDev [] [] [] bd nat34Tape.toList =
      .ok ([], [(rName, bd.identityKey.publicKey.serialize)],
        [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x_bug) g_out)]) := by
    unfold bug34InitEval
    rw [hst_ev.2.2.2.1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hspk_ok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hkpk_ok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hload_s]; dsimp only [natStA0]
    rw [hst_ev.2.1, hbase_kp]
    dsimp (config := { zetaDelta := false }) only
    rw [show keyPairOf realPEParams.C natMeA.idPriv = idA from rfl,
        show keyPairOf realCrypto nat34EkRaw = baseKp from rfl,
        show (x25519Ref idA.privateKey.bytes bd.signedPreKeyPublic.bytes).toList = dh1 from rfl,
        show (x25519Ref baseKp.privateKey.bytes bd.identityKey.publicKey.bytes).toList = dh2 from rfl,
        show (x25519Ref baseKp.privateKey.bytes bd.signedPreKeyPublic.bytes).toList = dh3 from rfl,
        hdh1, hdh2, hdh3]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show bd.preKeyPublic = none from rfl]
    dsimp (config := { zetaDelta := false }) only
    rw [show (bd.kyberPreKeyPublicRaw.length != 1568) = false by simp [bd, bundleDataOfFields]]
    simp only [Bool.false_eq_true, ↓reduceIte, hkem_eq, hder_eq, hsend_kp]
    rw [show toU8 (initBuildSecrets dh1 dh2 dh3 none kemOut.2.toList) = secrets from rfl,
        show (modelPrims natXInit realPEParams).hkdfDerive96 secrets = dk from rfl,
        show keyPairOf realCrypto nat34SrkRaw = sendKp from rfl,
        hcc_eval]
    dsimp (config := { zetaDelta := false }) only
    rw [hspqr]
    dsimp (config := { zetaDelta := false }) only
    rw [hst_ev.2.2.1]
    dsimp (config := { zetaDelta := false }) only [Option.map]
    rw [show nat34ProtocolOps.promotePrev [] none = [] from rfl,
        show (pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)) = pqState from rfl,
        show bug34BuildSessionState ⟨idA.publicKey⟩ bd baseKp.publicKey sendKp
          (keyToBytes32 sendRk) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk pqState
          kemOut.1.toList natMeA.regId = newSd from rfl,
        hsenc]
    rfl
  let st' : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
    { identityPeers := [(rName, bd.identityKey.publicKey.serialize)],
      sessions := [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x_bug) g_out)] }
  have hcom := commit_peer_session_fsView_for (W := realPEParams) (aA := partyAddress .A)
    (aB := partyAddress .B) (st := natStA0) (cmd := cmd) (extra := files)
    (coins := nat34Tape.toList) (stdin := []) hpair (by simp [cmd]) hflat
    ⟨⟨natBundleBInit.idPub⟩⟩ x_bug g_out hrec_le
  refine ⟨x_out, g_out, st', hinit_ok, rfl, ?_, ?_, ?_, ?_⟩
  · unfold cliRunDom; dsimp only [nat34Hops]
    rw [hst_ev.1, hrd]
    exact ⟨hdvr.1 [] nofun, hb_all, fun _ hbd => Option.some.inj hbd ▸ hdom_init⟩
  · unfold cliRunEval; dsimp only [nat34Hops]
    rw [hst_ev.1, hrd]; dsimp only
    rw [hev_init]
  · rw [hfs_eq]; exact hcom.1
  · have hxbug_eq :
        ({ x_out with aliceBaseKey := (keyPairOf realPEParams.C nat34SrkRaw).publicKey.serialize } :
          RecordExtras) = x_bug := rfl
    rw [hfs_eq, hxbug_eq]
    refine Eq.trans (congrFun hcom.2 (sessionFile (partyAddress .B))) ?_
    rw [encodeDirFor_partyAddress]
    obtain ⟨hdr, hhdr⟩ := encodeDir_natStA0_session ⟨⟨natBundleBInit.idPub⟩⟩ x_bug g_out
    rw [hhdr, ← List.append_assoc]
    exact filesOf_append_sessionB _ _

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhBinaryCorrect`
(`BinaryRefinementRefuted`) on `Natural/Bug34`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug34_parse_ok
  let cmd : Cmd := .init (partyAddress .B) bundleDir
  let files := (publicBundleOf natBundleBInit).files bundleDir
  let fs0 := initFsState (cliProcessInputs nat34InitInp)
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  obtain ⟨x_out, g_out, st', hinit_ok, hx_ek, hrun_dom, hrun_ev, hcom_valid, hfs_bug⟩ := nat34_init_run_ok
  let oBug : Outcome := .exited 0 [] (fsView { fs0 with entries := commitStoresEntries fs0.entries st' })
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inl rfl)
  have hEqInp : pqInitInputsFRawFor realPEParams (partyAddress .A) (partyAddress .B) natStA0 files nat34Tape =
      nat34InitInp :=
    pqInitInputsFor_partyAddress realPEParams natStA0 natBundleBInit nat34Tape
  have hflat := bundleFilesFlat_publicBundle natBundleBInit
  have hargv_eq : nat34InitInp.argv = cmd.argv := rfl
  have hascii_inp : ∀ a ∈ nat34InitInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [hargv_eq]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack nat34InitInp.argv := by
    rw [hargv_eq]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr nat_stA0_in_domain
  have hdirs : ∀ d ∈ nat34InitInp.dirs, CryptoVerification.SignalSession.LoadablePath d := by
    rw [← hEqInp]
    exact pqInputs_dirs_loadable realPEParams natStA0 cmd files nat34Tape.toList [] (by simp [cmd])
  have hfiles : ∀ f ∈ nat34InitInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    rw [← hEqInp]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (publicBundle_files_loadable natBundleBInit)
      (by rw [nat34Tape.toList_length]; decide) []
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file nat34Tape.toList) := by
    dsimp only [fs0]; rw [← hEqInp]
    exact pqInputsFor_coins_entry realPEParams hpair natStA0 cmd (extra := files)
      (by intro f hf; exact hflat f hf) nat34Tape.toList []
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .init (partyAddress .B).text bundleDir
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let hplStart := cliStartupPlacement_of_full bug34FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug34FullPlacement
  let hplMut : MutantCliStartupPlacement bug34Pl 0x241ad0#64 :=
    { startup := bug34FullPlacement.startup, mallocng := bug34FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := bug34FullPlacement.entry_eq,
      entry_ge_mmap_min := bug34FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := bug34FullPlacement.reg_frame_zero,
      cxa_fin_zero := bug34FullPlacement.cxa_fin_zero,
      dereg_frame_zero := bug34FullPlacement.dereg_frame_zero,
      init_arr0 := bug34FullPlacement.init_arr0, init_arr1 := bug34FullPlacement.init_arr1,
      init_arr2 := bug34FullPlacement.init_arr2, fini_arr0 := bug34FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug34FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug34FullPlacement.wire
  have hfmt_load : bug34LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug34Pl :=
    nonProtocol_to_cliRuntimeFmt bug34_nonProtocol_loaded_ok
  have hprotSub := protocolCoreSubCtxs_of_full bug34_protocolFull_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := nat34InitInp) (o := oBug)
    (finalOut := []) (finalEntries := commitStoresEntries fs0.entries st')
    hplMut bug34TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => bug34_carve_static hparse hl)
    (nonProtocol_to_core bug34_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll bug34_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    bug34_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_init_ne hparse natStA0 nat_stA0_in_domain rfl
      natBundleBInit nat34Tape hrun_res.2 (nat34_expected_ne_bug34 hinit_ok hx_ek hfs_bug)
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (bug34Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp nat34InitInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug34LoadedCtx ∗ emp) s0.sp nat34InitInp
      0x200040#64 0x241ad0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug34Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv bug34Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ bug34LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        bug34Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug34_nonProtocol_loaded_ok
    have hprot : mainCtx ⊢ LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.ProtocolFullLoadedCtx bug34Pl :=
      Entails.trans hload_proj bug34_protocolFull_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug34Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug34Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
        onExit bug34Pl mainCtx m realCrypto.F realPqxdhPrims.K nat34ProtocolOps
        (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_nonProtocol (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := False) (spqrRecvTerm := fun _ _ => False)
        hplStart hplFmt hrt hwire {} {} bug34TlsLayout rfl bug34_nonProtocol_loaded_ok
        hprotSub
        (protocolFullLoadedCtx_to_codecsCore bug34_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_session bug34_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_pqxdhCanon bug34_protocolFull_loaded_ok)
        bug34_edwardsTorsionFree_ok
        (protocolFullLoadedCtx_to_ratchetPqxdh bug34_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_setSessionState bug34_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_findRecvChain bug34_protocolFull_loaded_ok)
        bug34_ratchetPanicLoc_loaded_ok
        hfmt_load
        (fun h => False.elim h) (fun h => False.elim h)
        (fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug34FullPlacement hrt
            nat34InitInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
            (by decide) (by decide) pP aP sP dqP dqK u aK pa sa)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug34FullPlacement hrt
            nat34InitInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hterm, _, _⟩ =>
                pure_intro hterm))
        (fun h => False.elim h)
    have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
      (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
    have hprost := protocolProstPrimitives_ok m bug34FullPlacement.protocolFull.core
      (protocolFullLoadedCtx_to_codecsCoreNoTryFrom hprot) (protocolFullLoadedCtx_to_allocDrop hprot)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        bug34_nonProtocol_loaded_ok hprotSub.core)
    let ext : CliExternalSubsystemDeps onExit bug34Pl mainCtx m realCrypto.F realPqxdhPrims.K
        nat34ProtocolOps cliStoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          bug34_nonProtocol_loaded_ok hprotSub.core
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_nonProtocol bug34FullPlacement hrt nat34InitInp Q0
          s0.sp γ lseFlag hnp
          (fun _ => protocolFullLoadedCtx_to_crypto hprot)
          (fun _ => protocolFullLoadedCtx_to_ratchetPqxdh hprot)
          hlse mainCtx_to_maxLogOff hm_ctx fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
            ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver
            macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa
            haddr =>
            abiCallOk_conseq
              (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
                macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
                pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
                serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
                bug34FullPlacement.protocolFull.core hrt
                (protocolFullLoadedCtx_to_core hprot) (protocolFullLoadedCtx_to_crypto hprot)
                (protocolFullLoadedCtx_to_codecs hprot) (nonProtocol_to_runtime hnp) hm_ctx
                (cli_sha256_compress_of_nonProtocol bug34FullPlacement nat34InitInp Q0 s0.sp γ hnp hm_ctx)
                (cli_memcpy_uninit_of_nonProtocol bug34FullPlacement hnp)
                (cli_memset_uninit_of_nonProtocol bug34FullPlacement hnp))
              (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
                dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_nonProtocol bug34FullPlacement hrt
          nat34InitInp Q0 s0.sp γ lseFlag hnp
          (fun _ => protocolFullLoadedCtx_to_crypto hprot)
          (fun _ => protocolFullLoadedCtx_to_ratchetPqxdh hprot) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol bug34FullPlacement bug34TlsLayout nat34InitInp Q0
            s0.sp γ lseFlag featWord (Entails.trans (sepConj_elim_left _ _)
              bug34_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug34_nonProtocol_loaded_ok hprotSub.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug34_nonProtocol_loaded_ok hprotSub.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug34_nonProtocol_loaded_ok hprotSub.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt bug34_nonProtocol_loaded_ok hfmt_load hprotSub.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart hprotSub.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire bug34_nonProtocol_loaded_ok hprotSub.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt bug34_nonProtocol_loaded_ok hprotSub.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug34_nonProtocol_loaded_ok hprotSub
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug34_nonProtocol_loaded_ok hprotSub
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug34_nonProtocol_loaded_ok hprotSub
          (protocolFullLoadedCtx_to_sessionSerialize bug34_protocolFull_loaded_ok)
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug34_nonProtocol_loaded_ok hprotSub
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hterm _ _ =>
          False.elim hterm }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll bug34FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj bug34_cliStoresDirPut_ok) hm_ctx
      bug34FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    obtain ⟨hstk_init, _, _⟩ := hrmStack_bounds m nat34ProtocolOps cliStoresSpqrOps
    have hinit_ctx : BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a.Bug34InitCtx bug34Pl mainCtx :=
      { initiate := Entails.trans hload_proj bug34_initCtx_ok.initiate
        kemPubSer := Entails.trans hload_proj bug34_initCtx_ok.kemPubSer
        memcpy := Entails.trans hload_proj bug34_initCtx_ok.memcpy
        coins := Entails.trans hload_proj bug34_initCtx_ok.coins
        storesVt := Entails.trans hload_proj bug34_initCtx_ok.storesVt
        cst8Off48 := Entails.trans hload_proj bug34_initCtx_ok.cst8Off48
        dropSs := Entails.trans hload_proj bug34_initCtx_ok.dropSs
        dropChain := Entails.trans hload_proj bug34_initCtx_ok.dropChain }
    have hrm : CliHrmContracts onExit bug34Pl mainCtx m nat34Hops (CliAbortRunEnv abortTidEnv) :=
      { initiate_ok := fun sr rp lp sp ip bp np dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 b tp pa sa =>
          bug34_handshake_initiate_ok m realCrypto.F realPqxdhPrims.K nat34ProtocolOps cliStoresSpqrOps
            nat34Hops (CliAbortRunEnv abortTidEnv) sr rp lp sp ip bp np dr dl db df dt dsp ent
            rn rd ln ld c1 c2 c3 b tp pa sa bug34InitPlacement hinit_ctx hm_ctx ext.protocol hs
            rfl rfl (Nat.le_refl _) (Nat.le_refl _) hstk_init
        decrypt_prekey_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat34Hops] at h; simp only [and_false, false_and] at h)
        encrypt_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat34Hops] at h; simp only [and_false, false_and] at h)
        decrypt_signal_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat34Hops] at h; simp only [and_false, false_and] at h) }
    have hmain_deps : MainCalleeDeps onExit bug34Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom nat34Hops))
        (cliRunEval nat34Hops) (cliRunPhys nat34ProtocolOps nat34Hops)
        (cliRunSlots nat34ProtocolOps nat34Hops) (cliRunStack m nat34ProtocolOps nat34Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m nat34ProtocolOps nat34Hops ext.protocol
            hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 nat34InitInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom nat34Hops) (cliRunEval nat34Hops)
        (cliRunPhys nat34ProtocolOps nat34Hops) (cliRunSlots nat34ProtocolOps nat34Hops)
        (cliRunStack m nat34ProtocolOps nat34Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some nat34Tape.toList) [] [] (2 ^ 30) 130800,
      false, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some nat34Tape.toList) [] []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + nat34ProtocolOps.callStack + nat34HrmStack ≤ 6283264 := cli_stack_main_le
      have hhs : nat34Hops.hrmStack = nat34HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length nat34InitInp, hargv_eq]; rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd nat34InitInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr hargv_eq k
            (transparentArgvPairs_cliInputs0_length nat34InitInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le nat34ProtocolOps cliStoresSpqrOps nat34HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le 0
      have hsa_ok := mainValidSlots_default_le nat34ProtocolOps cliStoresSpqrOps nat34HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le 0
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          nat34Tape.toList.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < 0) →
          cliRunDom nat34Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v []) nat34Tape.toList ∧
          (∀ st'' out, cliRunEval nat34Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v []) nat34Tape.toList = .ok (st'', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st'') := by
        intro pn pd had _ _ _
        have heq := Option.some.inj (hparse_v.symm.trans had)
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨hrun_dom, fun st'' out hok => ?_⟩
        rw [show v.toCallVal rName rDev = .init rName rDev (bytesOfString bundleDir) from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v [] = [] from rfl,
          hrun_ev] at hok
        injection hok with h'
        rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcom_valid
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
        CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hpa_ok, hsa_ok, hpre_v⟩ ?_
      have hab_al : (if false then abortEnv else emp) ⊢
          (match parseCliAddress uuidTryParse v.addrBytes with
           | some (pn, pd) =>
             if nat34Tape.toList.length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < 0) ∧
                (cliRunEval nat34Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v []) nat34Tape.toList).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]; dsimp only
        rw [show v.toCallVal rName rDev = .init rName rDev (bytesOfString bundleDir) from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v [] = [] from rfl,
          hrun_ev]
        simp only [Bool.false_eq_true, ↓reduceIte, LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic,
          and_false]
        exact Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug34Pl 1#64 0 ∗
          AtomSep.stdinStream [] ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug34Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug34Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug34Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug34Pl 1#64 0 ∗
            AtomSep.stdinStream [] ∗ CliHwStorageInv bug34Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : nat34Tape.toList.length ≤ FILE_CAP := by rw [nat34Tape.toList_length]; decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true := rfl
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < 0) := by decide
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, List.length_nil, hnover, and_self, ↓reduceDIte, ↓reduceIte,
        Bool.false_eq_true]
      rw [show v.toCallVal rName rDev = .init rName rDev (bytesOfString bundleDir) from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v [] = [] from rfl,
        hrun_ev]
      dsimp only
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜(2 ^ 30) - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
            (cliRunPhys nat34ProtocolOps nat34Hops) 0 ≤ pa' ∧
          130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
            (cliRunSlots nat34ProtocolOps nat34Hops) 0 ≤ sa' ∧
          rb_out.x0 = 0#64⌝ ∗
        (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
        refine Entails.trans ?_ (sepExists_intro _ 0)
        exact pure_sepConj_intro_left ⟨by decide, hr0, rfl⟩ Entails.rfl

end BugInjection.Proofs.Computational.Natural.Bug34

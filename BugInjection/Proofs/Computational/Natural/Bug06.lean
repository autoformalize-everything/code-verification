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
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.HandshakeInitiate0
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
import BugInjection.Proofs.Computational.NatTail.Bug06Initiate1
import BugInjection.Proofs.Computational.NatTail.Bug06Initiate2
import BugInjection.Proofs.Computational.NatTail.Bug06Carve

/-!
# Computational Disproof Carrier of `Natural/Bug06` (`natural-06-bundle-missing-kyber-sig-check`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`natural-06-bundle-missing-kyber-sig-check` (`process_prekey_bundle` omits verification of the
Kyber pre-key signature).

## Proof Structure
1. **Static ELF64 carving (`NatTail.Bug06Carve`):** carves `mutantCliElfBytes` against `bug06Pl`,
   discharging `CliNonProtocolLoaded`, clean `ProtocolFullLoadedCtx`, `Bug06InitCtx`, and
   `LibsignalCliStaticWritable`.
2. **Patched machine-code contract (`NatTail.Bug06Initiate{1,2}`):** proves
   `bug06_handshake_initiate_ok` (`handshakeInitiateSpec` on `bug06InitDom` / `bug06InitEval`),
   establishing that the mutant `initiate` omits the Kyber signature check and succeeds on any
   valid SPK signature + 1568-byte Kyber public key with terminating `SampleNTT`.
3. **Whole-process execution (`MutantStartup` + `MainRun` + `MainExec`):** drives
   `_start → __init_libc → .init_array → main → .fini_array → exit` on `nat06InitInp`
   (valid SPK signature, non-canonical `0x60^64` Kyber signature, `rho = 0^32` 3-block
   `SampleNTT` certificate), proving unconditional `cliRun elf nat06InitInp = some (.exited 0 [] fsBug)`.
4. **Pure separation (`NatTail.SharedInitCarrier`):** clean `pqInitModel` rejects the non-canonical
   Kyber signature (`exit 1`), so `nat06_expected_ne_exit0` and `binaryRefinementRefuted_of_init_ne`
   immediately refute `CliPqxdhBinaryCorrect`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Natural.Bug06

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
  RecordExtras djbKey encodeRecordUnderExtras initiateInput initiateKemCoins initiateState
  initiatorRecordExtras keyPairOf kyberKey modelPrims ofU8 pqxdhSpqrSession
  toU8 u8Vec vecU8
)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess bundleDir cliProcessInputs cliRun fsView
  partyAddress pqInitInputs pqInitModel pqxdhExpectedOutcome
  publicBundleOf realCrypto realPEParams realPqxdhPrims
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
  initKeyPairFromRaw32 initKemCoins initBuildSecrets initSpqrParams initBuildSessionState
  handshakeInitPhys handshakeInitSlots
)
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
  bundleAllValidRead_pqInitFor bundleDataOfFields dirValidRead_pqInputsFor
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
  ReachablePqxdhSessionFor pqInitInputsFRawFor pqInitInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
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
  natKB natKlrPub natMeA natMeB natSpkPriv natTInit realCrypto_x25519_ne_zero
)
open BugInjection.Proofs.Computational.NatTail.SharedInitCarrier (
  natXInit natBundleBInit natStA0 nat_stA0_in_domain natKlrPub_kyber_term
  nat06BadBundle nat06InitInp nat06_spkSig_verifies natBundleBInit_kpkSig_verifies
  nat_rootCreateChain_honest nat06_expected_ne_exit0
  binaryRefinementRefuted_of_init_ne
)
open BugInjection.Proofs.Computational.NatTail.Bug06Initiate1 (
  bug06InitDom bug06InitEval
)
open BugInjection.Proofs.Computational.NatTail.Bug06Initiate2 (
  bug06_handshake_initiate_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug06Carve (
  bug06FullPlacement bug06InitPlacement bug06LoadedCtx bug06Pl bug06TlsLayout bug06WritableInit
  bug06_carve_static bug06_cliStoresDirPut_ok bug06_edwardsTorsionFree_ok bug06_initCtx_ok
  bug06_nonProtocol_loaded_ok bug06_parse_ok bug06_protocolFull_loaded_ok
  bug06_ratchetPanicLoc_loaded_ok bug06_writable_ok
)

private theorem initKeyPairFromRaw32_eq_keyPairOf (raw32 : List (BitVec 8)) (h32 : raw32.length = 32) :
    initKeyPairFromRaw32 raw32 h32 = keyPairOf realCrypto ⟨raw32, h32⟩ := rfl

attribute [local irreducible] CryptoGames.RFC7748.x25519Ref
  CryptoGames.RFC7748.x25519PubFromSecretRef CryptoGames.MLKEM.kyber1024EncapsVec
  CryptoGames.SHA512.sha512CompressState CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec

private noncomputable def nat06ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := False
    spqrRecvTerminates := fun _ _ => False }

private noncomputable def nat06HrmStack : Nat :=
  hrmStackMax nat06ProtocolOps cliStoresSpqrOps

private noncomputable def nat06Hops : CliHrmModelOps :=
  { defaultHrmModelOps nat06ProtocolOps cliStoresSpqrOps nat06HrmStack with
    initDom := bug06InitDom realCrypto.F realPqxdhPrims.K nat06ProtocolOps cliStoresSpqrOps
    initEval := bug06InitEval realCrypto.F realPqxdhPrims.K nat06ProtocolOps cliStoresSpqrOps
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

private theorem nat06_init_run_ok :
    let fs0 := initFsState (cliProcessInputs nat06InitInp)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    ∃ st' : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState,
      cliRunDom nat06Hops fs0.entries (.init rName rDev (bytesOfString bundleDir)) {} [] natTInit.toList ∧
      cliRunEval nat06Hops fs0.entries (.init rName rDev (bytesOfString bundleDir)) {} [] natTInit.toList =
        .ok (st', []) ∧
      LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st' := by
  intro fs0 rName rDev
  let files := (publicBundleOf nat06BadBundle).files bundleDir
  let cmd : Cmd := .init (partyAddress .B) bundleDir
  let lName := bytesOfString (partyAddress .A).name
  let lDev := BitVec.ofNat 8 (partyAddress .A).device
  have hEqInp : pqInitInputsFRawFor realPEParams (partyAddress .A) (partyAddress .B) natStA0 files natTInit =
      nat06InitInp :=
    pqInitInputsFor_partyAddress realPEParams natStA0 nat06BadBundle natTInit
  have hpair := validAddressPair_partyAddress
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr nat_stA0_in_domain
  have hflat := bundleFilesFlat_publicBundle nat06BadBundle
  obtain ⟨hcap, hparse_b⟩ := publicBundleOf_withinCap_and_parse nat06BadBundle
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B)
    (st := natStA0) (cmd := cmd) (extra := files) (coins := natTInit.toList) (stdin := []) hpair (by simp [cmd]) hflat
  have hst_ev := storesEval_pqInputsFor hpair hdomFor (cmd := cmd) (extra := files)
    (coins := natTInit.toList) (stdin := []) (by simp [cmd]) hflat
  have hload_s := evalLoadSession_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomFor
    (cmd := cmd) (extra := files) (coins := natTInit.toList) (stdin := []) (by simp [cmd]) hflat
  have hb_all := bundleAllValidRead_pqInitFor (W := realPEParams) (aA := partyAddress .A)
    (aB := partyAddress .B) (st := natStA0) (peer := partyAddress .B) (extra := files)
    (coins := natTInit.toList) (stdin := []) hpair hflat
  have hrd := readBundleData?_eq_some_of_parse_publicBundleFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := natStA0) (peer := partyAddress .B)
    (extra := files) (coins := natTInit.toList) (stdin := []) hpair hflat hcap hparse_b rDev
  have hdeser : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt fs0.entries
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes []
        (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs := by
    intro bs hg hne
    dsimp only [fs0] at hg; rw [← hEqInp] at hg
    exact sessDeserBounded_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomFor
      (cmd := cmd) (extra := files) (coins := natTInit.toList) (stdin := []) (by simp [cmd]) hflat hg hne
  dsimp only [pqInitInputsFRawFor, LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty] at hEqInp
  have hfs_eq : fs0 = initFsState (cliProcessInputs (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor
      realPEParams (partyAddress .A) (partyAddress .B) natStA0 cmd files natTInit.toList [])) := by
    dsimp only [fs0]; rw [← hEqInp]; rfl
  dsimp only at hdvr hst_ev hload_s
  rw [← hfs_eq] at hdvr hst_ev hload_s
  dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty, natStA0,
    CryptoGames.Party.other] at hst_ev hload_s
  dsimp only [cmd] at hfs_eq
  rw [← hfs_eq] at hb_all hrd
  let bd := bundleDataOfFields nat06BadBundle rDev
  have hspk_ok : nat06ProtocolOps.sigVerify bd.identityKey.publicKey
      bd.signedPreKeyPublic.serialize bd.signedPreKeySig = true := by
    change cliProtocolOps.sigVerify ⟨nat06BadBundle.idPub⟩
      (PublicKey.serialize ⟨nat06BadBundle.spkPub⟩) nat06BadBundle.spkSig.toList = true
    rw [cliProtocolFullLawsFor_holds.sigVerify_eq natXInit ⟨nat06BadBundle.idPub⟩
      (PublicKey.serialize ⟨nat06BadBundle.spkPub⟩) nat06BadBundle.spkSig.toList
      (by simp [PublicKey.serialize])]
    exact nat06_spkSig_verifies
  have ht192 : natTInit.toList.length = 192 := natTInit.toList_length
  have h32_take : (natTInit.toList.take 32).length = 32 := by simp [List.length_take, ht192]
  have hbase_kp : initKeyPairFromRaw32 (coinsDraw natTInit.toList 32).1 (coinsDraw_fst_length natTInit.toList 32) =
      keyPairOf realCrypto ⟨natTInit.toList.take 32, h32_take⟩ := by
    rw [initKeyPairFromRaw32_eq_keyPairOf]
    apply congrArg (keyPairOf realCrypto); apply Subtype.ext
    exact coinsDraw_eq_take_of_le _ 32 (by omega)
  let idA := keyPairOf realCrypto natMeA.idPriv
  let baseKp := keyPairOf realCrypto ⟨natTInit.toList.take 32, h32_take⟩
  have hdh1 : ((x25519Ref idA.privateKey.bytes bd.signedPreKeyPublic.bytes).toList ==
      List.replicate 32 0#8) = false :=
    x25519Ref_ne_zero32 natMeA.idPriv natSpkPriv
  have hdh2 : ((x25519Ref baseKp.privateKey.bytes bd.identityKey.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false :=
    x25519Ref_ne_zero32 ⟨natTInit.toList.take 32, h32_take⟩ natMeB.idPriv
  have hdh3 : ((x25519Ref baseKp.privateKey.bytes bd.signedPreKeyPublic.bytes).toList ==
      List.replicate 32 0#8) = false :=
    x25519Ref_ne_zero32 ⟨natTInit.toList.take 32, h32_take⟩ natSpkPriv
  have h32_kc : (initKemCoins (natTInit.toList.drop 32)).length = 32 := by simp [initKemCoins]
  let kemOut := realPqxdhPrims.encaps natKlrPub (initiateKemCoins natTInit)
  have hkem_eq : nat06ProtocolOps.kyberEncaps bd.kyberPreKeyPublicRaw (initKemCoins (natTInit.toList.drop 32)) =
      (kemOut.1.toList, kemOut.2.toList) := by
    change cliProtocolOps.kyberEncaps natKlrPub.toList (initKemCoins (natTInit.toList.drop 32)) = _
    rw [cliProtocolFullLawsFor_holds.kyberEncaps_eq natKlrPub.toList _ natKlrPub.toList_length h32_kc,
        show (⟨natKlrPub.toList, natKlrPub.toList_length⟩ : List.Vector _ 1568) = natKlrPub from Subtype.ext rfl,
        show (⟨initKemCoins (natTInit.toList.drop 32), h32_kc⟩ : List.Vector _ 32) = initiateKemCoins natTInit from
          Subtype.ext (initKemCoins_eq_initiateKemCoins natTInit)]
  let dh1 := (x25519Ref idA.privateKey.bytes bd.signedPreKeyPublic.bytes).toList
  let dh2 := (x25519Ref baseKp.privateKey.bytes bd.identityKey.publicKey.bytes).toList
  let dh3 := (x25519Ref baseKp.privateKey.bytes bd.signedPreKeyPublic.bytes).toList
  let secrets := toU8 (initBuildSecrets dh1 dh2 dh3 none kemOut.2.toList)
  let dk := (modelPrims natXInit realPEParams).hkdfDerive96 secrets
  have hder_eq : ∀ s, nat06ProtocolOps.deriveKeys s =
      let dk' := (modelPrims natXInit realPEParams).hkdfDerive96 (toU8 s)
      (ofU8 dk'.rootKey, ⟨bytesToKey32 (ofU8 dk'.chainKey), 0#32⟩, ofU8 dk'.pqrKey) :=
    fun s => cliProtocolFullLawsFor_holds.deriveKeys_eq natXInit s
  obtain ⟨hrk32, _, hpqr32⟩ := hkdfDerive96_lengths secrets
  have h32_send : ((natTInit.toList.drop 160).take 32).length = 32 := by simp [List.length_drop, ht192]
  let sendRaw : List.Vector (BitVec 8) 32 := ⟨(natTInit.toList.drop 160).take 32, h32_send⟩
  have hsend_kp : initKeyPairFromRaw32 (coinsDraw ((natTInit.toList.drop 32).drop 128) 32).1
      (coinsDraw_fst_length ((natTInit.toList.drop 32).drop 128) 32) =
      KeyPair.generate realCrypto (bytesToKey32 sendRaw.toList) := by
    rw [initKeyPairFromRaw32_eq_keyPairOf]; unfold KeyPair.generate
    apply congrArg (keyPairOf realCrypto); apply Subtype.ext
    have hcd : (coinsDraw ((natTInit.toList.drop 32).drop 128) 32).1 = sendRaw.toList := by
      rw [List.drop_drop, coinsDraw_eq_take_of_le _ 32 (by simp [List.length_drop, ht192])]; rfl
    exact hcd.trans (keyToBytes32_bytesToKey32 h32_send).symm
  let sendKp := KeyPair.generate realCrypto (bytesToKey32 sendRaw.toList)
  have hcc_hon := nat_rootCreateChain_honest
    (bytesToKey32 (ofU8 dk.rootKey)) (CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 sendRaw.toList)) natSpkPriv
  rcases hcc_ex : rootCreateChain realCrypto (bytesToKey32 (ofU8 dk.rootKey))
      bd.signedPreKeyPublic sendKp.privateKey with _ | ⟨sendRk, sendCk⟩
  · change rootCreateChain realPEParams.C (bytesToKey32 (ofU8 dk.rootKey))
      (keyPairOf realPEParams.C natSpkPriv).publicKey
      (keyPairOf realPEParams.C (CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 sendRaw.toList))).privateKey = _ at hcc_ex
    rw [hcc_hon] at hcc_ex; cases hcc_ex
  have hcc_eval : nat06ProtocolOps.createChainEval (ofU8 dk.rootKey) bd.signedPreKeyPublic sendKp.privateKey =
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
  have hinit_ok : initiateState natXInit realPEParams .A natMeA natBundleBInit natTInit = some (x_out, g_out) := by
    have hsig2 : (modelPrims natXInit realPEParams).sigVerify (vecU8 natBundleBInit.idPub)
        (SignalPqxdh.encodeKEM (vecU8 natBundleBInit.kpkPub)) (vecU8 natBundleBInit.kpkSig) = true :=
      natBundleBInit_kpkSig_verifies
    have hkem_m : (modelPrims natXInit realPEParams).kemEncaps (vecU8 natBundleBInit.kpkPub)
        (vecU8 (initiateKemCoins natTInit)) = some (vecU8 kemOut.2, vecU8 kemOut.1) := by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, SignalPqxdh.kyberPkLen]
      simp only [show ((vecU8 natBundleBInit.kpkPub).length == 1568) = true by
        simp [vecU8, natBundleBInit.kpkPub.toList_length], ↓reduceIte, u8Vec_vecU8]; rfl
    have hx_idA : (modelPrims natXInit realPEParams).x25519
        (vecU8 (keyPairOf realCrypto natMeA.idPriv).privateKey.bytes)
        (vecU8 natBundleBInit.spkPub) = toU8 dh1 := by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [u8Vec_vecU8, u8Vec_vecU8, show realPEParams.C.X = x25519Ref from rfl,
        x25519Ref_clampScalar]; rfl
    have hx_b1 : (modelPrims natXInit realPEParams).x25519 (toU8 (natTInit.toList.take 32))
        (vecU8 natBundleBInit.idPub) = toU8 dh2 := by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, baseKp, keyPairOf]
      rw [u8Vec_toU8 _ 32 h32_take, u8Vec_vecU8]; rfl
    have hx_b2 : (modelPrims natXInit realPEParams).x25519 (toU8 (natTInit.toList.take 32))
        (vecU8 natBundleBInit.spkPub) = toU8 dh3 := by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, baseKp, keyPairOf]
      rw [u8Vec_toU8 _ 32 h32_take, u8Vec_vecU8]; rfl
    have hx_bpub : (modelPrims natXInit realPEParams).x25519Base (toU8 (natTInit.toList.take 32)) =
        vecU8 baseKp.publicKey.bytes := by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, baseKp, keyPairOf]
      rw [u8Vec_toU8 _ 32 h32_take]; rfl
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
        (toU8 (natTInit.toList.take 32)) x.2)
        (Option.map (fun x => (CryptoVerification.E2E.u32 x.1, vecU8 x.2)) natBundleBInit.opk) =
        none := rfl
    simp only [↓reduceIte, hsig1, hsig2, hkem_m, hx_idA, hx_b1, hx_b2, hx_bpub,
      hne_u8 dh1 hdh1, hne_u8 dh2 hdh2, hne_u8 dh3 hdh3, hopk_none, hsec_eq,
      show SignalPqxdh.dhOptNonZero none = true from rfl]
    unfold initializeInitiatorSession; dsimp only [bind, Except.bind, pure, Except.pure]
    have hcc_eq : rootCreateChain realCrypto
        (bytesToKey32 (ofU8 ((modelPrims natXInit realPEParams).hkdfDerive96 secrets).rootKey))
        ⟨natBundleBInit.spkPub⟩
        (KeyPair.generate realCrypto (bytesToKey32 ((natTInit.toList.drop 160).take 32))).privateKey =
        .ok (sendRk, sendCk) := hcc_ex
    rw [hcc_eq]; dsimp only [x_out, g_out, s_out, pqState]
    rw [u8Vec_vecU8, u8Vec_vecU8]; rfl
  have hR_out : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      natMeA x_out g_out :=
    ReachablePqxdhSessionFor.initiate natXInit .A natMeA natBundleBInit natTInit x_out g_out hinit_ok
  let newSd := initBuildSessionState ⟨idA.publicKey⟩ bd baseKp.publicKey sendKp
    (keyToBytes32 sendRk) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk pqState kemOut.1.toList natMeA.regId
  have hsd_eq : newSd = ProtoSessionData.ofSession (pqSessionOf x_out g_out) := rfl
  have hsenc : cliStoresSpqrOps.sessEnc [] (some newSd) = some (encodeRecordUnderExtras (fun _ => x_out) g_out) := by
    rw [hsd_eq]; exact cliProtocolFullLawsFor_holds.sessEnc_curr hR_out rfl
  have hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some newSd) := by
    rw [hsd_eq]
    exact cliProtocolFullLawsFor_holds.sessSerBounded_of_bounded [] _ (by decide) nofun
      (sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR_out rfl))
  have hrec_le : (encodeRecordUnderExtras (fun _ => x_out) g_out).length ≤
      Arm64.FS_SAFE_MAX_FILESIZE := by
    have := reachPqFor_encodeRecord_le_1209331_of_eq hR_out rfl
    unfold Arm64.FS_SAFE_MAX_FILESIZE; omega
  have hdom_init : bug06InitDom realCrypto.F realPqxdhPrims.K nat06ProtocolOps cliStoresSpqrOps
      fs0.entries rName rDev lName lDev [] [] [] bd natTInit.toList := by
    refine ⟨by decide, by decide, by simp [bd, bundleDataOfFields], by simp [bd, bundleDataOfFields], rfl,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, hdeser, hst_ev.2.2.2.1, hspk_ok,
      hload_s, rfl, Or.inr natKlrPub_kyber_term,
      ⟨idA.publicKey⟩, idA.privateKey, keyToBytes32 sendRk, sendCk, pqState, natMeA.regId,
      encodeRecordUnderExtras (fun _ => x_out) g_out, hst_ev.2.1, hst_ev.2.2.1, ?_⟩
    dsimp (config := { zetaDelta := false }) only
    simp only [hbase_kp, hkem_eq, hder_eq, hsend_kp]
    exact ⟨hdh1, hdh2, hdh3, hcc_eval, hspqr, hser_bnd, hsenc⟩
  have hev_init : bug06InitEval realCrypto.F realPqxdhPrims.K nat06ProtocolOps cliStoresSpqrOps
      fs0.entries rName rDev lName lDev [] [] [] bd natTInit.toList =
      .ok ([], [(rName, bd.identityKey.publicKey.serialize)],
        [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x_out) g_out)]) := by
    unfold bug06InitEval
    rw [hst_ev.2.2.2.1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hspk_ok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hload_s]; dsimp only [natStA0]
    rw [hst_ev.2.1, hbase_kp]
    dsimp (config := { zetaDelta := false }) only
    rw [show keyPairOf realPEParams.C natMeA.idPriv = idA from rfl,
        show keyPairOf realCrypto ⟨natTInit.toList.take 32, h32_take⟩ = baseKp from rfl,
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
        show KeyPair.generate realCrypto (bytesToKey32 sendRaw.toList) = sendKp from rfl,
        hcc_eval]
    dsimp (config := { zetaDelta := false }) only
    rw [hspqr]
    dsimp (config := { zetaDelta := false }) only
    rw [hst_ev.2.2.1]
    dsimp (config := { zetaDelta := false }) only [Option.map]
    rw [show nat06ProtocolOps.promotePrev [] none = [] from rfl,
        show (pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)) = pqState from rfl,
        show initBuildSessionState ⟨idA.publicKey⟩ bd baseKp.publicKey sendKp
          (keyToBytes32 sendRk) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk pqState
          kemOut.1.toList natMeA.regId = newSd from rfl,
        hsenc]
    rfl
  let st' : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
    { identityPeers := [(rName, bd.identityKey.publicKey.serialize)],
      sessions := [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x_out) g_out)] }
  refine ⟨st', ?_, ?_, ?_⟩
  · unfold cliRunDom; dsimp only [nat06Hops]
    rw [hst_ev.1, hrd]
    exact ⟨hdvr.1 [] nofun, hb_all, fun _ hbd => Option.some.inj hbd ▸ hdom_init⟩
  · unfold cliRunEval; dsimp only [nat06Hops]
    rw [hst_ev.1, hrd]; dsimp only
    rw [hev_init]
  · rw [hfs_eq]
    exact (commit_peer_session_fsView_for (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B)
      (st := natStA0) (cmd := cmd) (extra := files) (coins := natTInit.toList) (stdin := [])
      hpair (by simp [cmd]) hflat ⟨⟨nat06BadBundle.idPub⟩⟩ x_out g_out hrec_le).1

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhBinaryCorrect`
(`BinaryRefinementRefuted`) on `Natural/Bug06`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug06_parse_ok
  let cmd : Cmd := .init (partyAddress .B) bundleDir
  let files := (publicBundleOf nat06BadBundle).files bundleDir
  let fs0 := initFsState (cliProcessInputs nat06InitInp)
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  obtain ⟨st', hrun_dom, hrun_ev, hcom_valid⟩ := nat06_init_run_ok
  let oBug : Outcome := .exited 0 [] (fsView { fs0 with entries := commitStoresEntries fs0.entries st' })
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inl rfl)
  have hEqInp : pqInitInputsFRawFor realPEParams (partyAddress .A) (partyAddress .B) natStA0 files natTInit =
      nat06InitInp :=
    pqInitInputsFor_partyAddress realPEParams natStA0 nat06BadBundle natTInit
  have hflat := bundleFilesFlat_publicBundle nat06BadBundle
  have hargv_eq : nat06InitInp.argv = cmd.argv := rfl
  have hascii_inp : ∀ a ∈ nat06InitInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [hargv_eq]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack nat06InitInp.argv := by
    rw [hargv_eq]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr nat_stA0_in_domain
  have hdirs : ∀ d ∈ nat06InitInp.dirs, CryptoVerification.SignalSession.LoadablePath d := by
    rw [← hEqInp]
    exact pqInputs_dirs_loadable realPEParams natStA0 cmd files natTInit.toList [] (by simp [cmd])
  have hfiles : ∀ f ∈ nat06InitInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    rw [← hEqInp]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (publicBundle_files_loadable nat06BadBundle)
      (by rw [natTInit.toList_length]; decide) []
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file natTInit.toList) := by
    dsimp only [fs0]; rw [← hEqInp]
    exact pqInputsFor_coins_entry realPEParams hpair natStA0 cmd (extra := files)
      (by intro f hf; exact hflat f hf) natTInit.toList []
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .init (partyAddress .B).text bundleDir
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let hplStart := cliStartupPlacement_of_full bug06FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug06FullPlacement
  let hplMut : MutantCliStartupPlacement bug06Pl 0x241a80#64 :=
    { startup := bug06FullPlacement.startup, mallocng := bug06FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := bug06FullPlacement.entry_eq,
      entry_ge_mmap_min := bug06FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := bug06FullPlacement.reg_frame_zero,
      cxa_fin_zero := bug06FullPlacement.cxa_fin_zero,
      dereg_frame_zero := bug06FullPlacement.dereg_frame_zero,
      init_arr0 := bug06FullPlacement.init_arr0, init_arr1 := bug06FullPlacement.init_arr1,
      init_arr2 := bug06FullPlacement.init_arr2, fini_arr0 := bug06FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug06FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug06FullPlacement.wire
  have hfmt_load : bug06LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug06Pl :=
    nonProtocol_to_cliRuntimeFmt bug06_nonProtocol_loaded_ok
  have hprotSub := protocolCoreSubCtxs_of_full bug06_protocolFull_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := nat06InitInp) (o := oBug)
    (finalOut := []) (finalEntries := commitStoresEntries fs0.entries st')
    hplMut bug06TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => bug06_carve_static hparse hl)
    (nonProtocol_to_core bug06_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll bug06_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    bug06_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_init_ne hparse natStA0 nat_stA0_in_domain rfl
      nat06BadBundle natTInit hrun_res.2 (nat06_expected_ne_exit0 _)
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (bug06Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp nat06InitInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug06LoadedCtx ∗ emp) s0.sp nat06InitInp
      0x200040#64 0x241a80#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug06Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv bug06Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ bug06LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        bug06Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug06_nonProtocol_loaded_ok
    have hprot : mainCtx ⊢ LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.ProtocolFullLoadedCtx bug06Pl :=
      Entails.trans hload_proj bug06_protocolFull_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug06Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug06Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
        onExit bug06Pl mainCtx m realCrypto.F realPqxdhPrims.K nat06ProtocolOps
        (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_nonProtocol (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := False) (spqrRecvTerm := fun _ _ => False)
        hplStart hplFmt hrt hwire {} {} bug06TlsLayout rfl bug06_nonProtocol_loaded_ok
        hprotSub
        (protocolFullLoadedCtx_to_codecsCore bug06_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_session bug06_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_pqxdhCanon bug06_protocolFull_loaded_ok)
        bug06_edwardsTorsionFree_ok
        (protocolFullLoadedCtx_to_ratchetPqxdh bug06_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_setSessionState bug06_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_findRecvChain bug06_protocolFull_loaded_ok)
        bug06_ratchetPanicLoc_loaded_ok
        hfmt_load
        (fun h => False.elim h) (fun h => False.elim h)
        (fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug06FullPlacement hrt
            nat06InitInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
            (by decide) (by decide) pP aP sP dqP dqK u aK pa sa)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug06FullPlacement hrt
            nat06InitInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hterm, _, _⟩ =>
                pure_intro hterm))
        (fun h => False.elim h)
    have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
      (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
    have hprost := protocolProstPrimitives_ok m bug06FullPlacement.protocolFull.core
      (protocolFullLoadedCtx_to_codecsCoreNoTryFrom hprot) (protocolFullLoadedCtx_to_allocDrop hprot)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        bug06_nonProtocol_loaded_ok hprotSub.core)
    let ext : CliExternalSubsystemDeps onExit bug06Pl mainCtx m realCrypto.F realPqxdhPrims.K
        nat06ProtocolOps cliStoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          bug06_nonProtocol_loaded_ok hprotSub.core
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_nonProtocol bug06FullPlacement hrt nat06InitInp Q0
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
                bug06FullPlacement.protocolFull.core hrt
                (protocolFullLoadedCtx_to_core hprot) (protocolFullLoadedCtx_to_crypto hprot)
                (protocolFullLoadedCtx_to_codecs hprot) (nonProtocol_to_runtime hnp) hm_ctx
                (cli_sha256_compress_of_nonProtocol bug06FullPlacement nat06InitInp Q0 s0.sp γ hnp hm_ctx)
                (cli_memcpy_uninit_of_nonProtocol bug06FullPlacement hnp)
                (cli_memset_uninit_of_nonProtocol bug06FullPlacement hnp))
              (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
                dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_nonProtocol bug06FullPlacement hrt
          nat06InitInp Q0 s0.sp γ lseFlag hnp
          (fun _ => protocolFullLoadedCtx_to_crypto hprot)
          (fun _ => protocolFullLoadedCtx_to_ratchetPqxdh hprot) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol bug06FullPlacement bug06TlsLayout nat06InitInp Q0
            s0.sp γ lseFlag featWord (Entails.trans (sepConj_elim_left _ _)
              bug06_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug06_nonProtocol_loaded_ok hprotSub.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug06_nonProtocol_loaded_ok hprotSub.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug06_nonProtocol_loaded_ok hprotSub.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt bug06_nonProtocol_loaded_ok hfmt_load hprotSub.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart hprotSub.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire bug06_nonProtocol_loaded_ok hprotSub.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt bug06_nonProtocol_loaded_ok hprotSub.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug06_nonProtocol_loaded_ok hprotSub
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug06_nonProtocol_loaded_ok hprotSub
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug06_nonProtocol_loaded_ok hprotSub
          (protocolFullLoadedCtx_to_sessionSerialize bug06_protocolFull_loaded_ok)
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug06_nonProtocol_loaded_ok hprotSub
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hterm _ _ =>
          False.elim hterm }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll bug06FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj bug06_cliStoresDirPut_ok) hm_ctx
      bug06FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    obtain ⟨hstk_init, _, _⟩ := hrmStack_bounds m nat06ProtocolOps cliStoresSpqrOps
    have hinit_ctx : BugInjection.Proofs.Computational.NatTail.Bug06Initiate1.Bug06InitCtx bug06Pl mainCtx :=
      { initiate := Entails.trans hload_proj bug06_initCtx_ok.initiate
        memcpy := Entails.trans hload_proj bug06_initCtx_ok.memcpy
        coins := Entails.trans hload_proj bug06_initCtx_ok.coins
        storesVt := Entails.trans hload_proj bug06_initCtx_ok.storesVt
        cst8Off48 := Entails.trans hload_proj bug06_initCtx_ok.cst8Off48
        dropSs := Entails.trans hload_proj bug06_initCtx_ok.dropSs
        dropChain := Entails.trans hload_proj bug06_initCtx_ok.dropChain }
    have hrm : CliHrmContracts onExit bug06Pl mainCtx m nat06Hops (CliAbortRunEnv abortTidEnv) :=
      { initiate_ok := fun sr rp lp sp ip bp np dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 b tp pa sa =>
          bug06_handshake_initiate_ok m realCrypto.F realPqxdhPrims.K nat06ProtocolOps cliStoresSpqrOps
            nat06Hops (CliAbortRunEnv abortTidEnv) sr rp lp sp ip bp np dr dl db df dt dsp ent
            rn rd ln ld c1 c2 c3 b tp pa sa bug06InitPlacement hinit_ctx hm_ctx ext.protocol hs
            rfl rfl (Nat.le_refl _) (Nat.le_refl _) hstk_init
        decrypt_prekey_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat06Hops] at h; simp only [and_false, false_and] at h)
        encrypt_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat06Hops] at h; simp only [and_false, false_and] at h)
        decrypt_signal_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat06Hops] at h; simp only [and_false, false_and] at h) }
    have hmain_deps : MainCalleeDeps onExit bug06Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom nat06Hops))
        (cliRunEval nat06Hops) (cliRunPhys nat06ProtocolOps nat06Hops)
        (cliRunSlots nat06ProtocolOps nat06Hops) (cliRunStack m nat06ProtocolOps nat06Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m nat06ProtocolOps nat06Hops ext.protocol
            hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 nat06InitInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom nat06Hops) (cliRunEval nat06Hops)
        (cliRunPhys nat06ProtocolOps nat06Hops) (cliRunSlots nat06ProtocolOps nat06Hops)
        (cliRunStack m nat06ProtocolOps nat06Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some natTInit.toList) [] [] (2 ^ 30) 130800,
      false, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some natTInit.toList) [] []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + nat06ProtocolOps.callStack + nat06HrmStack ≤ 6283264 := cli_stack_main_le
      have hhs : nat06Hops.hrmStack = nat06HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length nat06InitInp, hargv_eq]; rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd nat06InitInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr hargv_eq k
            (transparentArgvPairs_cliInputs0_length nat06InitInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le nat06ProtocolOps cliStoresSpqrOps nat06HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le 0
      have hsa_ok := mainValidSlots_default_le nat06ProtocolOps cliStoresSpqrOps nat06HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le 0
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          natTInit.toList.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < 0) →
          cliRunDom nat06Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v []) natTInit.toList ∧
          (∀ st'' out, cliRunEval nat06Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v []) natTInit.toList = .ok (st'', out) →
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
             if natTInit.toList.length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < 0) ∧
                (cliRunEval nat06Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v []) natTInit.toList).isPanic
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
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug06Pl 1#64 0 ∗
          AtomSep.stdinStream [] ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug06Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug06Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug06Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug06Pl 1#64 0 ∗
            AtomSep.stdinStream [] ∗ CliHwStorageInv bug06Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : natTInit.toList.length ≤ FILE_CAP := by rw [natTInit.toList_length]; decide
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
            (cliRunPhys nat06ProtocolOps nat06Hops) 0 ≤ pa' ∧
          130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
            (cliRunSlots nat06ProtocolOps nat06Hops) 0 ≤ sa' ∧
          rb_out.x0 = 0#64⌝ ∗
        (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
        refine Entails.trans ?_ (sepExists_intro _ 0)
        exact pure_sepConj_intro_left ⟨by decide, hr0, rfl⟩ Entails.rfl

end BugInjection.Proofs.Computational.Natural.Bug06

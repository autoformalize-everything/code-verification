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
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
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
import BugInjection.Proofs.Computational.NatTail.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.NatTail.Bug35Witness
import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1
import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey3
import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey4
import BugInjection.Proofs.Computational.NatTail.Bug35Carve

/-!
# Computational Disproof Carrier of `Natural/Bug35` (`natural-35-prekey-existing-session-skips-trust-check`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) on the stock-linked
AArch64 `libsignal-cli` mutant ELF for `natural-35-prekey-existing-session-skips-trust-check`
(`process_prekey_impl` moves `is_trusted_identity` after the matching existing-session fast path).

## Proof Structure
1. **Static ELF64 carving (`NatTail.Bug35Carve`):** carves `mutantCliElfBytes` against `bug35Pl`,
   discharging `CliNonProtocolLoaded`, clean `ProtocolFullLoadedCtx`, `Bug35DecPrekeyCtx`, and
   `LibsignalCliStaticWritable`.
2. **Zero-excuse SPQR receive (`NatTail.SpqrRecvNoDecaps`):** discharges pooled `.gib2` `spqr::recv`
   on `SpqrRecvNoDecapsDom` (`initPbA` state + `[1, 1, 0, 0]` message) with zero `SampleNttExcuseCtx`
   and zero `mlkem768_decapsulate`.
3. **Patched machine-code contract (`NatTail.Bug35DecryptPrekey{SubAtoms,1,2,3,4}`):** proves
   `bug35_handshake_decrypt_prekey_ok` (`handshakeDecryptPrekeySpec` on `bug35DecPrekeyDom` /
   `bug35DecPrekeyEval`, `CliHrmLoadedCtx`-free), establishing that the mutant existing-session
   fast path decrypts without consulting `is_trusted_identity`.
4. **Whole-process execution & separation (`MutantStartup` + `MainExec` + `NatTail.Bug35Witness`):**
   drives `_start → __init_libc → .init_array → main → .fini_array → exit` on `nat35RecvInp`
   (untrusted stored peer identity + matching PreKey message), proving unconditional
   `cliRun elf nat35RecvInp = some (.exited 0 nat35Plaintext fsBug)`, which refutes
   `CliPqxdhBinaryCorrect` via `nat35_expected_ne_exit0`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Natural.Bug35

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
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  IdentityKey SessionState SignalMessage currentVersion
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Chain pbToPqRatchetState spqrDeps spqrHkdfWith
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (
  RecordExtras djbKey encodeRecordUnderExtras initiateState keyPairOf kyberKey
  pqxdhSpqrSession wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs cliRun fsView
  partyAddress pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims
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
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  StoresState addressTextBytes parseCliAddress CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps CliHrmContracts cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SessionTargetReady)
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
  cliAbortTidEnv_to_runEnv CliMainStartupCtx CliMainSpatialPre
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2 cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
  sessionDataBounded_of_parts sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for evalLoadSession_pqInputsFor ext_dirValidRead_nil
  pksmParse_canonical_bytes reachPqFor_of_tryDecrypt sessMatchesPm_iff_pqSessionMatches
  storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  defaultHrmModelOps evalTryDecrypt_eq_tryDecryptFromRecord_for
  mainValidPhys_default_le mainValidSlots_default_le
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable
  pqInputsFor_coins_entry sessDeserBounded_pqInputsFor sessionTargetReady_of_reachPqFor
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ReachablePqxdhSessionFor pqInputsFor pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff pqxdhSessionParamsFor_partyAddress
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
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  initPbA natBundleB natGA natMeA natXA nat_init_spec nat_spqrDecodeState_initA
)
open BugInjection.Proofs.Computational.NatTail.SpqrRecvNoDecaps (
  SpqrRecvNoDecapsDom cli_spqr_recv_noDecaps_of_nonProtocol
)
open BugInjection.Proofs.Computational.NatTail.Bug35Witness (
  binaryRefinementRefuted_of_recv_prekey_ne nat35InnerSm nat35InnerSm_ciphertext_len
  nat35InnerSm_pqRatchet nat35InnerSm_serialized nat35InnerSm_version
  nat35MsgBytes nat35MsgBytes_len nat35Pksm nat35Plaintext nat35PqMsg nat35RecvInp nat35StA
  nat35_expected_ne_exit0 nat35_pksm_bounds nat35_session_matches nat35_stA_in_domain
  nat35_tryDecryptFromRecord_prekey_ok nat35_tryFrom_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1 (
  bug35DecPrekeyDom bug35DecPrekeyEval bug35DecPrekeyEval_eq_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey3 (
  bug35SmallPool_of_mkMallocngIface bug35SmallPool_withFrame
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey4 (
  bug35_handshake_decrypt_prekey_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug35Carve (
  bug35DecPrekeyPlacement bug35FullPlacement bug35LoadedCtx bug35Pl bug35TlsLayout
  bug35WritableInit bug35_carve_static bug35_cliStoresDirPut_ok bug35_decPrekeyCtx_ok
  bug35_edwardsTorsionFree_ok bug35_nonProtocol_loaded_ok bug35_parse_ok
  bug35_protocolFull_loaded_ok bug35_ratchetPanicLoc_loaded_ok bug35_writable_ok
)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

private noncomputable def nat35ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := True
    spqrRecvTerminates := SpqrRecvNoDecapsDom }

private noncomputable def nat35HrmStack : Nat :=
  hrmStackMax nat35ProtocolOps cliStoresSpqrOps

private noncomputable def nat35Hops : CliHrmModelOps :=
  { defaultHrmModelOps nat35ProtocolOps cliStoresSpqrOps nat35HrmStack with
    initDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decPrekeyDom := bug35DecPrekeyDom realCrypto.F realPqxdhPrims.K nat35ProtocolOps cliStoresSpqrOps
    decPrekeyEval := bug35DecPrekeyEval realCrypto.F realPqxdhPrims.K nat35ProtocolOps cliStoresSpqrOps
    encDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decSignalDom := fun _ _ _ _ _ _ _ _ _ _ => False }

private theorem ratchetEvalDhRatchetStep_congr {pops₁ pops₂ : CliProtocolModelOps}
    (hcc : pops₁.createChainEval = pops₂.createChainEval)
    (hev : pops₁.dhRatchetEvict = pops₂.dhRatchetEvict)
    (rs : CryptoGames.LibsignalSession.RatchetState) (pk : CryptoGames.LibsignalSession.PublicKey)
    (tape : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep pops₁ rs pk tape =
    LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep pops₂ rs pk tape := by
  unfold LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep
  rw [hcc, hev]

private theorem evalDhRatchetStep_congr {pops₁ pops₂ : CliProtocolModelOps}
    (hcc : pops₁.createChainEval = pops₂.createChainEval)
    (hev : pops₁.dhRatchetEvict = pops₂.dhRatchetEvict)
    (rs : CryptoGames.LibsignalSession.RatchetState) (pk : CryptoGames.LibsignalSession.PublicKey)
    (tape : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep pops₁ rs pk tape =
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep pops₂ rs pk tape := by
  unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep
  rw [hcc, hev]

private theorem evalTryDecryptWithState_congr (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) {pops₁ pops₂ : CliProtocolModelOps}
    (htr : pops₁.trExtract = pops₂.trExtract)
    (hcc : pops₁.createChainEval = pops₂.createChainEval)
    (hev : pops₁.dhRatchetEvict = pops₂.dhRatchetEvict)
    (hcm : pops₁.consumeMkEval = pops₂.consumeMkEval)
    (hvm : pops₁.verifyMacEval = pops₂.verifyMacEval)
    (hsa : pops₁.trSessionAfter = pops₂.trSessionAfter)
    (hcs : pops₁.commitSpqrState = pops₂.commitSpqrState)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (msgType : CryptoGames.LibsignalSession.MessageType)
    (sName : List (BitVec 8)) (sDev : BitVec 32) (rName : List (BitVec 8)) (rDev : BitVec 32)
    (tape : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      F K pops₁ sd sm msgType sName sDev rName rDev tape =
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      F K pops₂ sd sm msgType sName sDev rName rDev tape := by
  unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
  have hdh : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep pops₁ =
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep pops₂ :=
    funext fun rs => funext fun pk => funext fun tp => evalDhRatchetStep_congr hcc hev rs pk tp
  rw [htr, hcm, hvm, hsa, hcs, hdh]

private theorem evalTryDecryptWithState_nat35_eq (sd : ProtoSessionData) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 32) (lName : List (BitVec 8)) (lDev : BitVec 32)
    (tape : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K nat35ProtocolOps sd sm .preKey rName rDev lName lDev tape =
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K cliProtocolOps sd sm .preKey rName rDev lName lDev tape :=
  evalTryDecryptWithState_congr realCrypto.F realPqxdhPrims.K rfl rfl rfl rfl rfl rfl rfl
    sd sm .preKey rName rDev lName lDev tape

private theorem list_getElem_congr {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : Nat)
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

/-- On `SpqrRecvNoDecapsDom`, `spqr::recv` never panics (discharges `spqr_recv_panic`). -/
private theorem nat35_spqrNoDecaps_noPanic {stBs msgBs : List (BitVec 8)}
    (hdom : SpqrRecvNoDecapsDom stBs msgBs) :
    (CryptoVerification.LibsignalSpqrV1.recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic = false := by
  obtain ⟨ak, rk, mk, _, _, _, hne, hdec, rfl⟩ := hdom
  have hdec' : CryptoVerification.LibsignalSpqrV1.Proto.decodeState stBs =
      .ok (pbToPqRatchetState (initPbA ak rk mk)) := by
    dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState] at hdec
    rw [hne] at hdec; simp only [Bool.false_eq_true, ↓reduceIte] at hdec
    dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.decodeState]
    cases hd : CryptoVerification.LibsignalSpqrV1.PqRatchetState.decode stBs with
    | ok st => rw [hd] at hdec; exact congrArg Except.ok (Except.ok.inj hdec)
    | error e => rw [hd] at hdec; cases hdec
  have hds : CryptoVerification.LibsignalSpqrV1.decodeState
      (spqrDeps realCrypto.F realPqxdhPrims.K) stBs = .ok (initPbA ak rk mk) := by
    unfold CryptoVerification.LibsignalSpqrV1.decodeState
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, spqrDeps, hdec',
      CryptoVerification.LibsignalSpqrV1.pqRatchetStateToPb,
      pbToPqRatchetState, initPbA, Option.map]
  unfold CryptoVerification.LibsignalSpqrV1.recv
  have hpre : CryptoVerification.LibsignalSpqrV1.msgPreamble [1#8, 1#8, 0#8, 0#8] =
      .ok { version := 1#8, epoch := 1#64, index := 0#32, remaining := [0#8] } := rfl
  rw [hpre]
  dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [hds]
  simp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult,
    CryptoVerification.LibsignalSpqrV1.stateVersion, initPbA,
    CryptoVerification.LibsignalSpqrV1.Version.toU8,
    CryptoVerification.LibsignalSpqrV1.spqrDeps,
    CryptoVerification.LibsignalSpqrV1.Message.deserialize,
    CryptoVerification.LibsignalSpqrV1.MessageType.tryFromU8,
    CryptoVerification.LibsignalSpqrV1.States.from_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch,
    CryptoVerification.LibsignalSpqrV1.States.recv,
    CryptoVerification.LibsignalSpqrV1.chainFrom,
    CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation,
    CryptoVerification.LibsignalSpqrV1.Direction.fromI32?,
    Chain.new, Chain.recvKey, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Functor.map, Except.map,
    show (1#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8 ↔ False by decide,
    show ¬ ((1#8 : BitVec 8) > 1#8) by decide,
    show ((1#8 : BitVec 8) != 1#8) = false from rfl,
    show ((1#8 : BitVec 8) == 0#8) = false from rfl,
    show ((1#8 : BitVec 8) == 1#8) = true from rfl,
    show ((1#64 : BitVec 64) == 0#64) = false from rfl,
    show ((1#64 : BitVec 64) - 1#64 == 0#64) = true from rfl,
    show ((0#32 : BitVec 32) == 0#32) = true from rfl,
    show ((0#8 : BitVec 8) == 0#8) = true from rfl,
    Bool.false_and, Bool.false_eq_true, Bool.and_self, ↓reduceIte,
    List.isEmpty_nil]
  rfl

/-- Fresh `.a2b` SPQR state + `nat35PqMsg` satisfies `SpqrRecvNoDecapsDom`. -/
private theorem nat35_spqrInitA_in_noDecapsDom (pqr0 : BitVec 256) :
    SpqrRecvNoDecapsDom ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat35PqMsg := by
  have hdec := nat_spqrDecodeState_initA pqr0
  dsimp only at hdec
  set ak := keyToBytes32 pqr0
  set auth0 := Authenticator.new realCrypto.F ak 1#64
  have hak : ak.length = 32 := rfl
  have hrk : auth0.rootKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
  have hmk : auth0.macKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
  have hne : ((pqxdhSpqrSession realPEParams).init .a2b pqr0).isEmpty = false := by
    cases hst : (pqxdhSpqrSession realPEParams).init .a2b pqr0 with
    | nil =>
      rw [hst] at hdec
      have hnil : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState [] = .ok default := rfl
      rw [hnil] at hdec
      have hvn := congrArg (fun r => match r with
        | .ok s => s.versionNegotiation.isSome | .error _ => false) hdec
      dsimp only [pbToPqRatchetState, initPbA] at hvn
      cases hvn
    | cons _ _ => rfl
  exact ⟨ak, auth0.rootKey, auth0.macKey, hak, hrk, hmk, hne, hdec, rfl⟩

private theorem initiateState_extras_nonempty
    {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives} {W : CryptoVerification.E2E.PEParams}
    {P : CryptoGames.Party} {me : CryptoVerification.E2E.LocalIdentity}
    {b : CryptoVerification.E2E.PreKeyBundleFields}
    {t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen}
    {x : RecordExtras} {g : CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes}
    (hinit : initiateState X W P me b t = some (x, g)) :
    x.aliceBaseKey ≠ [] ∧
    ∃ k : CryptoGames.LibsignalSessionApi.PendingKyberPreKey,
      x.kyber = some k ∧ k.ciphertext ≠ [] := by
  unfold initiateState at hinit
  cases hk : SignalPqxdh.Model.initiateKeys (CryptoVerification.E2E.modelPrims X W)
      (CryptoVerification.E2E.initiateInput W me b t) with
  | none => rw [hk] at hinit; cases hinit
  | some p =>
    rcases p with ⟨dk, hdr⟩
    rw [hk] at hinit; dsimp only at hinit
    cases hi : CryptoGames.LibsignalSession.initializeInitiatorSession W.C (pqxdhSpqrSession W)
        ⟨(keyPairOf W.C me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
        (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32)) with
    | error _ => rw [hi] at hinit; cases hinit
    | ok st =>
      rw [hi] at hinit; dsimp only at hinit
      injection hinit with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, _⟩
      dsimp only [CryptoVerification.E2E.initiatorRecordExtras]
      exact ⟨by simp [CryptoGames.LibsignalSession.PublicKey.serialize],
        ⟨b.kpkId, kyberKey (CryptoVerification.E2E.u8Vec 1568 hdr.kemCt)⟩, rfl, by simp [kyberKey]⟩

/-- `natXA` (from `initiateState`) has non-empty `aliceBaseKey` and populated `kyber`. -/
private theorem natXA_fields_nonempty :
    natXA.aliceBaseKey ≠ [] ∧
    ∃ k : CryptoGames.LibsignalSessionApi.PendingKyberPreKey,
      natXA.kyber = some k ∧ k.ciphertext ≠ [] := by
  obtain ⟨_, _, _, _, hinit, _, _, _⟩ := nat_init_spec
  exact initiateState_extras_nonempty hinit

private theorem cliRunEval_recv_prekey {hops : CliHrmModelOps}
    {entries : FsPath → Option FsEntry} {rName lName body : List (BitVec 8)}
    {rDev lDev : BitVec 8} {tape : List (BitVec 8)} {pm : PreKeySignalMessage}
    {pt : List (BitVec 8)}
    {cIdOwn cIdPeers cKpkOt cKpkLr cOpk cSess : LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges}
    (hown : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? entries [] =
      some (lName, lDev))
    (hpm : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse body = some pm)
    (hdec : hops.decPrekeyEval entries pm rName rDev lName lDev [] [] [] [] [] [] [] tape =
      .ok (pt, cIdOwn, cIdPeers, cKpkOt, cKpkLr, cOpk, cSess)) :
    cliRunEval hops entries (.recv rName rDev) {} (3#8 :: body) tape =
      .ok ({ identityOwn := cIdOwn, identityPeers := cIdPeers, kyberOneTime := cKpkOt,
             kyberLastResort := cKpkLr, oneTime := cOpk, sessions := cSess }, pt) := by
  unfold cliRunEval; rw [hown]; simp [hpm, hdec]

/-- Pure `cliRunDom`/`cliRunEval`/`CommitStoresValid` proof for `nat35RecvInp` under `nat35Hops`. -/
private theorem nat35_recv_run_ok :
    let fs0 := initFsState (cliProcessInputs nat35RecvInp)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    ∃ st' : StoresState,
      cliRunDom nat35Hops fs0.entries (.recv rName rDev) {}
        (wirePrekey :: nat35Pksm.bytes) (keyToBytes32 0#256) ∧
      cliRunEval nat35Hops fs0.entries (.recv rName rDev) {}
        (wirePrekey :: nat35Pksm.bytes) (keyToBytes32 0#256) = .ok (st', nat35Plaintext) ∧
      LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st' := by
  intro fs0 rName rDev
  let lName := bytesOfString (partyAddress .A).name
  let lDev := BitVec.ofNat 8 (partyAddress .A).device
  let cmd : Cmd := .recv (partyAddress .B)
  have hpair := validAddressPair_partyAddress
  have hvA := validCliAddress_of_pair hpair .A
  have hvB := validCliAddress_of_pair hpair .B
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr nat35_stA_in_domain
  obtain ⟨⟨g₀, hR, hg₀_p, hg₀_s⟩, _⟩ := hdomFor.1 natXA natGA rfl
  have hEqInp : pqRecvInputsFor realPEParams
      (partyAddress .A) (partyAddress .B) nat35StA (wirePrekey :: nat35Pksm.bytes) 0#256 =
      nat35RecvInp :=
    pqRecvInputsFor_partyAddress realPEParams nat35StA (wirePrekey :: nat35Pksm.bytes) 0#256
  have hfs_eq : fs0 = initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B)
        nat35StA cmd [] (keyToBytes32 0#256) (wirePrekey :: nat35Pksm.bytes))) := by
    dsimp only [fs0]; rw [← hEqInp]; rfl
  have hst_ev := storesEval_pqInputsFor hpair hdomFor (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: nat35Pksm.bytes)
    (by simp [cmd]) (by intro _ h; cases h)
  have hdvr := dirValidRead_pqInputsFor hpair (W := realPEParams) (st := nat35StA)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
    (stdin := wirePrekey :: nat35Pksm.bytes) (by simp [cmd]) (by intro _ h; cases h)
  have hload_s := evalLoadSession_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomFor
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
    (stdin := wirePrekey :: nat35Pksm.bytes) (by simp [cmd]) (by intro _ h; cases h)
  dsimp only at hst_ev hdvr hload_s
  rw [← hfs_eq] at hst_ev hdvr hload_s
  dsimp only [nat35StA, Option.map] at hload_s
  let sd : ProtoSessionData := ProtoSessionData.ofSession (pqSessionOf natXA natGA)
  have hdeser : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt fs0.entries
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes []
        (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs := fun bs hget hne => by
    rw [hfs_eq] at hget
    exact sessDeserBounded_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomFor
      (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
      (stdin := wirePrekey :: nat35Pksm.bytes) (by simp [cmd]) (by intro _ h; cases h) hget hne
  have hin_lt : nat35Pksm.inner.length < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2048) nat35_pksm_bounds.1) (by decide)
  obtain ⟨pm, hparse_pm, hpk_toE, hpm_msg, hpm_ser, hpm_ver, _, _, _, _, hpm_bk, hpm_ik⟩ :=
    (pksmParse_canonical_bytes nat35Pksm hin_lt).2 nat35InnerSm nat35_tryFrom_ok
  obtain ⟨pA, ck0, pqr0, ephA, _, hpartyA, _, hsessA⟩ := nat_init_spec
  obtain ⟨hal_ne, kpk0, hkpk0_eq, hpkp_ne⟩ := natXA_fields_nonempty
  have hpm_bnd : nat35ProtocolOps.promoteMatchingBounded [] (some sd) :=
    cliProtocolFullLawsFor_holds.promoteMatchingBounded_nil (some sd)
      (cliProtocolFullLawsFor_holds.archiveCurrBounded_of_bounded sd
        (sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR hg₀_s)))
  have hpm_match : nat35ProtocolOps.promoteMatch [] (some sd)
      pm.messageVersion.toNat pm.baseKey.serialize = some (true, [], some sd) := by
    change cliProtocolOps.promoteMatch [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize = _
    rw [cliProtocolFullLawsFor_holds.promoteMatch_ofSession pm hR hg₀_s]
    have hsm : LibsignalBinary.Proofs.Cli.Spec.SessMatchesPm (pqSessionOf natXA natGA) pm :=
      (sessMatchesPm_iff_pqSessionMatches natXA natGA hpk_toE).mpr nat35_session_matches
    simp [hsm]; rfl
  have hrem_eq : natGA.session.remoteIdentity = some ⟨⟨natBundleB.idPub⟩⟩ := by
    rw [hsessA]; rfl
  have hsd_rem : sd.remoteIdentityPublic = (⟨⟨natBundleB.idPub⟩⟩ : IdentityKey).serialize := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]
    rw [hrem_eq]; rfl
  have hrem_ne : sd.remoteIdentityPublic.isEmpty = false := by
    rw [hsd_rem]; simp [IdentityKey.serialize, CryptoGames.LibsignalSession.PublicKey.serialize]
  have hrem_dec : decodeIdentityKey sd.remoteIdentityPublic = .ok ⟨⟨natBundleB.idPub⟩⟩ := by
    rw [hsd_rem]; exact LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize _
  have hpk_eq : pm.identityKey.publicKey = (⟨⟨natBundleB.idPub⟩⟩ : IdentityKey).publicKey := by
    rw [hpm_ik]; rfl
  have hsv4 : sd.sessionVersion = 4#32 := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hsessA]; rfl
  have hmv4 : pm.message.messageVersion = 4#8 := by
    rw [hpm_msg, nat35InnerSm_version]; rfl
  have h1ne : sd.localIdentityPublic ≠ [] := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hsessA]
    simp [IdentityKey.serialize, CryptoGames.LibsignalSession.PublicKey.serialize]
  have h3ne : sd.rootKey ≠ [] := by
    have hrk : sd.rootKey = keyToBytes32 pA.1 := by
      dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hsessA]; rfl
    rw [hrk]
    intro h0
    have hlen : (keyToBytes32 pA.1).length = 32 := rfl
    rw [h0] at hlen; cases hlen
  have hsd_al : sd.aliceBaseKey ≠ [] := hal_ne
  have hpq_ne : sd.pqRatchetState ≠ [] := by
    have hnd := nat35_spqrInitA_in_noDecapsDom pqr0
    obtain ⟨_, _, _, _, _, _, hne_st, _, _⟩ := hnd
    have hpq : sd.pqRatchetState = (pqxdhSpqrSession realPEParams).init .a2b pqr0 := by
      dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hsessA]; rfl
    rw [hpq]
    intro h0; rw [h0] at hne_st; exact absurd hne_st (by decide)
  have hsc_eq : ∃ sc, sd.senderChain = some sc := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hsessA]
    exact ⟨_, rfl⟩
  have hrc_eq : ∃ rc0, sd.receiverChains = [rc0] := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hsessA]
    exact ⟨_, rfl⟩
  have hppk_eq : ∃ ppk, sd.pendingPreKey = some ppk ∧ ppk.baseKey ≠ [] := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hsessA]
    exact ⟨_, rfl, by
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingPreKeyData.ofModel]
      simp [CryptoGames.LibsignalSession.PublicKey.serialize]⟩
  have hpkp_eq : ∃ pkp, sd.pendingKyberPreKey = some pkp ∧ pkp.ciphertext ≠ [] := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hsessA, hkpk0_eq]
    exact ⟨_, rfl, hpkp_ne⟩
  obtain ⟨sc, hsc⟩ := hsc_eq
  obtain ⟨rc0, hrc⟩ := hrc_eq
  obtain ⟨ppk, hppk, hppk_ne'⟩ := hppk_eq
  obtain ⟨pkp, hpkp, hpkp_ne'⟩ := hpkp_eq
  -- Lift SessionTargetReady from cliProtocolOps to nat35ProtocolOps via SpqrRecvNoDecapsDom
  obtain ⟨htarget_cli, hpost_bnd⟩ := sessionTargetReady_of_reachPqFor cliProtocolFullLawsFor_holds
    hpair (st := nat35StA) (g := natGA) (rc := 0#256) hR hg₀_s nat35_pksm_bounds.2 hparse_pm
  have htarget_nat35 : SessionTargetReady realCrypto.F realPqxdhPrims.K nat35ProtocolOps sd pm
      rName rDev lName lDev (keyToBytes32 0#256) := by
    rcases htarget_cli with ⟨h1, h2, h3, h4, htd_bnd, h6, h7, h8, h9⟩
    refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8, fun pt' sd''' htd' =>
      h9 pt' sd''' ((evalTryDecryptWithState_nat35_eq _ _ _ _ _ _ _).symm.trans htd')⟩
    rcases htd_bnd with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
    refine ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, fun selfS tr htr => ?_⟩
    rcases b10 selfS tr htr with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, _, c11, c12, c13, c14, c15⟩
    have hpqr_tr : tr.pqrState = (pqxdhSpqrSession realPEParams).init .a2b pqr0 := by
      have ht := (cliProtocolFullLawsFor_holds.trExtract_ok natXA natGA selfS tr htr).2.1
      rw [ht, hsessA]; rfl
    have hspqr_dom : SpqrRecvNoDecapsDom tr.pqrState pm.message.pqRatchet := by
      rw [hpqr_tr, hpm_msg, nat35InnerSm_pqRatchet]; exact nat35_spqrInitA_in_noDecapsDom pqr0
    have hdh_eq : ∀ rs pk tp,
        LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep nat35ProtocolOps rs pk tp =
        LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep cliProtocolOps rs pk tp :=
      ratchetEvalDhRatchetStep_congr rfl rfl
    exact ⟨c1, c2, c3, fun rs1 ck hdh => c4 rs1 ck ((hdh_eq _ _ _).symm.trans hdh),
      c5, c6, c7, c8, c9, Or.inr hspqr_dom, c11, c12, c13, c14,
      fun hfind rs1 ck mt hdh => c15 hfind rs1 ck mt ((hdh_eq _ _ _).symm.trans hdh)⟩
  -- Evaluate tryDecryptWithState via evalTryDecrypt_eq_tryDecryptFromRecord_for
  obtain ⟨s', htd_rec⟩ := nat35_tryDecryptFromRecord_prekey_ok
  have hcl : LibsignalBinary.Proofs.Protocol.TripleRatchet4.SenderChainClamped
      natGA.session.senderChain := by
    rw [← hg₀_s]; exact LibsignalBinary.Proofs.Cli.MainBridge8.reachPqFor_senderChainClamped hR
  have hver : (if natGA.session.sessionVersion == 0#32 then 2#32 else natGA.session.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32 := by
    rw [hsessA, hmv4]; rfl
  have htd_eq := (evalTryDecrypt_eq_tryDecryptFromRecord_for cliProtocolFullLawsFor_holds hpair
    natXA natGA hcl hrem_eq pm.message .preKey 0#256 hver).1
  have haddr_eq : (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor realPEParams
      (partyAddress .A) (partyAddress .B)).expectedAddrs natGA.party =
      (CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs natGA.party := by
    rw [pqxdhSessionParamsFor_partyAddress]
  have htd_rec' : SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
      ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
      nat35InnerSm .preKey 0#256 natGA.session = (.ok nat35Plaintext, s') := htd_rec
  have haddr_other : LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty
      (partyAddress .A) (partyAddress .B) natGA.party.other = partyAddress .B := by
    rw [hpartyA]; rfl
  have haddr_self : LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty
      (partyAddress .A) (partyAddress .B) natGA.party = partyAddress .A := by
    rw [hpartyA]; rfl
  rw [haddr_eq, hpm_msg, htd_rec', haddr_other, haddr_self] at htd_eq
  let g' : CryptoGames.LibsignalSession.GhostState (List (BitVec 8)) := { natGA with session := s' }
  let sd'' : ProtoSessionData := ProtoSessionData.ofSession (pqSessionOf natXA g')
  have htd_ok_cli : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K cliProtocolOps sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) (keyToBytes32 0#256) =
      .ok (nat35Plaintext, sd'') := by
    rw [hpm_msg]
    exact htd_eq
  have htd_ok : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K nat35ProtocolOps sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) (keyToBytes32 0#256) =
      .ok (nat35Plaintext, sd'') :=
    (evalTryDecryptWithState_nat35_eq _ _ _ _ _ _ _).trans htd_ok_cli
  -- Post-decrypt session serialization & CommitStoresValid
  have htd_rec_for : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor realPEParams
        (partyAddress .A) (partyAddress .B)).expectedAddrs natGA.party)
      nat35InnerSm .preKey 0#256 natGA.session = (.ok nat35Plaintext, s') := by
    rw [haddr_eq]; exact htd_rec
  obtain ⟨g₀', hR', hg'_eq⟩ := reachPqFor_of_tryDecrypt hR hg₀_p hg₀_s nat35_tryFrom_ok htd_rec_for
  have hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd'') :=
    cliProtocolFullLawsFor_holds.sessSerBounded_of_bounded [] sd'' (by simp) nofun
      (hpost_bnd nat35Plaintext sd'' htd_ok_cli)
  have hser_ok : cliStoresSpqrOps.sessEnc [] (some sd'') =
      some (encodeRecordUnderExtras (fun _ => natXA) g') :=
    cliProtocolFullLawsFor_holds.sessEnc_curr hR' hg'_eq
  have hrec_le : (encodeRecordUnderExtras (fun _ => natXA) g').length ≤ FS_SAFE_MAX_FILESIZE :=
    Nat.le_trans (reachPqFor_encodeRecord_le_1209331_of_eq (g := g') hR' hg'_eq) (by decide)
  have hpm_ser_cap : pm.serialized.length ≤ CryptoVerification.SignalSession.stdinCapBytes := by
    have h1 := nat35_pksm_bounds.2
    rw [hpm_ser]; simp only [List.length_cons] at h1; omega
  have hpm_ser_le : pm.serialized.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ :=
    Nat.le_trans hpm_ser_cap (by decide)
  have hct_le : pm.message.ciphertext.length ≤ pm.serialized.length + 4096 := by
    rw [hpm_msg, nat35InnerSm_ciphertext_len]; omega
  have hdom_dec : bug35DecPrekeyDom realCrypto.F realPqxdhPrims.K nat35ProtocolOps cliStoresSpqrOps
      fs0.entries pm rName rDev lName lDev [] [] [] [] [] [] [] (keyToBytes32 0#256) := by
    refine ⟨by decide, by decide,
      serviceIdParse_validCliName hvB, serviceIdParse_validCliName hvA,
      by rw [hpm_msg, nat35InnerSm_serialized]; have := nat35MsgBytes_len.1; exact Nat.le_trans (by decide) this,
      by rw [hpm_msg, nat35InnerSm_serialized]; have := nat35MsgBytes_len.2; omega,
      Nat.lt_of_le_of_lt hpm_ser_cap (by decide),
      hpm_ser_le,
      by rw [hpm_msg, nat35InnerSm_pqRatchet]; decide,
      by rw [hpm_msg, nat35InnerSm_ciphertext_len]; decide,
      hct_le,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (partyAddress .B) hvB [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (partyAddress .B) hvB [] nofun,
      by decide, by decide, hdeser, ⟨nat35StA.peerId, hst_ev.2.2.2.1⟩,
      sd, ⟨⟨natBundleB.idPub⟩⟩, nat35Plaintext, sd'', encodeRecordUnderExtras (fun _ => natXA) g',
      sc, rc0, ppk, pkp,
      hload_s, hpm_bnd, hpm_match, hrem_ne, hrem_dec, hpk_eq, hsv4, hmv4,
      h1ne, h3ne, hsd_al, hpq_ne, hsc, hrc, hppk, hppk_ne', hpkp, hpkp_ne',
      htarget_nat35, htd_ok, hser_bnd, hser_ok⟩
  have hev_dec := bug35DecPrekeyEval_eq_ok
    (F := realCrypto.F) (K := realPqxdhPrims.K) (pops := nat35ProtocolOps) (sops := cliStoresSpqrOps)
    (chIdOwn := []) (chIdPeers := []) (chSpk := []) (chKpkOt := []) (chKpkLr := []) (chOpk := [])
    (chSess := [])
    hload_s hpm_match hrem_ne hrem_dec hpk_eq hsv4 hmv4 htd_ok hser_ok
  let st' : StoresState :=
    { identityPeers := [(rName, pm.identityKey.publicKey.serialize)],
      sessions := [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => natXA) g')] }
  have hcom := commit_peer_session_fsView_for (W := realPEParams) (aA := partyAddress .A)
    (aB := partyAddress .B) (st := nat35StA) (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: nat35Pksm.bytes) hpair
    (by simp [cmd]) (by intro _ h; cases h) pm.identityKey natXA g' hrec_le
  refine ⟨st', ?_, ?_, ?_⟩
  · unfold cliRunDom; dsimp only [nat35Hops, wirePrekey]
    rw [hst_ev.1]
    exact ⟨hdvr.1 [] nofun, fun pm' hpm' => Option.some.inj (hparse_pm.symm.trans hpm') ▸ hdom_dec⟩
  · exact cliRunEval_recv_prekey hst_ev.1 hparse_pm hev_dec
  · rw [hfs_eq]; exact hcom.1

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhBinaryCorrect`
(`BinaryRefinementRefuted`) on `Natural/Bug35`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug35_parse_ok
  let cmd : Cmd := .recv (partyAddress .B)
  let fs0 := initFsState (cliProcessInputs nat35RecvInp)
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  obtain ⟨st', hrun_dom, hrun_ev, hcom_valid⟩ := nat35_recv_run_ok
  let oBug : Outcome :=
    .exited 0 nat35Plaintext (fsView { fs0 with entries := commitStoresEntries fs0.entries st' })
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inr (Or.inr rfl))
  have hEqInp : pqRecvInputsFor realPEParams
      (partyAddress .A) (partyAddress .B) nat35StA (wirePrekey :: nat35Pksm.bytes) 0#256 =
      nat35RecvInp :=
    pqRecvInputsFor_partyAddress realPEParams nat35StA (wirePrekey :: nat35Pksm.bytes) 0#256
  have hargv_eq : nat35RecvInp.argv = cmd.argv := rfl
  have hascii_inp : ∀ a ∈ nat35RecvInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [hargv_eq]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack nat35RecvInp.argv := by
    rw [hargv_eq]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr nat35_stA_in_domain
  have hdirs : ∀ d ∈ nat35RecvInp.dirs, CryptoVerification.SignalSession.LoadablePath d := by
    rw [← hEqInp]
    exact pqInputs_dirs_loadable realPEParams nat35StA cmd [] (keyToBytes32 0#256)
      (wirePrekey :: nat35Pksm.bytes) (by simp [cmd])
  have hfiles : ∀ f ∈ nat35RecvInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    rw [← hEqInp]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (extra := []) (by intro _ h; cases h)
      (coins := keyToBytes32 0#256) (by rw [show (keyToBytes32 0#256).length = 32 from rfl]; decide)
      (wirePrekey :: nat35Pksm.bytes)
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file (keyToBytes32 0#256)) := by
    dsimp only [fs0]; rw [← hEqInp]
    exact pqInputsFor_coins_entry realPEParams hpair nat35StA cmd (extra := [])
      (by intro _ h; cases h) (keyToBytes32 0#256) (wirePrekey :: nat35Pksm.bytes)
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress .B).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let hplStart := cliStartupPlacement_of_full bug35FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug35FullPlacement
  let hplMut : MutantCliStartupPlacement bug35Pl 0x241ad0#64 :=
    { startup := bug35FullPlacement.startup, mallocng := bug35FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := bug35FullPlacement.entry_eq,
      entry_ge_mmap_min := bug35FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := bug35FullPlacement.reg_frame_zero,
      cxa_fin_zero := bug35FullPlacement.cxa_fin_zero,
      dereg_frame_zero := bug35FullPlacement.dereg_frame_zero,
      init_arr0 := bug35FullPlacement.init_arr0, init_arr1 := bug35FullPlacement.init_arr1,
      init_arr2 := bug35FullPlacement.init_arr2, fini_arr0 := bug35FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug35FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug35FullPlacement.wire
  have hfmt_load : bug35LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug35Pl :=
    nonProtocol_to_cliRuntimeFmt bug35_nonProtocol_loaded_ok
  have hprotSub := protocolCoreSubCtxs_of_full bug35_protocolFull_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := nat35RecvInp) (o := oBug)
    (finalOut := nat35Plaintext) (finalEntries := commitStoresEntries fs0.entries st')
    hplMut bug35TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => bug35_carve_static hparse hl)
    (nonProtocol_to_core bug35_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll bug35_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    bug35_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_recv_prekey_ne hparse nat35StA nat35_stA_in_domain
      nat35Pksm nat35_pksm_bounds.1
      (fun x g hs => by
        dsimp only [nat35StA] at hs
        injection hs with h'
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        exact nat35_session_matches)
      nat35_pksm_bounds.2 0#256 hrun_res.2
      (nat35_expected_ne_exit0 (fsView { fs0 with entries := commitStoresEntries fs0.entries st' }))
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (bug35Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp nat35RecvInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug35LoadedCtx ∗ emp) s0.sp nat35RecvInp
      0x200040#64 0x241ad0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug35Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv bug35Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ bug35LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        bug35Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug35_nonProtocol_loaded_ok
    have hprot : mainCtx ⊢ LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.ProtocolFullLoadedCtx bug35Pl :=
      Entails.trans hload_proj bug35_protocolFull_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug35Pl :=
      nonProtocol_to_cliAll hnp
    have hfmt_main : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug35Pl :=
      Entails.trans hload_proj hfmt_load
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug35Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
        onExit bug35Pl mainCtx m realCrypto.F realPqxdhPrims.K nat35ProtocolOps
        (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_nonProtocol (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := True) (spqrRecvTerm := SpqrRecvNoDecapsDom)
        hplStart hplFmt hrt hwire {} {} bug35TlsLayout rfl bug35_nonProtocol_loaded_ok
        hprotSub
        (protocolFullLoadedCtx_to_codecsCore bug35_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_session bug35_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_pqxdhCanon bug35_protocolFull_loaded_ok)
        bug35_edwardsTorsionFree_ok
        (protocolFullLoadedCtx_to_ratchetPqxdh bug35_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_setSessionState bug35_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_findRecvChain bug35_protocolFull_loaded_ok)
        bug35_ratchetPanicLoc_loaded_ok
        hfmt_load
        (fun h => False.elim h)
        (fun _ => protocolFullLoadedCtx_to_codecs bug35_protocolFull_loaded_ok)
        (fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug35FullPlacement hrt
            nat35RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
            (by decide) (by decide) pP aP sP dqP dqK u aK pa sa)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug35FullPlacement hrt
            nat35RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun stP mP srP dqS dqM stB mB pa sa =>
          cli_spqr_recv_noDecaps_of_nonProtocol bug35FullPlacement hrt hplFmt
            nat35RecvInp Q0 s0.sp γ lseFlag hnp hfmt_main hlse mainCtx_to_maxLogOff hm_ctx
            stP mP srP dqS dqM stB mB pa sa)
        (fun h => False.elim h)
    have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
      (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
    have hprost := protocolProstPrimitives_ok m bug35FullPlacement.protocolFull.core
      (protocolFullLoadedCtx_to_codecsCoreNoTryFrom hprot) (protocolFullLoadedCtx_to_allocDrop hprot)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        bug35_nonProtocol_loaded_ok hprotSub.core)
    let ext : CliExternalSubsystemDeps onExit bug35Pl mainCtx m realCrypto.F realPqxdhPrims.K
        nat35ProtocolOps cliStoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          bug35_nonProtocol_loaded_ok hprotSub.core
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_nonProtocol bug35FullPlacement hrt nat35RecvInp Q0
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
                bug35FullPlacement.protocolFull.core hrt
                (protocolFullLoadedCtx_to_core hprot) (protocolFullLoadedCtx_to_crypto hprot)
                (protocolFullLoadedCtx_to_codecs hprot) (nonProtocol_to_runtime hnp) hm_ctx
                (cli_sha256_compress_of_nonProtocol bug35FullPlacement nat35RecvInp Q0 s0.sp γ hnp hm_ctx)
                (cli_memcpy_uninit_of_nonProtocol bug35FullPlacement hnp)
                (cli_memset_uninit_of_nonProtocol bug35FullPlacement hnp))
              (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
                dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_nonProtocol bug35FullPlacement hrt
          nat35RecvInp Q0 s0.sp γ lseFlag hnp
          (fun _ => protocolFullLoadedCtx_to_crypto hprot)
          (fun _ => protocolFullLoadedCtx_to_ratchetPqxdh hprot) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol bug35FullPlacement bug35TlsLayout nat35RecvInp Q0
            s0.sp γ lseFlag featWord (Entails.trans (sepConj_elim_left _ _)
              bug35_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug35_nonProtocol_loaded_ok hprotSub.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug35_nonProtocol_loaded_ok hprotSub.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug35_nonProtocol_loaded_ok hprotSub.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt bug35_nonProtocol_loaded_ok hfmt_load hprotSub.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart hprotSub.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire bug35_nonProtocol_loaded_ok hprotSub.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt bug35_nonProtocol_loaded_ok hprotSub.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug35_nonProtocol_loaded_ok hprotSub
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug35_nonProtocol_loaded_ok hprotSub
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug35_nonProtocol_loaded_ok hprotSub
          (protocolFullLoadedCtx_to_sessionSerialize bug35_protocolFull_loaded_ok)
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug35_nonProtocol_loaded_ok hprotSub
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm _ _ =>
          False.elim (by rw [nat35_spqrNoDecaps_noPanic hterm] at hpan; cases hpan) }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll bug35FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj bug35_cliStoresDirPut_ok) hm_ctx
      bug35FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds m nat35ProtocolOps cliStoresSpqrOps
    have hdec_ctx : mainCtx ⊢ BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1.Bug35DecPrekeyCtx bug35Pl :=
      Entails.trans hload_proj bug35_decPrekeyCtx_ok
    have hpool := bug35SmallPool_withFrame
      (bug35SmallPool_of_mkMallocngIface bug35FullPlacement.mallocng _ _ _ _ _ 0#8 γ
        bug35DecPrekeyPlacement hdec_ctx ext.runtimeCtx hm_ctx)
      (cliShaHwStorageInv bug35Pl)
    have hrm : CliHrmContracts onExit bug35Pl mainCtx m nat35Hops (CliAbortRunEnv abortTidEnv) :=
      { initiate_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat35Hops] at h; simp only [and_false, false_and] at h)
        decrypt_prekey_ok := fun sr ct rp lp sp ip op spk kpk np dc dr dl ds df dt dsp ent pm ia
            rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp' pa sa =>
          bug35_handshake_decrypt_prekey_ok m realCrypto.F realPqxdhPrims.K nat35ProtocolOps
            cliStoresSpqrOps nat35Hops (CliAbortRunEnv abortTidEnv) bug35DecPrekeyPlacement rfl
            hdec_ctx ext.runtimeCtx hm_ctx mainCtx_to_maxLogOff ext.protocol hs hpool
            hs.protocol_addr_fmt_ok hs.spqr_recv_panic rfl
            sr ct rp lp sp ip op spk kpk np dc dr dl ds df dt dsp ent pm ia
            rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp' pa sa
            rfl rfl (Nat.le_max_left _ _) (Nat.le_max_left _ _) hstk_dec
        encrypt_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat35Hops] at h; simp only [and_false, false_and] at h)
        decrypt_signal_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat35Hops] at h; simp only [and_false, false_and] at h) }
    have hmain_deps : MainCalleeDeps onExit bug35Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom nat35Hops))
        (cliRunEval nat35Hops) (cliRunPhys nat35ProtocolOps nat35Hops)
        (cliRunSlots nat35ProtocolOps nat35Hops) (cliRunStack m nat35ProtocolOps nat35Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m nat35ProtocolOps nat35Hops ext.protocol
            hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let origStdin : List (BitVec 8) := wirePrekey :: nat35Pksm.bytes
    let pairs := transparentArgvPairs (cliInputs0 nat35RecvInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom nat35Hops) (cliRunEval nat35Hops)
        (cliRunPhys nat35ProtocolOps nat35Hops) (cliRunSlots nat35ProtocolOps nat35Hops)
        (cliRunStack m nat35ProtocolOps nat35Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some (keyToBytes32 0#256)) origStdin [] (2 ^ 30) 130800,
      false, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some (keyToBytes32 0#256)) origStdin []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + nat35ProtocolOps.callStack + nat35HrmStack ≤ 6283264 := cli_stack_main_le
      have hhs : nat35Hops.hrmStack = nat35HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length nat35RecvInp, hargv_eq]; rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd nat35RecvInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr hargv_eq k
            (transparentArgvPairs_cliInputs0_length nat35RecvInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le nat35ProtocolOps cliStoresSpqrOps nat35HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le origStdin.length
      have hsa_ok := mainValidSlots_default_le nat35ProtocolOps cliStoresSpqrOps nat35HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le origStdin.length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          (keyToBytes32 0#256).length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v origStdin = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) →
          cliRunDom nat35Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin) (keyToBytes32 0#256) ∧
          (∀ st'' out, cliRunEval nat35Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin) (keyToBytes32 0#256) =
              .ok (st'', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st'') := by
        intro pn pd had _ _ _
        have heq := Option.some.inj (hparse_v.symm.trans had)
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨hrun_dom, fun st'' out hok => ?_⟩
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin = origStdin from rfl,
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
             if (keyToBytes32 0#256).length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v origStdin = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) ∧
                (cliRunEval nat35Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin)
                  (keyToBytes32 0#256)).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]; dsimp only
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin = origStdin from rfl,
          hrun_ev]
        simp only [Bool.false_eq_true, ↓reduceIte, LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic,
          and_false]
        exact Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug35Pl 1#64 0 ∗
          AtomSep.stdinStream origStdin ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug35Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug35Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug35Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug35Pl 1#64 0 ∗
            AtomSep.stdinStream origStdin ∗ CliHwStorageInv bug35Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : (keyToBytes32 0#256).length ≤ FILE_CAP := by
        rw [show (keyToBytes32 0#256).length = 32 from rfl]; decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v origStdin = true := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, v, origStdin]
        have h1 := nat35_pksm_bounds.2
        have h2 : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := by decide
        have h3 : LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = 1048576 := by decide
        exact decide_eq_true (by omega)
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) := by
        simp [LibsignalBinary.Proofs.Cli.MainExec.validIsSend, v]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
      rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin = origStdin from rfl,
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
            (cliRunPhys nat35ProtocolOps nat35Hops) origStdin.length ≤ pa' ∧
          130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
            (cliRunSlots nat35ProtocolOps nat35Hops) origStdin.length ≤ sa' ∧
          rb_out.x0 = 0#64⌝ ∗
        (stdoutStream nat35Plaintext ∗ stderrStream [] ∗
          fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
        refine Entails.trans ?_ (sepExists_intro _ 0)
        exact pure_sepConj_intro_left ⟨by decide, hr0, rfl⟩ Entails.rfl

end BugInjection.Proofs.Computational.Natural.Bug35

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.Handshake
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1

/-!
# Shared Whole-Process Mutant Runner & Wiring Kit (`Synthetic.RunnerKit`)

Image-free (zero `GeneratedLean.BugInjectionMutant*` imports) kit consolidating the
whole-process `_start → __init_libc → .init_array → main → .fini_array → exit` wiring
duplicated across computational disproof carriers and family drivers:
1. Core helpers & `MutantCliCarve` / `MutantCliDeps` abbreviations.
2. Vacuous HRM & protocol discharges (`vacuous_cliHrm_{init,decPrekey,enc,decSignal}_ok`,
   `vacuous_bob_init_ok`, `vacuous_spqr_recv_ok`, `handshakeDecryptPrekeySpec_abortEnv_of_noPanic`).
3. Standard `spqrSend`, `CliExtStoresSpqr` + `CliMainRunLeafDeps`, and clean `CliHrmContracts`
   builders (`cli_signal_message_new_of_ctx`, `cli_spqrSend_clean_of_ctx`,
   `cli_spqrSend_clean_of_full`, `mkCliStoresAndLeaf_std`, `mkCliHrmContracts_clean`).
4. Generic whole-process execution drivers (`cli_mutant_exec_runsTo_raw`, `cli_mutant_exec_runsTo`,
   `cli_mutant_exec_with_runsTo`, `cli_mutant_init_runsTo`, `cli_mutant_send_runsTo`,
   `cli_mutant_recv_runsTo`, `cli_mutant_recv_with_runsTo`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Synthetic.RunnerKit

open Arm64
open Arm64.Process (
  ElfImage ProcessInputs ProcessOutcome STACK_BASE_MIN bytesOfString initFsState
)
open AtomSep (
  AbiCallOk Dfrac Entails GName Reaches SepPersistent SepProp StackBelow VaGranularity emp
  fsEntries memPool ptsToUninit regsOwn stderrStream stdoutStream false_elim pure_elim
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left sepConj_elim_left sepConj_emp
  sepConj_mono sepConj_mono_right sepExists_elim sepExists_intro sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  IdentityKey KeyPair OutgoingTripleRatchet PrivateKey PublicKey ShaCompress SignalMessage
  SignalProtocolError
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.E2E (PreKeyBundleFields initiateTapeLen)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem recv spqrDeps spqrHkdfWith)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  CliRunsTo Cmd Inputs Outcome OutcomeMatchesProcess PqParty PqxdhPartyInSpecDomain
  bundleDir cliProcessInputs cliRun fsView maxPlaintextBytes partyAddress
  pqInitInputs pqRecvInputs pqSendInputs realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliCoreLoaded LibsignalCliFullPlacement LibsignalCliStaticWritable
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullLoadedCtx protocolFullLoadedCtx_to_codecs protocolFullLoadedCtx_to_crypto
  protocolFullLoadedCtx_to_ratchetPqxdh
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolMkgGenCtx
  ProtocolSessionSerializeCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (
  signal_message_new_valid_sym_ok smNewStackNeed
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliCallVal CliHwStorageInv PreKeyBundleData StoresState parseCliAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHandshakeInitCodeCtx CliHrmLoadedCtx CliTryDecryptCodeCtx
  handshakeDecryptPrekeySym handshakeInitiateSym ratchetDecryptSignalSym ratchetEncryptSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (initializeBobSessionSym spqrRecvSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (initializeBobSessionSpec spqrRecvSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts CliHrmModelOps DirChanges HrmEval handshakeDecryptPrekeySpec
  handshakeInitiateSpec ratchetDecryptSignalSpec ratchetEncryptSpec
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  handshakeInitDom handshakeInitEval handshakeInitPhys handshakeInitSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeDecPrekeyPhys handshakeDecPrekeySlots
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  ratchetDecSignalDom ratchetDecSignalEval ratchetEncEval ratchetPhys ratchetSlots
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt (ratchetEncFullDom)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendExtDeps MkgGenerator OtrValidAddrs SignalMessageBuilder SpqrSendMlKemOk
  signalMessageNewCallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (signalMessageNewSym)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (CliSpqrSendPanicExtDeps)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  CliMainRunLeafDeps cliRunDom cliRunDomWith cliRunEval cliRunEvalWith
  cliRunPhys cliRunSlots cliRunStack
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitStoresValid MainCalleeDeps coinsPathBytes commitStoresEntries mainStackNeed
  mainValidPhys mainValidSlots
)
open LibsignalBinary.Proofs.Cli.MainExec (
  BoundedRunDom MAX_SEND_PLAINTEXT ValidCliArgv validEffInput validIsSend validWithinStdinCap
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainSpatialPre CliMainStartupCtx
  cliAbortRunEnv_with_fsEntries cliAbortTidEnv_to_runEnv
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2 cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.MainBridge2 (bundleFilesFlat_publicBundle validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cmdAddrBytes cmdEffInput cmdIsSend cmdToCallVal cmdWithinStdinCap
  pqCmd_argv_valid_for pqInputsFor_coins_entry pqInputsFor_files_loadable
  pqInputs_dirs_loadable publicBundle_files_loadable
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqInitInputsFor_partyAddress pqRecvInputsFor_partyAddress pqSendInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps concreteStoresSpqrOps hrmStack_bounds hrmStackMax
  mkCliExtStoresSpqr mkCliParseExtDeps mkCliStoresExtDeps
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliProtocolOps cliSessCodecPhys
  cliSessCodecSlots cliSpqrSendBudgets cliStoresSpqrOps
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_core cliSpqrSendExtDeps_of_nonProtocol
  cliSpqrSendPanicExtDeps_of_ckNext cliSpqrSendPanicExtDeps_of_nonProtocol
  cli_ck_message_keys_of_ctx cli_ck_next_chain_key_of_ctx cli_mkg_generate_keys_of_ctx
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff protocolExtWire_of_loaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cli_decode_varint_slow_of_nonProtocol
  cli_identity_key_decode_of_nonProtocol cli_identity_key_pair_try_from_of_nonProtocol
  cli_kem_pub_key_len_of_nonProtocol cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_service_id_parse_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli
  cli_mutant_runsTo_of_main_gib2 mutantMkMallocngGib2
)

/-! ## 1. Core Abbreviations, Bundled Carving & Pure Utilities -/

/-- Standard process-exit postcondition predicate induced by outcome predicate `Q0`. -/
abbrev mutantOnExit (Q0 : Outcome → Prop) : ProcessOutcome → Prop :=
  fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out

/-- Standard TLS thread-pointer (`TPIDR_EL0`) for `builtin_tlsAtom`. -/
abbrev mutantTp (pl : LinkPlacement) : BitVec 64 :=
  copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)

/-- Standard 2 GiB `MallocngIface` at startup stack pointer `sp0`. -/
noncomputable abbrev mutantM {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (sp0 : BitVec 64)
    (inp : Inputs) (Q0 : Outcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName) :=
  cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 inp Q0 phdrAddr phnum γ

/-- Standard `CliMainStartupCtx` for `LoadedCtx ∗ emp`. -/
noncomputable abbrev mutantMainCtx {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (LoadedCtx : SepProp)
    (sp0 : BitVec 64) (inp : Inputs) (Q0 : Outcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat)
    (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) : SepProp :=
  CliMainStartupCtx (mutantM hfull sp0 inp Q0 phdrAddr phnum γ) (LoadedCtx ∗ emp) sp0 inp
    phdrAddr entryAddr (mutantTp pl) phnum lseFlag featWord

/-- Standard `CliAbortTidEnv` for `(pl, Q0, tdataBytes)`. -/
abbrev mutantAbortTid (pl : LinkPlacement) (Q0 : Outcome → Prop)
    (tdataBytes : List (BitVec 8)) : SepProp :=
  CliAbortTidEnv pl Q0 (mutantTp pl) tdataBytes

/-- Standard `CliStoresSpqrOps` parameterized over optional `smBuild`, `mkgGen`, `otrSendPre`. -/
noncomputable abbrev mutantStoresSpqrOps
    (smBuild : ShaCompress → SignalMessageBuilder := fun F => SignalMessage.new F protoSignalCodec)
    (mkgGen : ShaCompress → MkgGenerator := fun F g s => g.generateKeys F s)
    (otrSendPre : OutgoingTripleRatchet (List (BitVec 8)) → List (BitVec 8) →
      Option (List (BitVec 8)) → List (BitVec 8) → Prop := fun _ _ _ _ => True) :
    CliStoresSpqrOps :=
  concreteStoresSpqrOps
    cliStoresSpqrOps.sessDec cliStoresSpqrOps.sessEnc
    cliStoresSpqrOps.sessDeserBounded cliStoresSpqrOps.sessSerBounded
    cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots
    cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
    cliCallocStack cliHookStack smBuild mkgGen otrSendPre

/-- Bundled static ELF carving & placement facts shared by every full-placement mutant runner. -/
structure MutantCliCarve (elf : ElfImage) (pl : LinkPlacement)
    (entryAddr phdrAddr tdataVaddr : BitVec 64) (phnum tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) [SepPersistent LoadedCtx] : Prop where
  wf : elf.WellFormed = true
  entry : elf.entry = entryAddr
  phdr : elf.phdrVaddr = phdrAddr
  phent : elf.phent = 56
  phnum_eq : elf.phnum = phnum
  brk : elf.brkStart.toNat ≤ STACK_BASE_MIN
  full : LibsignalCliFullPlacement pl entryAddr
  tls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes
  carve : ∀ {inputs : ProcessInputs} {s0 : State},
    ElfImage.loadState elf inputs = Except.ok s0 →
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (LoadedCtx ∗ WritableInit)
  np_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes
  write : WritableInit ⊢ LibsignalCliStaticWritable pl

/-- Per-startup `(CliExtProtocol ∧ CliMainRunLeafDeps ∧ CliHrmContracts)` obligation. -/
abbrev MutantCliDeps {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (phdrAddr : BitVec 64) (phnum : Nat) (tdataBytes : List (BitVec 8))
    (LoadedCtx : SepProp) [SepPersistent LoadedCtx]
    (inp : Inputs) (oBug : Outcome) (pops : CliProtocolModelOps) (hops : CliHrmModelOps) : Prop :=
  let Q0 : Outcome → Prop := (· = oBug)
  let onExit := mutantOnExit Q0
  let abortTidEnv := mutantAbortTid pl Q0 tdataBytes
  ∀ (s0 : State) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
    let m := mutantM hfull s0.sp inp Q0 phdrAddr phnum γ
    let mainCtx := mutantMainCtx hfull LoadedCtx s0.sp inp Q0 phdrAddr phnum γ lseFlag featWord
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
      (CliAbortPre abortTidEnv) ∧
    CliMainRunLeafDeps onExit pl mainCtx m ∧
    CliHrmContracts onExit pl mainCtx m hops (CliAbortRunEnv abortTidEnv)

theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

/-- Project `MutantCliStartupPlacement` from `LibsignalCliFullPlacement`. -/
theorem mutantCliStartupPlacement_of_full {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr) :
    MutantCliStartupPlacement pl entryAddr :=
  let hplStart := cliStartupPlacement_of_full hfull
  { startup := hfull.startup, mallocng := hfull.mallocng, cliAll := hplStart.cliAll,
    entry_eq := hfull.entry_eq, entry_ge_mmap_min := hfull.entry_ge_mmap_min,
    reg_frame_zero := hfull.reg_frame_zero, cxa_fin_zero := hfull.cxa_fin_zero,
    dereg_frame_zero := hfull.dereg_frame_zero,
    init_arr0 := hfull.init_arr0, init_arr1 := hfull.init_arr1,
    init_arr2 := hfull.init_arr2, fini_arr0 := hfull.fini_arr0,
    sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
    ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }

theorem fsView_entries_eq (fs1 fs2 : FsState)
    (h : fs1.entries = fs2.entries) : fsView fs1 = fsView fs2 :=
  LibsignalBinary.Proofs.Cli.MainExecStartup2.fsView_eq_of_entries_eq h

theorem fsView_with_entries_eq (fs1 fs2 : FsState)
    (e1 e2 : FsPath → Option FsEntry) (h : e1 = e2) :
    fsView { fs1 with entries := e1 } = fsView { fs2 with entries := e2 } :=
  LibsignalBinary.Proofs.Cli.MainExecStartup2.fsView_eq_of_entries_eq h

/-- Build `cliExecPre` from a single parsed `(rName, rDev)` witness. -/
theorem cliExecPre_of_single
    {runDom : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → Prop}
    {runEval : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8))}
    {cmd : Cmd} {entries : FsPath → Option FsEntry} {coins stdinBs : List (BitVec 8)}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    (hparse : parseCliAddress uuidTryParse (cmdAddrBytes cmd) = some (rName, rDev))
    (hdom : runDom entries (cmdToCallVal cmd rName rDev) {} (cmdEffInput cmd stdinBs) coins)
    (hcom : ∀ st' out,
      runEval entries (cmdToCallVal cmd rName rDev) {} (cmdEffInput cmd stdinBs) coins =
        .ok (st', out) →
      CommitStoresValid entries st') :
    cliExecPre runDom runEval cmd entries coins stdinBs := by
  intro pn pd had _ _ _
  have hEq := Option.some.inj (hparse.symm.trans had)
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  exact ⟨hdom, hcom⟩

/-- Simplify `cliExecEval` when the command address, coins, and stdin are valid. -/
theorem cliExecEval_of_valid
    {runEval : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8))}
    {cmd : Cmd} {fs0 : FsState} {coins stdinBs : List (BitVec 8)}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    (hparse : parseCliAddress uuidTryParse (cmdAddrBytes cmd) = some (rName, rDev))
    (hcap : coins.length ≤ FILE_CAP)
    (hwin : cmdWithinStdinCap cmd stdinBs = true)
    (hnover : ¬ (cmdIsSend cmd = true ∧ maxPlaintextBytes < stdinBs.length)) :
    cliExecEval runEval cmd fs0 coins stdinBs =
      match runEval fs0.entries (cmdToCallVal cmd rName rDev) {} (cmdEffInput cmd stdinBs) coins with
      | .panic => .aborted
      | .err => .exited 1 [] (fsView fs0)
      | .ok (st', out) =>
        .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' }) := by
  unfold cliExecEval; rw [hparse]
  simp only [hcap, hwin, hnover, and_self, ↓reduceIte]; rfl

/-! ## 2. Vacuous HRM & Protocol Discharges -/

/-- Vacuous `handshake::initiate` discharge when `hops.initDom` is unsatisfiable. -/
theorem vacuous_cliHrm_init_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} {m : MallocngIface onExit pl} {hops : CliHrmModelOps}
    (hF : ∀ e rn rd ln ld c1 c2 c3 b tp, ¬ hops.initDom e rn rd ln ld c1 c2 c3 b tp)
    (sr rp lp sp ip bp np : BitVec 64) (dr dl db df dt dsp : Dfrac)
    (ent : FsPath → Option FsEntry) (rn : List (BitVec 8)) (rd : BitVec 8)
    (ln : List (BitVec 8)) (ld : BitVec 8) (c1 c2 c3 : DirChanges)
    (b : PreKeyBundleData) (tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
      (handshakeInitiateSpec m hops abortEnv sr rp lp sp ip bp np
        dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 b tp pa sa) :=
  LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hdom, _, _⟩ => pure_intro (hF _ _ _ _ _ _ _ _ _ _ hdom))

/-- Vacuous `handshake::decrypt_prekey` discharge when `hops.decPrekeyDom` is unsatisfiable. -/
theorem vacuous_cliHrm_decPrekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} {m : MallocngIface onExit pl} {hops : CliHrmModelOps}
    (hF : ∀ e pm rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp,
      ¬ hops.decPrekeyDom e pm rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp)
    (sr cp rp lp sp ip op spp kp np : BitVec 64) (dc dr dl dspk df dt dsp : Dfrac)
    (ent : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (ia : Option (List (BitVec 8))) (rn : List (BitVec 8)) (rd : BitVec 8)
    (ln : List (BitVec 8)) (ld : BitVec 8) (c1 c2 c3 c4 c5 c6 c7 : DirChanges)
    (tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv sr cp rp lp sp ip op spp kp np
        dc dr dl dspk df dt dsp ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa) :=
  LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, hdom, _, _⟩ =>
        pure_intro (hF _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdom))

/-- Vacuous `ratchet::encrypt` discharge when `hops.encDom` is unsatisfiable. -/
theorem vacuous_cliHrm_enc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} {m : MallocngIface onExit pl} {hops : CliHrmModelOps}
    (hF : ∀ e pt rn rd ln ld c1 c2 c3 tp, ¬ hops.encDom e pt rn rd ln ld c1 c2 c3 tp)
    (sr pp rp lp sp ip np : BitVec 64) (dp dr dl df dt dsp : Dfrac)
    (ent : FsPath → Option FsEntry) (pt rn : List (BitVec 8)) (rd : BitVec 8)
    (ln : List (BitVec 8)) (ld : BitVec 8) (c1 c2 c3 : DirChanges)
    (tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
      (ratchetEncryptSpec m hops abortEnv sr pp rp lp sp ip np
        dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp pa sa) :=
  LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, hdom, _, _⟩ => pure_intro (hF _ _ _ _ _ _ _ _ _ _ hdom))

/-- Vacuous `ratchet::decrypt_signal` discharge when `hops.decSignalDom` is unsatisfiable. -/
theorem vacuous_cliHrm_decSignal_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} {m : MallocngIface onExit pl} {hops : CliHrmModelOps}
    (hF : ∀ e sm rn rd ln ld c1 c2 c3 tp, ¬ hops.decSignalDom e sm rn rd ln ld c1 c2 c3 tp)
    (sr sp rp lp sessP idP np : BitVec 64) (ds dr dl df dt : Dfrac)
    (ent : FsPath → Option FsEntry)
    (sm : SignalMessage) (ia : Option (List (BitVec 8)))
    (rn : List (BitVec 8)) (rd : BitVec 8) (ln : List (BitVec 8)) (ld : BitVec 8)
    (c1 c2 c3 : DirChanges) (tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m hops abortEnv sr sp rp lp sessP idP np
        ds dr dl df dt ent sm ia rn rd ln ld c1 c2 c3 tp pa sa) :=
  LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, hdom, _, _⟩ => pure_intro (hF _ _ _ _ _ _ _ _ _ _ hdom))

/-- Vacuous `initialize_bob_session` discharge when `bobPre` is `False`. -/
theorem vacuous_bob_init_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool}
    {bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData}
    {phys slots stk : Nat}
    (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : IdentityKey) (oSk : PrivateKey) (oSpk : KeyPair)
    (tIk : IdentityKey) (tEk : PublicKey) (kPub kSec ctBs : List (BitVec 8))
    (oOpk : Option KeyPair) (selfS : Bool) (rKp : KeyPair) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block bobPreDecapsOk bobEval
        sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp
        oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa phys slots stk
        (fun _ _ _ _ _ _ _ => False)) :=
  LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun ⟨_, _, _, _, _, _, hpre, _, _⟩ => pure_intro hpre)

/-- Vacuous `spqr::recv` discharge when `spqrRecvTerm` is `False`. -/
theorem vacuous_spqr_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem}
    {trPqrValid : List (BitVec 8) → Prop} {invPre invPost : SepProp}
    {phys slots stk : Nat}
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec F K trPqrValid (fun _ _ => False) m.Heap m.Block
        stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs invPre invPost pa sa phys slots stk) :=
  LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hterm, _, _⟩ =>
        pure_intro hterm)

/-- Replace `abortEnv1` with `abortEnv2` in `handshakeDecryptPrekeySpec` whenever `decPrekeyDom`
rules out `.panic`. -/
theorem handshakeDecryptPrekeySpec_abortEnv_of_noPanic
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps) (abortEnv1 abortEnv2 : SepProp)
    (addr sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hcall : AbiCallOk onExit addr ctx
      (handshakeDecryptPrekeySpec m hops abortEnv1
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail))
    (hnp : hops.decPrekeyDom entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape →
      (hops.decPrekeyEval entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape).isPanic = false) :
    AbiCallOk onExit addr ctx
      (handshakeDecryptPrekeySpec m hops abortEnv2
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  refine abiCallOk_conseq hcall (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
  dsimp only [handshakeDecryptPrekeySpec]
  apply pure_sepConj_elim_left; intro hp
  have hdom := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hnp hdom] at hp ⊢
  exact pure_sepConj_intro_left hp Entails.rfl

/-! ## 3. Standard `spqrSend`, `CliExtStoresSpqr`, `CliMainRunLeafDeps`, and `CliHrmContracts` -/

/-- Turnkey clean `SignalMessage::new` call contract matching `cliSpqrSendBudgets`. -/
theorem cli_signal_message_new_of_ctx {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (inp : Inputs) (Q0 : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl) :
    let m := mutantM hfull sp0 inp Q0 phdrAddr phnum γ
    let mainCtx := mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord
    ∀ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
      dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter prevCounter
      ct pqMsg localIk remoteIk pa sa,
      OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn →
      AbiCallOk (mutantOnExit Q0) (pl.symAddr signalMessageNewSym) mainCtx
        (signalMessageNewCallSpec realCrypto.F m.Heap m.Block
          macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
          sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
          counter prevCounter ct pqMsg localIk remoteIk pa sa
          (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
          (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
          cliSpqrSendBudgets.signalMsgNewStack) := by
  intro m mainCtx
    macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
    dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter prevCounter
    ct pqMsg localIk remoteIk pa sa haddr
  let hplStart := cliStartupPlacement_of_full hfull
  have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_loaded hnp_load
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hms : m.mallocStackNeed = 4880 := rfl
  have hrs : m.reallocStackNeed = 4960 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
    (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
  have hprost := protocolProstPrimitives_ok m hfull.protocolFull.core
    (mainCtx_to_loaded hprot.codecsCore) (mainCtx_to_loaded hprot.allocDrop)
    (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
    (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
      hnp_load hprot.core)
  exact abiCallOk_conseq
    (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
      macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
      dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter prevCounter
      ct pqMsg localIk remoteIk pa sa haddr hfull.protocolFull.core hrt
      (mainCtx_to_loaded hprot.core) (mainCtx_to_loaded hprot.crypto)
      (mainCtx_to_loaded hcodecs) (nonProtocol_to_runtime hnp) hm_ctx
      (cli_sha256_compress_of_nonProtocol hfull inp Q0 sp0 γ hnp hm_ctx)
      (cli_memcpy_uninit_of_nonProtocol hfull hnp)
      (cli_memset_uninit_of_nonProtocol hfull hnp))
    (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
      dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

/-- Turnkey clean `CliSpqrSendExtDeps ∧ CliSpqrSendPanicExtDeps` from split ratchet sub-contexts. -/
theorem cli_spqrSend_clean_of_ctx {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (inp : Inputs) (Q0 : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hckMsg : LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx pl)
    (hmkg : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hckNext : LoadedCtx ⊢ ProtocolChainKeyNextCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl) :
    let m := mutantM hfull sp0 inp Q0 phdrAddr phnum γ
    let mainCtx := mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord
    CliSpqrSendExtDeps (mutantOnExit Q0) pl mainCtx m realCrypto.F realPqxdhPrims.K
      cliSpqrSendBudgets ∧
    CliSpqrSendPanicExtDeps (mutantOnExit Q0) pl mainCtx m realCrypto.F cliSpqrSendBudgets
      cliCallocStack cliHookStack (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)) := by
  intro m mainCtx
  have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_loaded hnp_load
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hlse : mainCtx ⊢ AtomSep.ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag := by
    rw [hfull.extra.sym_lse]; dsimp only [mainCtx, mutantMainCtx, CliMainStartupCtx]; sep_cancel
  refine ⟨cliSpqrSendExtDeps_of_core hfull hrt inp Q0 sp0 γ lseFlag hnp hlse
      mainCtx_to_maxLogOff hm_ctx
      (fun _ => cli_ck_message_keys_of_ctx hfull inp Q0 sp0 γ hnp
        (mainCtx_to_loaded hprot.crypto) (mainCtx_to_loaded hckMsg) hm_ctx)
      (fun _ => cli_mkg_generate_keys_of_ctx hfull inp Q0 sp0 γ hnp
        (mainCtx_to_loaded hprot.crypto) (mainCtx_to_loaded hmkg) hm_ctx)
      (fun _ => cli_ck_next_chain_key_of_ctx hfull inp Q0 sp0 γ hnp
        (mainCtx_to_loaded hprot.crypto) (mainCtx_to_loaded hckNext) hm_ctx)
      (fun _ => cli_signal_message_new_of_ctx hfull hrt hwire inp Q0 sp0 γ lseFlag featWord
        hnp_load hprot hcodecs),
    cliSpqrSendPanicExtDeps_of_ckNext hfull hrt inp Q0 sp0 γ lseFlag hnp
      (fun _ => mainCtx_to_loaded hprot.crypto) (fun _ => mainCtx_to_loaded hckNext) hlse hm_ctx
      (cliPanicLocContracts_of_nonProtocol hfull htls inp Q0 sp0 γ lseFlag featWord
        (Entails.trans (sepConj_elim_left _ _) hnp_load))⟩

/-- Turnkey clean `CliSpqrSendExtDeps ∧ CliSpqrSendPanicExtDeps` from `ProtocolRatchetPqxdhCtx`. -/
theorem cli_spqrSend_clean_of_ratchet {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (inp : Inputs) (Q0 : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hrat : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl) :
    let m := mutantM hfull sp0 inp Q0 phdrAddr phnum γ
    let mainCtx := mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord
    CliSpqrSendExtDeps (mutantOnExit Q0) pl mainCtx m realCrypto.F realPqxdhPrims.K
      cliSpqrSendBudgets ∧
    CliSpqrSendPanicExtDeps (mutantOnExit Q0) pl mainCtx m realCrypto.F cliSpqrSendBudgets
      cliCallocStack cliHookStack (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)) := by
  intro m mainCtx
  have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_loaded hnp_load
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hlse : mainCtx ⊢ AtomSep.ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag := by
    rw [hfull.extra.sym_lse]; dsimp only [mainCtx, mutantMainCtx, CliMainStartupCtx]; sep_cancel
  refine ⟨cliSpqrSendExtDeps_of_nonProtocol hfull hrt inp Q0 sp0 γ lseFlag hnp
      (fun _ => mainCtx_to_loaded hprot.crypto) (fun _ => mainCtx_to_loaded hrat)
      hlse mainCtx_to_maxLogOff hm_ctx
      (fun _ => cli_signal_message_new_of_ctx hfull hrt hwire inp Q0 sp0 γ lseFlag featWord
        hnp_load hprot hcodecs),
    cliSpqrSendPanicExtDeps_of_nonProtocol hfull hrt inp Q0 sp0 γ lseFlag hnp
      (fun _ => mainCtx_to_loaded hprot.crypto) (fun _ => mainCtx_to_loaded hrat) hlse hm_ctx
      (cliPanicLocContracts_of_nonProtocol hfull htls inp Q0 sp0 γ lseFlag featWord
        (Entails.trans (sepConj_elim_left _ _) hnp_load))⟩

/-- Turnkey clean `CliSpqrSendExtDeps ∧ CliSpqrSendPanicExtDeps` from `ProtocolFullLoadedCtx`. -/
theorem cli_spqrSend_clean_of_full {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (inp : Inputs) (Q0 : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprotFull : LoadedCtx ⊢ ProtocolFullLoadedCtx pl) :
    let m := mutantM hfull sp0 inp Q0 phdrAddr phnum γ
    let mainCtx := mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord
    CliSpqrSendExtDeps (mutantOnExit Q0) pl mainCtx m realCrypto.F realPqxdhPrims.K
      cliSpqrSendBudgets ∧
    CliSpqrSendPanicExtDeps (mutantOnExit Q0) pl mainCtx m realCrypto.F cliSpqrSendBudgets
      cliCallocStack cliHookStack (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)) := by
  intro m mainCtx
  have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_loaded hnp_load
  have hpf : mainCtx ⊢ ProtocolFullLoadedCtx pl := mainCtx_to_loaded hprotFull
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hlse : mainCtx ⊢ AtomSep.ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag := by
    rw [hfull.extra.sym_lse]; dsimp only [mainCtx, mutantMainCtx, CliMainStartupCtx]; sep_cancel
  have hprot := LibsignalBinary.Proofs.Cli.LinkExtProtocol.protocolCoreSubCtxs_of_full hprotFull
  refine ⟨cliSpqrSendExtDeps_of_nonProtocol hfull hrt inp Q0 sp0 γ lseFlag hnp
      (fun _ => protocolFullLoadedCtx_to_crypto hpf)
      (fun _ => protocolFullLoadedCtx_to_ratchetPqxdh hpf) hlse mainCtx_to_maxLogOff hm_ctx
      (fun _ => cli_signal_message_new_of_ctx hfull hrt hwire inp Q0 sp0 γ lseFlag featWord
        hnp_load hprot (protocolFullLoadedCtx_to_codecs hprotFull)),
    cliSpqrSendPanicExtDeps_of_nonProtocol hfull hrt inp Q0 sp0 γ lseFlag hnp
      (fun _ => protocolFullLoadedCtx_to_crypto hpf)
      (fun _ => protocolFullLoadedCtx_to_ratchetPqxdh hpf) hlse hm_ctx
      (cliPanicLocContracts_of_nonProtocol hfull htls inp Q0 sp0 γ lseFlag featWord
        (Entails.trans (sepConj_elim_left _ _) hnp_load))⟩

/-- Build `CliExtStoresSpqr ∧ CliMainRunLeafDeps` from `CliExtProtocol` + `CliSpqrSend{,Panic}`
+ `spqr_recv_panic` (eliminates the 80-line `CliExternalSubsystemDeps` record). -/
theorem mkCliStoresAndLeaf_std {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (inp : Inputs) (Q0 : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (pops : CliProtocolModelOps)
    (smBuild : ShaCompress → SignalMessageBuilder := fun F => SignalMessage.new F protoSignalCodec)
    (mkgGen : ShaCompress → MkgGenerator := fun F g s => g.generateKeys F s)
    (otrSendPre : OutgoingTripleRatchet (List (BitVec 8)) → List (BitVec 8) →
      Option (List (BitVec 8)) → List (BitVec 8) → Prop := fun _ _ _ _ => True)
    (allowMlKem : Prop := True)
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hdirPut : LoadedCtx ⊢ CliStoresDirPutCtx pl)
    (hser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hproto : CliExtProtocol (mutantOnExit Q0) pl
      (mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord)
      (mutantM hfull sp0 inp Q0 phdrAddr phnum γ)
      realCrypto.F realPqxdhPrims.K pops (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)))
    (hspqrSend : CliSpqrSendExtDeps (mutantOnExit Q0) pl
      (mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord)
      (mutantM hfull sp0 inp Q0 phdrAddr phnum γ)
      realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets
      (smBuild realCrypto.F) True (mkgGen realCrypto.F) allowMlKem)
    (hspqrPanic : CliSpqrSendPanicExtDeps (mutantOnExit Q0) pl
      (mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord)
      (mutantM hfull sp0 inp Q0 phdrAddr phnum γ)
      realCrypto.F cliSpqrSendBudgets cliCallocStack cliHookStack
      (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)) True allowMlKem)
    (hspqrNoPanic : ∀ stBs msgBs, pops.spqrRecvTerminates stBs msgBs →
      (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        stBs msgBs).isPanic = true → False := by intro _ _ h _; exact False.elim h)
    (hcall_phys : pops.callPhys = cliProtocolOps.callPhys := by rfl)
    (hcall_slots : pops.callSlots = cliProtocolOps.callSlots := by rfl)
    (hcall_stack : pops.callStack = cliProtocolOps.callStack := by rfl)
    (hmlkem_exc : pops.allowSampleNttExcuse → allowMlKem := by intro _; trivial)
    (hmlkem_send : ∀ otr pt sa tape, otrSendPre otr pt sa tape →
      SpqrSendMlKemOk realCrypto.F allowMlKem otr.pqrState := by
      intro _ _ _ _ _; exact Or.inl trivial) :
    let m := mutantM hfull sp0 inp Q0 phdrAddr phnum γ
    let mainCtx := mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord
    CliExtStoresSpqr (mutantOnExit Q0) pl mainCtx m realCrypto.F realPqxdhPrims.K pops
      (mutantStoresSpqrOps smBuild mkgGen otrSendPre)
      (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)) ∧
    CliMainRunLeafDeps (mutantOnExit Q0) pl mainCtx m := by
  intro m mainCtx
  let hplStart := cliStartupPlacement_of_full hfull
  let hplFmt := cliRuntimeFmtPlacement_of_full hfull
  let abortTidEnv := mutantAbortTid pl Q0 tdataBytes
  let sops := mutantStoresSpqrOps smBuild mkgGen otrSendPre
  have hload_proj : mainCtx ⊢ LoadedCtx := by
    dsimp only [mainCtx, mutantMainCtx, CliMainStartupCtx]; sep_cancel
  have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    Entails.trans hload_proj hnp_load
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := nonProtocol_to_cliAll hnp
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hfmt_load := nonProtocol_to_cliRuntimeFmt hnp_load
  let ext : CliExternalSubsystemDeps (mutantOnExit Q0) pl mainCtx m realCrypto.F realPqxdhPrims.K
      pops sops cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
      cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv)
      (smBuild realCrypto.F) (mkgGen realCrypto.F) allowMlKem :=
    { runtime := hrt
      runtimeCtx := nonProtocol_to_runtime hnp
      wire := hwire
      wireCtx := nonProtocol_to_wire hnp
      protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        hnp_load hprot.core
      protocol := hproto
      spqrSend := hspqrSend
      spqrSendPanic := hspqrPanic
      decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire hnp_load hprot.core
      kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire hnp_load hprot.core
      service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire hnp_load hprot.core
      protocol_addr_fmt_ok := fun addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa => by
        rw [hcall_phys, hcall_slots, hcall_stack]
        exact cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt hnp_load hfmt_load hprot.fmtPrimary
          addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa
      identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
        hplStart hprot.core
      public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
        hplStart hwire hnp_load hprot.core
      public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hnp_load hprot.core
      identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
      session_record_deserialize_ok := by
        change ∀ sretPtr slicePtr dq bs pa sa,
          AbiCallOk (mutantOnExit Q0) _ mainCtx
            (LibsignalBinary.Proofs.Cli.StoresSpecs.sessionRecordDeserializeSpec m
              cliStoresSpqrOps.sessDec cliStoresSpqrOps.sessDeserBounded
              sretPtr slicePtr dq bs pa sa cliSessCodecPhys cliSessCodecSlots)
        exact cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
      session_record_serialize_ok := by
        change ∀ sretPtr recPtr dq prev curr pa sa,
          AbiCallOk (mutantOnExit Q0) _ mainCtx
            (LibsignalBinary.Proofs.Cli.StoresSpecs.sessionRecordSerializeSpec m
              cliStoresSpqrOps.sessEnc cliStoresSpqrOps.sessSerBounded
              sretPtr recPtr dq prev curr pa sa cliSessCodecPhys cliSessCodecSlots)
        exact cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot hser
      pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
      spqr_recv_panic := fun _ _ _ _ _ _ stBs msgBs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          hpan hterm _ _ =>
        False.elim (hspqrNoPanic stBs msgBs hterm hpan) }
  have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
  have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
  have hs := mkCliExtStoresSpqr hplStart.cliAll hfull.cliStoresSyms hcli_ctx
    (Entails.trans hload_proj hdirPut) hm_ctx hfull.protocolFull.log_align
    cli_dec_phys_le cli_dec_slots_le cli_add_phys_le cli_add_slots_le ext hmlkem_exc hmlkem_send
  have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
    hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
    fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
        hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
  exact ⟨hs, hleaf⟩

/-- Turnkey clean `CliHrmContracts` when `CliHrmLoadedCtx`, `CliHandshakeInitCodeCtx`, and
`CliTryDecryptCodeCtx` are unmodified. -/
theorem mkCliHrmContracts_clean {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hwire : WireSatisfiesModule pl)
    (inp : Inputs) (Q0 : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hhrm_load : LoadedCtx ⊢ CliHrmLoadedCtx pl)
    (hhinit_load : LoadedCtx ⊢ CliHandshakeInitCodeCtx pl)
    (htry_load : LoadedCtx ⊢ CliTryDecryptCodeCtx pl)
    (hproto : CliExtProtocol (mutantOnExit Q0) pl
      (mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord)
      (mutantM hfull sp0 inp Q0 phdrAddr phnum γ)
      realCrypto.F realPqxdhPrims.K pops (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)))
    (hs : CliExtStoresSpqr (mutantOnExit Q0) pl
      (mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord)
      (mutantM hfull sp0 inp Q0 phdrAddr phnum γ)
      realCrypto.F realPqxdhPrims.K pops sops (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)))
    (hdom1 : hops.initDom = handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops := by rfl)
    (hev1 : hops.initEval = handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops := by rfl)
    (hdom2 : hops.decPrekeyDom = handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops := by rfl)
    (hev2 : hops.decPrekeyEval = handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops := by rfl)
    (hdom3 : hops.encDom = ratchetEncFullDom realCrypto.F realPqxdhPrims.K pops sops := by rfl)
    (hev3 : hops.encEval = ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops := by rfl)
    (hdom4 : hops.decSignalDom = ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops := by rfl)
    (hev4 : hops.decSignalEval = ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops := by rfl)
    (hinitP : handshakeInitPhys pops sops ≤ hops.initPhys := by exact Nat.le_refl _)
    (hinitS : handshakeInitSlots pops sops ≤ hops.initSlots := by exact Nat.le_refl _)
    (hdecP : ∀ n, handshakeDecPrekeyPhys pops sops n ≤ hops.hrmPhys n := by
      intro _; exact Nat.le_max_left _ _)
    (hdecS : ∀ n, handshakeDecPrekeySlots pops sops n ≤ hops.hrmSlots n := by
      intro _; exact Nat.le_max_left _ _)
    (hrtP : ∀ n, ratchetPhys pops sops n ≤ hops.hrmPhys n := by
      intro _; exact Nat.le_max_right _ _)
    (hrtS : ∀ n, ratchetSlots pops sops n ≤ hops.hrmSlots n := by
      intro _; exact Nat.le_max_right _ _)
    (hstk : hops.hrmStack = hrmStackMax pops sops := by rfl)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    CliHrmContracts (mutantOnExit Q0) pl
      (mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord)
      (mutantM hfull sp0 inp Q0 phdrAddr phnum γ) hops
      (CliAbortRunEnv (mutantAbortTid pl Q0 tdataBytes)) := by
  let m := mutantM hfull sp0 inp Q0 phdrAddr phnum γ
  let mainCtx := mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord
  let hplStart := cliStartupPlacement_of_full hfull
  let abortTidEnv := mutantAbortTid pl Q0 tdataBytes
  have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_loaded hnp_load
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hhrm_ctx : mainCtx ⊢ CliHrmLoadedCtx pl := mainCtx_to_loaded hhrm_load
  have hhinit_ctx : mainCtx ⊢ CliHandshakeInitCodeCtx pl := mainCtx_to_loaded hhinit_load
  have htry_ctx : mainCtx ⊢ CliTryDecryptCodeCtx pl := mainCtx_to_loaded htry_load
  obtain ⟨hstk_init, hstk_dec, hstk_rt⟩ := hrmStack_bounds m pops sops
  rw [← hstk] at hstk_init hstk_dec hstk_rt
  have hpool_hs :=
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface
        hfull.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm hwire
        hhrm_ctx (nonProtocol_to_wire hnp) (nonProtocol_to_runtime hnp) hm_ctx)
      (cliShaHwStorageInv pl) hplStart.cliAll.hrm hwire
      (nonProtocol_to_wire hnp) (nonProtocol_to_runtime hnp)
  have hpool_rt :=
    LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
      (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
        hfull.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm
        hhrm_ctx (nonProtocol_to_runtime hnp) hm_ctx)
      (cliShaHwStorageInv pl)
  have hhs_c := LibsignalBinary.Proofs.Cli.Handshake.cliHandshakeContracts_ok m hpool_hs
    realCrypto.F realPqxdhPrims.K pops sops hops (CliAbortRunEnv abortTidEnv)
    hplStart.cliAll.hrm hfull.ndef_memcpy hhrm_ctx hhinit_ctx htry_ctx hm_ctx hproto hs
    (cliAbortRunEnv_with_fsEntries abortTidEnv) hdom1 hdom2 hev1 hev2
    hinitP hinitS hstk_init hdecP hdecS hstk_dec hevict hcommit hmlkem
  have hrt_c := LibsignalBinary.Proofs.Cli.Ratchet.cliRatchetContracts_ok m hpool_rt
    realCrypto.F realPqxdhPrims.K pops sops hops (CliAbortRunEnv abortTidEnv)
    hplStart.cliAll.hrm hfull.ndef_memcpy hhrm_ctx htry_ctx hm_ctx hproto hs
    (cliAbortRunEnv_with_fsEntries abortTidEnv) hdom3 hdom4 hev3 hev4 hrtP hrtS hstk_rt
    hevict hcommit hmlkem
  exact ⟨hhs_c.initiate_ok, hhs_c.decrypt_prekey_ok, hrt_c.encrypt_ok, hrt_c.decrypt_signal_ok⟩

/-! ## 4. Generic Whole-Process Mutant Execution Drivers -/

/-- Lowest-level whole-process `_start → __init_libc → .init_array → main → .fini_array → exit`
driver for arbitrary `(runDom, runEval, runPhys, runSlots, runStack)` and `MutantCliStartupPlacement`
(covers both full `MainRun.cli_run_ok` / `cli_run_with_ok` and stripped `MainCalleeDeps` carriers
such as `Natural/Bug39`). -/
theorem cli_mutant_exec_runsTo_raw {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hplMut : MutantCliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State},
      ElfImage.loadState elf inputs = Except.ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hcore : LoadedCtx ⊢ LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcli : LoadedCtx ⊢ CliAllLoadedCtx pl)
    (hwrite : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (inp : Inputs) (cmd : Cmd) (v : ValidCliArgv)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (coins stdinBs : List (BitVec 8))
    (hinp_argv : inp.argv = cmd.argv) (hv_raw : v.rawArgs = cmd.argv)
    (haddr_eq : v.addrBytes = cmdAddrBytes cmd)
    (hcall_eq : v.toCallVal rName rDev = cmdToCallVal cmd rName rDev)
    (heff_eq : validEffInput v stdinBs = cmdEffInput cmd stdinBs)
    (hstdin_eq : inp.stdin = stdinBs)
    (hascii : ∀ a ∈ cmd.argv, CryptoVerification.SignalSession.PrintableAsciiArg a)
    (hfit : CryptoVerification.SignalSession.ArgvFitsInitialStack cmd.argv)
    (hparse_addr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) = some (rName, rDev))
    (hdirs : ∀ d ∈ inp.dirs, CryptoVerification.SignalSession.LoadablePath d)
    (hfiles : ∀ f ∈ inp.files, LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f)
    (hcoins_ent : (initFsState (cliProcessInputs inp)).entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) = some (.file coins))
    (hcap_coins : coins.length ≤ FILE_CAP)
    (hwin_v : validWithinStdinCap v stdinBs = true)
    (hnover_v : ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < stdinBs.length))
    (hwin_cmd : cmdWithinStdinCap cmd stdinBs = true)
    (hnover_cmd : ¬ (cmdIsSend cmd = true ∧ maxPlaintextBytes < stdinBs.length))
    (runDom : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → Prop)
    (runEval : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (runPhys runSlots : Nat → Nat)
    (runStack : ∀ {onExit}, MallocngIface onExit pl → Nat)
    (hmain_phys : mainValidPhys runPhys stdinBs.length ≤ 2 ^ 30)
    (hmain_slots : mainValidSlots runSlots stdinBs.length ≤ 130800)
    (hpre_exec : cliExecPre runDom runEval cmd
      (initFsState (cliProcessInputs inp)).entries coins stdinBs)
    (hmain_deps_mk :
      let fs0 := initFsState (cliProcessInputs inp)
      let oBug := cliExecEval runEval cmd fs0 coins stdinBs
      let Q0 : Outcome → Prop := (· = oBug)
      ∀ (s0 : State) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := mutantMkMallocngGib2 hplMut s0.sp inp Q0 phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp
          phdrAddr entryAddr (mutantTp pl) phnum lseFlag featWord
        mainStackNeed m (runStack m) ≤ 6283264 ∧
        MainCalleeDeps (mutantOnExit Q0) pl mainCtx m (BoundedRunDom runDom) runEval
          runPhys runSlots (runStack m) (CliAbortRunEnv (mutantAbortTid pl Q0 tdataBytes))) :
    let fs0 := initFsState (cliProcessInputs inp)
    let oBug := cliExecEval runEval cmd fs0 coins stdinBs
    CliRunsTo elf inp oBug ∧ cliRun elf inp = some oBug := by
  intro fs0 oBug
  have hascii_inp : ∀ a ∈ inp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [hinp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack inp.argv := by
    rw [hinp_argv]; exact hfit
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := by
    rw [haddr_eq]; exact hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match runEval fs0.entries (cmdToCallVal cmd rName rDev) {} (cmdEffInput cmd stdinBs) coins with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  refine cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := inp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut htls hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => hcarve hl)
    hcore (Entails.trans hcli cliAllLoadedCtx_to_mutantStartupCli)
    hwrite fun s0 hload γ lseFlag featWord _hnz => ?_
  let Q0 : Outcome → Prop := (· = oBug)
  let m := mutantMkMallocngGib2 hplMut s0.sp inp Q0 phdrAddr phnum γ
  let abortEnv := CliAbortEnv pl (mutantTp pl) tdataBytes
  let abortTidEnv := mutantAbortTid pl Q0 tdataBytes
  obtain ⟨hstk_ok, hmain_deps⟩ := hmain_deps_mk s0 γ lseFlag featWord
  let pairs := transparentArgvPairs (cliInputs0 inp)
  refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
      runDom runEval runPhys runSlots (runStack m) abortTidEnv (execveArgvPtr s0.sp) v pairs
      fs0.entries (some coins) stdinBs [] (2 ^ 30) 130800,
    t.2.2, emp,
    LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    hstk_ok,
    LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
      fs0.entries (some coins) stdinBs []
      (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
    ?_, ?_⟩
  · intro rb_in hx0 hx1
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
    have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
      rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
    have hinp_v : inp.argv = v.rawArgs := hinp_argv.trans hv_raw.symm
    have hplen : pairs.length = v.rawArgs.length := by
      dsimp only [pairs]; rw [transparentArgvPairs_cliInputs0_length inp, hinp_v]
    have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
        pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
      dsimp only [pairs] at hk ⊢
      exact (transparentArgvPairs_cliInputs0_snd inp k hk).trans
        (congrArg bytesOfString (list_getElem_congr hinp_v k
          (transparentArgvPairs_cliInputs0_length inp ▸ hk) hk'))
    have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
        coins.length ≤ FILE_CAP → validWithinStdinCap v stdinBs = true →
        ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < stdinBs.length) →
        runDom fs0.entries (v.toCallVal pn pd) {} (validEffInput v stdinBs) coins ∧
        (∀ st' out, runEval fs0.entries (v.toCallVal pn pd) {}
          (validEffInput v stdinBs) coins = .ok (st', out) →
          CommitStoresValid fs0.entries st') := by
      intro pn pd had hcf _ _
      have hEqP := Option.some.inj (hparse_v.symm.trans had)
      rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
      rw [hcall_eq, heff_eq]
      exact hpre_exec rName rDev hparse_addr hcf hwin_cmd hnover_cmd
    have hascii_v : ∀ a ∈ v.rawArgs, CryptoVerification.SignalSession.PrintableAsciiArg a := by
      rw [hv_raw]; exact hascii
    have hfit_v : CryptoVerification.SignalSession.ArgvFitsInitialStack v.rawArgs := by
      rw [hv_raw]; exact hfit
    rw [sepConj_emp]
    dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
      CliMainSpatialPre, VaGranularity.initSupply]
    refine pure_sepConj_intro_left
      ⟨hx0, hx1, hplen, hpbs, hascii_v, hfit_v, htail_bnd, hcoins_ent, hmain_phys, hmain_slots,
        hpre_v⟩ ?_
    have hab_al : (if t.2.2 then abortEnv else emp) ⊢
        (match parseCliAddress uuidTryParse v.addrBytes with
         | some (pn, pd) =>
           if coins.length ≤ FILE_CAP ∧ validWithinStdinCap v stdinBs = true ∧
              ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < stdinBs.length) ∧
              (runEval fs0.entries (v.toCallVal pn pd) {}
                (validEffInput v stdinBs) coins).isPanic
             then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
         | none => emp) := by
      rw [hparse_v]; dsimp only; rw [hcall_eq, heff_eq]
      cases hre : runEval fs0.entries (cmdToCallVal cmd rName rDev) {}
          (cmdEffInput cmd stdinBs) coins with
      | panic =>
        have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
        have ho : oBug = .aborted := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap_coins, hwin_cmd, hnover_cmd, and_self, ↓reduceIte, hre]
        rw [ht2]; simp only [hcap_coins, hwin_v, hnover_v, true_and, ↓reduceIte, HrmEval.isPanic]
        exact pure_sepConj_intro_left ho.symm Entails.rfl
      | err =>
        have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
        rw [ht2]; simp only [HrmEval.isPanic, Bool.false_eq_true, and_false, ↓reduceIte]
        exact Entails.rfl
      | ok _ =>
        have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
        rw [ht2]; simp only [HrmEval.isPanic, Bool.false_eq_true, and_false, ↓reduceIte]
        exact Entails.rfl
    have hstdin_rw : AtomSep.stdinStream inp.stdin = AtomSep.stdinStream stdinBs :=
      congrArg AtomSep.stdinStream hstdin_eq
    refine Entails.trans (sepConj_mono (Entails.trans (by
        rw [hstdin_rw]; sep_cancel : _ ⊢
      LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
        LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn pl 1#64 0 ∗
        AtomSep.stdinStream stdinBs ∗
        LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv pl ∗
        LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit pl ∗ AtomSep.fdCredit 1 ∗
        fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
      (by
        sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init pl]
        dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn pl 1#64 0 ∗
          AtomSep.stdinStream stdinBs ∗ CliHwStorageInv pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
    dsimp only [abortEnv, abortTidEnv, mutantAbortTid, CliAbortTidEnv]
    repeat rw [AtomSep.sepConj_assoc]
    exact Entails.rfl
  · intro _ rb_out _ _ _
    have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
    dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
    unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
    dsimp only [Option.getD, List.nil_append]
    rw [hparse_v]
    simp only [hcap_coins, hwin_v, hnover_v, and_self, ↓reduceDIte, ↓reduceIte]
    rw [hcall_eq, heff_eq]
    cases hre : runEval fs0.entries (cmdToCallVal cmd rName rDev) {}
        (cmdEffInput cmd stdinBs) coins with
    | panic =>
      have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
      rw [ht2]; simp only [↓reduceIte]
      exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim _)
    | err =>
      have ht : t = ([], fs0.entries, false) := by dsimp only [t]; rw [hre]
      have ho : oBug = .exited 1 [] (fsView fs0) := by
        dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
        simp only [hcap_coins, hwin_cmd, hnover_cmd, and_self, ↓reduceIte, hre]
      rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜(2 ^ 30) - mainValidPhys runPhys stdinBs.length ≤ pa' ∧
          130800 - mainValidSlots runSlots stdinBs.length ≤ sa' ∧
          rb_out.x0 = 1#64⌝ ∗
        (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
        refine Entails.trans ?_ (sepExists_intro _ 1)
        refine pure_sepConj_intro_left ⟨by decide, hr0, ?_⟩ Entails.rfl
        rw [LibsignalBinary.Proofs.Cli.MainExecStartup2.fsView_eq_of_entries_eq (fs2 := fs0) rfl]
        exact ho.symm
    | ok val =>
      rcases val with ⟨st', out⟩
      have ht : t = (out, commitStoresEntries fs0.entries st', false) := by dsimp only [t]; rw [hre]
      have ho : oBug = .exited 0 out
          (fsView { fs0 with entries := commitStoresEntries fs0.entries st' }) := by
        dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
        simp only [hcap_coins, hwin_cmd, hnover_cmd, and_self, ↓reduceIte, hre]
      rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜(2 ^ 30) - mainValidPhys runPhys stdinBs.length ≤ pa' ∧
          130800 - mainValidSlots runSlots stdinBs.length ≤ sa' ∧
          rb_out.x0 = 0#64⌝ ∗
        (stdoutStream out ∗ stderrStream [] ∗
          fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
        refine Entails.trans ?_ (sepExists_intro _ 0)
        refine pure_sepConj_intro_left ⟨by decide, hr0, ?_⟩ Entails.rfl
        rw [LibsignalBinary.Proofs.Cli.MainExecStartup2.fsView_eq_of_entries_eq
          (fs2 := { fs0 with entries := commitStoresEntries fs0.entries st' }) rfl]
        exact ho.symm

private theorem mkMainCalleeDeps_std {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (inp : Inputs) (Q0 : Outcome → Prop) (s0 : State) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrmStk : Nat)
    (hhrmStk : hops.hrmStack = hrmStk)
    (hmain_stack : 143152 + pops.callStack + hrmStk ≤ 6283264)
    {runDom : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → Prop}
    {runEval : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8))}
    (hleaf : CliMainRunLeafDeps (mutantOnExit Q0) pl
      (mutantMainCtx hfull LoadedCtx s0.sp inp Q0 phdrAddr phnum γ lseFlag featWord)
      (mutantM hfull s0.sp inp Q0 phdrAddr phnum γ))
    (hrun :
      let m := mutantM hfull s0.sp inp Q0 phdrAddr phnum γ
      let mainCtx := mutantMainCtx hfull LoadedCtx s0.sp inp Q0 phdrAddr phnum γ lseFlag featWord
      (mainCtx ⊢ CliAllLoadedCtx pl) →
      (mainCtx ⊢ LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx pl) →
      (mainCtx ⊢ m.Ctx) →
      ∀ sr cp sp ip np di df dt ent c st' inB tp' pa sa,
        AbiCallOk (mutantOnExit Q0) (pl.atomAddr LibsignalBinary.Proofs.Cli.HrmSpecs.cliRunAtom.id) mainCtx
          (LibsignalBinary.Proofs.Cli.HrmSpecs.cliRunSpec m (BoundedRunDom runDom) runEval
            (cliRunPhys pops hops) (cliRunSlots pops hops) (cliRunStack m pops hops)
            (CliAbortRunEnv (mutantAbortTid pl Q0 tdataBytes))
            sr cp sp ip np di df dt ent c st' inB tp' pa sa)) :
    let m := mutantMkMallocngGib2 (mutantCliStartupPlacement_of_full hfull) s0.sp inp Q0 phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp
      phdrAddr entryAddr (mutantTp pl) phnum lseFlag featWord
    mainStackNeed m (cliRunStack m pops hops) ≤ 6283264 ∧
    MainCalleeDeps (mutantOnExit Q0) pl mainCtx m (BoundedRunDom runDom) runEval
      (cliRunPhys pops hops) (cliRunSlots pops hops) (cliRunStack m pops hops)
      (CliAbortRunEnv (mutantAbortTid pl Q0 tdataBytes)) := by
  let hplStart := cliStartupPlacement_of_full hfull
  let m := mutantM hfull s0.sp inp Q0 phdrAddr phnum γ
  let mainCtx := mutantMainCtx hfull LoadedCtx s0.sp inp Q0 phdrAddr phnum γ lseFlag featWord
  have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_loaded hnp_load
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := nonProtocol_to_cliAll hnp
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  refine ⟨?_, {
      placement := hplStart.cliAll, loadedCtx := hcli_ctx,
      mainCode := Entails.trans (nonProtocol_to_core hnp)
        (by unfold LibsignalCliCoreLoaded LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel),
      runtime := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies hfull.runtime,
      runtimeCtx := nonProtocol_to_runtime hnp, mallocCtx := hm_ctx,
      address_ok := hleaf.cli_address_ok,
      run_ok := hrun hcli_ctx (nonProtocol_to_runtime hnp) hm_ctx }⟩
  change mainStackNeed m (cliRunStack m pops hops) ≤ 6283264
  unfold mainStackNeed cliRunStack
  have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
  rw [hhrmStk]; omega

/-- Standard whole-process driver using `MainRun.cli_run_ok` (for `cliRunDom`/`cliRunEval`). -/
theorem cli_mutant_exec_runsTo {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hc : MutantCliCarve elf pl entryAddr phdrAddr tdataVaddr phnum tlsIdx phdrBytes tdataBytes
      LoadedCtx WritableInit)
    (inp : Inputs) (cmd : Cmd) (v : ValidCliArgv)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (coins stdinBs : List (BitVec 8))
    (hinp_argv : inp.argv = cmd.argv) (hv_raw : v.rawArgs = cmd.argv)
    (haddr_eq : v.addrBytes = cmdAddrBytes cmd)
    (hcall_eq : v.toCallVal rName rDev = cmdToCallVal cmd rName rDev)
    (heff_eq : validEffInput v stdinBs = cmdEffInput cmd stdinBs)
    (hstdin_eq : inp.stdin = stdinBs)
    (hascii : ∀ a ∈ cmd.argv, CryptoVerification.SignalSession.PrintableAsciiArg a)
    (hfit : CryptoVerification.SignalSession.ArgvFitsInitialStack cmd.argv)
    (hparse_addr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) = some (rName, rDev))
    (hdirs : ∀ d ∈ inp.dirs, CryptoVerification.SignalSession.LoadablePath d)
    (hfiles : ∀ f ∈ inp.files, LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f)
    (hcoins_ent : (initFsState (cliProcessInputs inp)).entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) = some (.file coins))
    (hcap_coins : coins.length ≤ FILE_CAP)
    (hwin_v : validWithinStdinCap v stdinBs = true)
    (hnover_v : ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < stdinBs.length))
    (hwin_cmd : cmdWithinStdinCap cmd stdinBs = true)
    (hnover_cmd : ¬ (cmdIsSend cmd = true ∧ maxPlaintextBytes < stdinBs.length))
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrmStk : Nat)
    (hhrmStk : hops.hrmStack = hrmStk)
    (hmain_phys : mainValidPhys (cliRunPhys pops hops) stdinBs.length ≤ 2 ^ 30)
    (hmain_slots : mainValidSlots (cliRunSlots pops hops) stdinBs.length ≤ 130800)
    (hmain_stack : 143152 + pops.callStack + hrmStk ≤ 6283264)
    (hpre_exec : cliExecPre (cliRunDom hops) (cliRunEval hops) cmd
      (initFsState (cliProcessInputs inp)).entries coins stdinBs)
    (hdeps_mk : MutantCliDeps hc.full phdrAddr phnum tdataBytes LoadedCtx inp
      (cliExecEval (cliRunEval hops) cmd (initFsState (cliProcessInputs inp)) coins stdinBs)
      pops hops)
    (htfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : pops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec := by rfl)
    (hpksm : pops.allowPksmTryFrom := by trivial) :
    let oBug := cliExecEval (cliRunEval hops) cmd (initFsState (cliProcessInputs inp)) coins stdinBs
    CliRunsTo elf inp oBug ∧ cliRun elf inp = some oBug :=
  cli_mutant_exec_runsTo_raw hc.wf hc.entry hc.phdr hc.phent hc.phnum_eq hc.brk
    (mutantCliStartupPlacement_of_full hc.full) hc.tls hc.carve
    (nonProtocol_to_core hc.np_load) (nonProtocol_to_cliAll hc.np_load) hc.write
    inp cmd v rName rDev coins stdinBs hinp_argv hv_raw haddr_eq hcall_eq heff_eq hstdin_eq
    hascii hfit hparse_addr hdirs hfiles hcoins_ent hcap_coins
    hwin_v hnover_v hwin_cmd hnover_cmd
    (cliRunDom hops) (cliRunEval hops) (cliRunPhys pops hops) (cliRunSlots pops hops)
    (fun m => cliRunStack m pops hops) hmain_phys hmain_slots hpre_exec
    fun s0 γ lseFlag featWord =>
      let ⟨hproto, hleaf, hrm⟩ := hdeps_mk s0 γ lseFlag featWord
      mkMainCalleeDeps_std hc.full hc.np_load inp _ s0 γ lseFlag featWord pops hops hrmStk
        hhrmStk hmain_stack hleaf fun hcli hrt hm sr cp sp ip np di df dt ent c st' inB tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok _ pops hops hproto hleaf hrm
            (cliStartupPlacement_of_full hc.full).cliAll hcli hrt hm
            sr cp sp ip np di df dt ent c st' inB tp' pa sa htfDom htfEval hpksm

/-- Standard whole-process driver using `MainRun.cli_run_with_ok` (for custom `signalMsgTryFromEval`
such as `Synthetic/Bug13`). -/
theorem cli_mutant_exec_with_runsTo {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hc : MutantCliCarve elf pl entryAddr phdrAddr tdataVaddr phnum tlsIdx phdrBytes tdataBytes
      LoadedCtx WritableInit)
    (inp : Inputs) (cmd : Cmd) (v : ValidCliArgv)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (coins stdinBs : List (BitVec 8))
    (hinp_argv : inp.argv = cmd.argv) (hv_raw : v.rawArgs = cmd.argv)
    (haddr_eq : v.addrBytes = cmdAddrBytes cmd)
    (hcall_eq : v.toCallVal rName rDev = cmdToCallVal cmd rName rDev)
    (heff_eq : validEffInput v stdinBs = cmdEffInput cmd stdinBs)
    (hstdin_eq : inp.stdin = stdinBs)
    (hascii : ∀ a ∈ cmd.argv, CryptoVerification.SignalSession.PrintableAsciiArg a)
    (hfit : CryptoVerification.SignalSession.ArgvFitsInitialStack cmd.argv)
    (hparse_addr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) = some (rName, rDev))
    (hdirs : ∀ d ∈ inp.dirs, CryptoVerification.SignalSession.LoadablePath d)
    (hfiles : ∀ f ∈ inp.files, LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f)
    (hcoins_ent : (initFsState (cliProcessInputs inp)).entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) = some (.file coins))
    (hcap_coins : coins.length ≤ FILE_CAP)
    (hwin_v : validWithinStdinCap v stdinBs = true)
    (hnover_v : ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < stdinBs.length))
    (hwin_cmd : cmdWithinStdinCap cmd stdinBs = true)
    (hnover_cmd : ¬ (cmdIsSend cmd = true ∧ maxPlaintextBytes < stdinBs.length))
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrmStk : Nat)
    (hhrmStk : hops.hrmStack = hrmStk)
    (hmain_phys : mainValidPhys (cliRunPhys pops hops) stdinBs.length ≤ 2 ^ 30)
    (hmain_slots : mainValidSlots (cliRunSlots pops hops) stdinBs.length ≤ 130800)
    (hmain_stack : 143152 + pops.callStack + hrmStk ≤ 6283264)
    (hpre_exec : cliExecPre (cliRunDomWith pops hops) (cliRunEvalWith pops hops) cmd
      (initFsState (cliProcessInputs inp)).entries coins stdinBs)
    (hdeps_mk : MutantCliDeps hc.full phdrAddr phnum tdataBytes LoadedCtx inp
      (cliExecEval (cliRunEvalWith pops hops) cmd (initFsState (cliProcessInputs inp)) coins stdinBs)
      pops hops) :
    let oBug := cliExecEval (cliRunEvalWith pops hops) cmd
      (initFsState (cliProcessInputs inp)) coins stdinBs
    CliRunsTo elf inp oBug ∧ cliRun elf inp = some oBug :=
  cli_mutant_exec_runsTo_raw hc.wf hc.entry hc.phdr hc.phent hc.phnum_eq hc.brk
    (mutantCliStartupPlacement_of_full hc.full) hc.tls hc.carve
    (nonProtocol_to_core hc.np_load) (nonProtocol_to_cliAll hc.np_load) hc.write
    inp cmd v rName rDev coins stdinBs hinp_argv hv_raw haddr_eq hcall_eq heff_eq hstdin_eq
    hascii hfit hparse_addr hdirs hfiles hcoins_ent hcap_coins
    hwin_v hnover_v hwin_cmd hnover_cmd
    (cliRunDomWith pops hops) (cliRunEvalWith pops hops)
    (cliRunPhys pops hops) (cliRunSlots pops hops)
    (fun m => cliRunStack m pops hops) hmain_phys hmain_slots hpre_exec
    fun s0 γ lseFlag featWord =>
      let ⟨hproto, hleaf, hrm⟩ := hdeps_mk s0 γ lseFlag featWord
      mkMainCalleeDeps_std hc.full hc.np_load inp _ s0 γ lseFlag featWord pops hops hrmStk
        hhrmStk hmain_stack hleaf fun hcli hrt hm sr cp sp ip np di df dt ent c st' inB tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_with_ok _ pops hops hproto hleaf hrm
            (cliStartupPlacement_of_full hc.full).cliAll hcli hrt hm
            sr cp sp ip np di df dt ent c st' inB tp' pa sa

/-- Turnkey whole-process `init` execution driver for `pqInitInputs realPEParams st bundle tInit`. -/
theorem cli_mutant_init_runsTo {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hc : MutantCliCarve elf pl entryAddr phdrAddr tdataVaddr phnum tlsIdx phdrBytes tdataBytes
      LoadedCtx WritableInit)
    (st : PqParty) (hparty : st.party = .A) (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (bundle : PreKeyBundleFields) (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrmStk : Nat)
    (hhrmStk : hops.hrmStack = hrmStk)
    (hmain_phys : mainValidPhys (cliRunPhys pops hops) 0 ≤ 2 ^ 30)
    (hmain_slots : mainValidSlots (cliRunSlots pops hops) 0 ≤ 130800)
    (hmain_stack : 143152 + pops.callStack + hrmStk ≤ 6283264)
    (hpre_exec :
      let inp := pqInitInputs realPEParams st bundle tInit
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.init (partyAddress .B) bundleDir)
        (initFsState (cliProcessInputs inp)).entries tInit.toList [])
    (hdeps_mk :
      let inp := pqInitInputs realPEParams st bundle tInit
      let oBug := cliExecEval (cliRunEval hops) (.init (partyAddress .B) bundleDir)
        (initFsState (cliProcessInputs inp)) tInit.toList []
      MutantCliDeps hc.full phdrAddr phnum tdataBytes LoadedCtx inp oBug pops hops)
    (htfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : pops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec := by rfl)
    (hpksm : pops.allowPksmTryFrom := by trivial) :
    let inp := pqInitInputs realPEParams st bundle tInit
    let oBug := cliExecEval (cliRunEval hops) (.init (partyAddress .B) bundleDir)
      (initFsState (cliProcessInputs inp)) tInit.toList []
    CliRunsTo elf inp oBug ∧ cliRun elf inp = some oBug := by
  let inp := pqInitInputs realPEParams st bundle tInit
  let cmd : Cmd := .init (partyAddress .B) bundleDir
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let v : ValidCliArgv := .init (partyAddress .B).text bundleDir
  have hinp_eq : inp = CryptoVerification.SignalSession.pqInputs realPEParams st cmd
      ((CryptoVerification.SignalSession.publicBundleOf bundle).files bundleDir)
      tInit.toList [] := by unfold inp pqInitInputs; rw [hparty]; rfl
  have hpair := validAddressPair_partyAddress
  obtain ⟨hascii, hfit, hparse_addr⟩ :=
    pqCmd_argv_valid_for (validCliAddress_of_pair hpair .B) cmd (Or.inl rfl)
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hdirs : ∀ d ∈ inp.dirs, CryptoVerification.SignalSession.LoadablePath d := by
    rw [hinp_eq]; exact pqInputs_dirs_loadable realPEParams st cmd _ tInit.toList [] (by decide)
  have hfiles : ∀ f ∈ inp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqInitInputsFor_partyAddress realPEParams st bundle tInit
    change ∀ f ∈ (pqInitInputs realPEParams st bundle tInit).files, _
    rw [← hEq]; unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInitInputsFor; rw [hparty]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (publicBundle_files_loadable bundle)
      (by simp [tInit.toList_length]; decide) []
  have hcoins_ent : (initFsState (cliProcessInputs inp)).entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) = some (.file tInit.toList) := by
    have hEq := pqInitInputsFor_partyAddress realPEParams st bundle tInit
    dsimp only [inp]; rw [← hEq]
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInitInputsFor; rw [hparty]
    exact pqInputsFor_coins_entry realPEParams hpair st cmd (bundleFilesFlat_publicBundle bundle)
      tInit.toList []
  exact cli_mutant_exec_runsTo hc inp cmd v rName rDev tInit.toList []
    (by rw [hinp_eq]; rfl) rfl rfl rfl rfl rfl
    hascii hfit hparse_addr hdirs hfiles hcoins_ent
    (by simp [tInit.toList_length, FILE_CAP]; decide) rfl (by decide) rfl (by decide)
    pops hops hrmStk hhrmStk hmain_phys hmain_slots hmain_stack hpre_exec hdeps_mk
    htfDom htfEval hpksm

/-- Turnkey whole-process `send` execution driver for `pqSendInputs realPEParams st pt seed`. -/
theorem cli_mutant_send_runsTo {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hc : MutantCliCarve elf pl entryAddr phdrAddr tdataVaddr phnum tlsIdx phdrBytes tdataBytes
      LoadedCtx WritableInit)
    (st : PqParty) (hparty : st.party = .A) (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (pt : List (BitVec 8)) (hpt_le : pt.length ≤ maxPlaintextBytes)
    (seed : List.Vector (BitVec 8) 64)
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrmStk : Nat)
    (hhrmStk : hops.hrmStack = hrmStk)
    (hmain_phys : mainValidPhys (cliRunPhys pops hops) pt.length ≤ 2 ^ 30)
    (hmain_slots : mainValidSlots (cliRunSlots pops hops) pt.length ≤ 130800)
    (hmain_stack : 143152 + pops.callStack + hrmStk ≤ 6283264)
    (hpre_exec :
      let inp := pqSendInputs realPEParams st pt seed
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.send (partyAddress .B))
        (initFsState (cliProcessInputs inp)).entries seed.toList pt)
    (hdeps_mk :
      let inp := pqSendInputs realPEParams st pt seed
      let oBug := cliExecEval (cliRunEval hops) (.send (partyAddress .B))
        (initFsState (cliProcessInputs inp)) seed.toList pt
      MutantCliDeps hc.full phdrAddr phnum tdataBytes LoadedCtx inp oBug pops hops)
    (htfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : pops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec := by rfl)
    (hpksm : pops.allowPksmTryFrom := by trivial) :
    let inp := pqSendInputs realPEParams st pt seed
    let oBug := cliExecEval (cliRunEval hops) (.send (partyAddress .B))
      (initFsState (cliProcessInputs inp)) seed.toList pt
    CliRunsTo elf inp oBug ∧ cliRun elf inp = some oBug := by
  let inp := pqSendInputs realPEParams st pt seed
  let cmd : Cmd := .send (partyAddress .B)
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let v : ValidCliArgv := .send (partyAddress .B).text
  have hinp_eq : inp = CryptoVerification.SignalSession.pqInputs realPEParams st cmd []
      seed.toList pt := by unfold inp pqSendInputs; rw [hparty]; rfl
  have hpair := validAddressPair_partyAddress
  obtain ⟨hascii, hfit, hparse_addr⟩ :=
    pqCmd_argv_valid_for (validCliAddress_of_pair hpair .B) cmd (Or.inr (Or.inl rfl))
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hdirs : ∀ d ∈ inp.dirs, CryptoVerification.SignalSession.LoadablePath d := by
    rw [hinp_eq]
    exact pqInputs_dirs_loadable realPEParams st cmd [] seed.toList pt (by intro _ h; cases h)
  have hfiles : ∀ f ∈ inp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqSendInputsFor_partyAddress realPEParams st pt seed
    change ∀ f ∈ (pqSendInputs realPEParams st pt seed).files, _
    rw [← hEq]; unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor; rw [hparty]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h) (by simp) pt
  have hcoins_ent : (initFsState (cliProcessInputs inp)).entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) = some (.file seed.toList) := by
    have hEq := pqSendInputsFor_partyAddress realPEParams st pt seed
    dsimp only [inp]; rw [← hEq]
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor; rw [hparty]
    exact pqInputsFor_coins_entry realPEParams hpair st cmd (extra := [])
      (by intro _ h; cases h) seed.toList pt
  have hcap_le : pt.length ≤ LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP := by
    have : maxPlaintextBytes ≤ LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP := by decide
    omega
  have hmax_eq : MAX_SEND_PLAINTEXT = maxPlaintextBytes := rfl
  exact cli_mutant_exec_runsTo hc inp cmd v rName rDev seed.toList pt
    (by rw [hinp_eq]; rfl) rfl rfl rfl rfl rfl
    hascii hfit hparse_addr hdirs hfiles hcoins_ent (by simp [FILE_CAP])
    (by dsimp only [validWithinStdinCap, v]; exact decide_eq_true hcap_le)
    (by rw [hmax_eq]; intro ⟨_, hlt⟩; omega)
    (by dsimp only [cmdWithinStdinCap, cmd]; exact decide_eq_true hcap_le)
    (by intro ⟨_, hlt⟩; omega)
    pops hops hrmStk hhrmStk hmain_phys hmain_slots hmain_stack hpre_exec hdeps_mk
    htfDom htfEval hpksm

private theorem pqRecvInputs_valid_facts (st : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (stdinBs : List (BitVec 8)) (hcap : stdinBs.length ≤ stdinCapBytes) (rc : BitVec 256) :
    let inp := pqRecvInputs realPEParams st stdinBs rc
    let cmd : Cmd := .recv (partyAddress st.party.other)
    let rName := bytesOfString (partyAddress st.party.other).name
    let rDev := BitVec.ofNat 8 (partyAddress st.party.other).device
    let v : ValidCliArgv := .recv (partyAddress st.party.other).text
    (∀ a ∈ cmd.argv, CryptoVerification.SignalSession.PrintableAsciiArg a) ∧
    CryptoVerification.SignalSession.ArgvFitsInitialStack cmd.argv ∧
    parseCliAddress uuidTryParse (cmdAddrBytes cmd) = some (rName, rDev) ∧
    (∀ d ∈ inp.dirs, CryptoVerification.SignalSession.LoadablePath d) ∧
    (∀ f ∈ inp.files, LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f) ∧
    (initFsState (cliProcessInputs inp)).entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file (keyToBytes32 rc)) ∧
    (keyToBytes32 rc).length ≤ FILE_CAP ∧
    validWithinStdinCap v stdinBs = true ∧
    ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < stdinBs.length) ∧
    cmdWithinStdinCap cmd stdinBs = true ∧
    ¬ (cmdIsSend cmd = true ∧ maxPlaintextBytes < stdinBs.length) := by
  intro inp cmd rName rDev v
  have hpair := validAddressPair_partyAddress
  have haddr_p : LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty
      (partyAddress .A) (partyAddress .B) st.party.other = partyAddress st.party.other := by
    cases st.party <;> rfl
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for
    (validCliAddress_of_pair hpair st.party.other) cmd
    (Or.inr (Or.inr (by dsimp only [cmd]; rw [haddr_p])))
  have hparse_addr' : parseCliAddress uuidTryParse (cmdAddrBytes cmd) = some (rName, rDev) := by
    rw [haddr_p] at hparse_addr; exact hparse_addr
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hEq := pqRecvInputsFor_partyAddress realPEParams st stdinBs rc
  have hcap_eq : stdinCapBytes = LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP := rfl
  refine ⟨hascii, hfit, hparse_addr',
    pqInputs_dirs_loadable realPEParams st cmd [] (keyToBytes32 rc) stdinBs (by intro _ h; cases h),
    ?_, ?_, by simp [keyToBytes32, FILE_CAP],
    by dsimp only [validWithinStdinCap, v]; rw [← hcap_eq]; exact decide_eq_true hcap,
    by simp [validIsSend, v],
    by dsimp only [cmdWithinStdinCap, cmd]; exact decide_eq_true hcap,
    by simp [cmdIsSend, cmd]⟩
  · change ∀ f ∈ (pqRecvInputs realPEParams st stdinBs rc).files, _; rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by simp [keyToBytes32]) stdinBs
  · dsimp only [inp]; rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair st cmd (extra := [])
      (by intro _ h; cases h) (keyToBytes32 rc) stdinBs

/-- Turnkey whole-process `recv` execution driver for `pqRecvInputs realPEParams st stdinBs rc`
(parameterized over any party `st.party`, `.A` or `.B`). -/
theorem cli_mutant_recv_runsTo {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hc : MutantCliCarve elf pl entryAddr phdrAddr tdataVaddr phnum tlsIdx phdrBytes tdataBytes
      LoadedCtx WritableInit)
    (st : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (stdinBs : List (BitVec 8)) (hcap : stdinBs.length ≤ stdinCapBytes) (rc : BitVec 256)
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrmStk : Nat)
    (hhrmStk : hops.hrmStack = hrmStk)
    (hmain_phys : mainValidPhys (cliRunPhys pops hops) stdinBs.length ≤ 2 ^ 30)
    (hmain_slots : mainValidSlots (cliRunSlots pops hops) stdinBs.length ≤ 130800)
    (hmain_stack : 143152 + pops.callStack + hrmStk ≤ 6283264)
    (hpre_exec :
      let inp := pqRecvInputs realPEParams st stdinBs rc
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress st.party.other))
        (initFsState (cliProcessInputs inp)).entries (keyToBytes32 rc) stdinBs)
    (hdeps_mk :
      let inp := pqRecvInputs realPEParams st stdinBs rc
      let oBug := cliExecEval (cliRunEval hops) (.recv (partyAddress st.party.other))
        (initFsState (cliProcessInputs inp)) (keyToBytes32 rc) stdinBs
      MutantCliDeps hc.full phdrAddr phnum tdataBytes LoadedCtx inp oBug pops hops)
    (htfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : pops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec := by rfl)
    (hpksm : pops.allowPksmTryFrom := by trivial) :
    let inp := pqRecvInputs realPEParams st stdinBs rc
    let oBug := cliExecEval (cliRunEval hops) (.recv (partyAddress st.party.other))
      (initFsState (cliProcessInputs inp)) (keyToBytes32 rc) stdinBs
    CliRunsTo elf inp oBug ∧ cliRun elf inp = some oBug :=
  let ⟨hascii, hfit, hparse, hdirs, hfiles, hcoins, hcapC, hwinV, hnoverV, hwinC, hnoverC⟩ :=
    pqRecvInputs_valid_facts st hdom stdinBs hcap rc
  cli_mutant_exec_runsTo hc (pqRecvInputs realPEParams st stdinBs rc)
    (.recv (partyAddress st.party.other)) (.recv (partyAddress st.party.other).text)
    (bytesOfString (partyAddress st.party.other).name)
    (BitVec.ofNat 8 (partyAddress st.party.other).device) (keyToBytes32 rc) stdinBs
    rfl rfl rfl rfl rfl rfl hascii hfit hparse hdirs hfiles hcoins hcapC
    hwinV hnoverV hwinC hnoverC pops hops hrmStk hhrmStk hmain_phys hmain_slots hmain_stack
    hpre_exec hdeps_mk htfDom htfEval hpksm

/-- Turnkey whole-process `recv` execution driver using `MainRun.cli_run_with_ok`
(for custom `signalMsgTryFromEval` such as `Synthetic/Bug13`). -/
theorem cli_mutant_recv_with_runsTo {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hc : MutantCliCarve elf pl entryAddr phdrAddr tdataVaddr phnum tlsIdx phdrBytes tdataBytes
      LoadedCtx WritableInit)
    (st : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (stdinBs : List (BitVec 8)) (hcap : stdinBs.length ≤ stdinCapBytes) (rc : BitVec 256)
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrmStk : Nat)
    (hhrmStk : hops.hrmStack = hrmStk)
    (hmain_phys : mainValidPhys (cliRunPhys pops hops) stdinBs.length ≤ 2 ^ 30)
    (hmain_slots : mainValidSlots (cliRunSlots pops hops) stdinBs.length ≤ 130800)
    (hmain_stack : 143152 + pops.callStack + hrmStk ≤ 6283264)
    (hpre_exec :
      let inp := pqRecvInputs realPEParams st stdinBs rc
      cliExecPre (cliRunDomWith pops hops) (cliRunEvalWith pops hops)
        (.recv (partyAddress st.party.other))
        (initFsState (cliProcessInputs inp)).entries (keyToBytes32 rc) stdinBs)
    (hdeps_mk :
      let inp := pqRecvInputs realPEParams st stdinBs rc
      let oBug := cliExecEval (cliRunEvalWith pops hops) (.recv (partyAddress st.party.other))
        (initFsState (cliProcessInputs inp)) (keyToBytes32 rc) stdinBs
      MutantCliDeps hc.full phdrAddr phnum tdataBytes LoadedCtx inp oBug pops hops) :
    let inp := pqRecvInputs realPEParams st stdinBs rc
    let oBug := cliExecEval (cliRunEvalWith pops hops) (.recv (partyAddress st.party.other))
      (initFsState (cliProcessInputs inp)) (keyToBytes32 rc) stdinBs
    CliRunsTo elf inp oBug ∧ cliRun elf inp = some oBug :=
  let ⟨hascii, hfit, hparse, hdirs, hfiles, hcoins, hcapC, hwinV, hnoverV, hwinC, hnoverC⟩ :=
    pqRecvInputs_valid_facts st hdom stdinBs hcap rc
  cli_mutant_exec_with_runsTo hc (pqRecvInputs realPEParams st stdinBs rc)
    (.recv (partyAddress st.party.other)) (.recv (partyAddress st.party.other).text)
    (bytesOfString (partyAddress st.party.other).name)
    (BitVec.ofNat 8 (partyAddress st.party.other).device) (keyToBytes32 rc) stdinBs
    rfl rfl rfl rfl rfl rfl hascii hfit hparse hdirs hfiles hcoins hcapC
    hwinV hnoverV hwinC hnoverC pops hops hrmStk hhrmStk hmain_phys hmain_slots hmain_stack
    hpre_exec hdeps_mk

end BugInjection.Proofs.Computational.Synthetic.RunnerKit

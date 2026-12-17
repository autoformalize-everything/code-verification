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
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.Pqxdh3
import LibsignalBinary.Proofs.Protocol.Pqxdh4a
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.SynPqxdh.RefuteHelpers
import BugInjection.Proofs.Computational.SynPqxdh.CommonWitness
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17SpqrRecv
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17Witness
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17Carve

/-!
# Computational Disproof Carrier of `Natural/Bug17` (`natural-17-spqr-initial-min-version-v0-downgrade`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`natural-17-spqr-initial-min-version-v0-downgrade` (`initialize_bob_session` loads mutated
`cst16_off470Atom` with `min_version = Version::V0`, causing `spqr::v1::recv` to accept an empty
`pq_ratchet` with `key := none` and exit `0`, whereas clean `libsignal` rejects with exit `1`).

## Proof Structure
1. **Static ELF64 carving (`NaturalBug17Carve`):** carves `mutantCliElfBytes` against `natBug17Pl`,
   aliasing `Runtime → RustStd`, `Cli → MutantAtoms`, and `Protocol → MutantAtoms` overlapping atoms
   and projecting clean `CliHrmLoadedCtx`, `CliTryDecryptCodeCtx`, and mutated `cst16_off470Atom`.
2. **Patched machine-code contracts (`NaturalBug17InitBob`, `NaturalBug17SpqrRecv`):** proves
   `natBug17_initialize_bob_session_of_ctx_ok` (`min_version = V0`) and excuse-free
   `cli_spqr_recv_v0Downgrade_pool_of_nonProtocol` (accepting empty `pq_ratchet`).
3. **Whole-process execution (`MutantStartup` + `MainExec`):** drives
   `_start → __init_libc → .init_array → main → .fini_array → exit` on `natBug17RecvInp` with
   vacuous `initiate_ok` (`initDom := False`).
4. **Pure separation (`NaturalBug17Witness` + `RefuteHelpers`):** mutant exits `0` vs clean exit `1`,
   refuting `CliPqxdhElfCorrect` via Clause 4 (`recv` pre-key).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Natural.Bug17

open Arm64
open Arm64.Process (ProcessOutcome bytesOfString initFsState)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails VaGranularity emp stdoutStream stderrStream fsEntries
  false_elim pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (wirePrekey)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs fsView maxPlaintextBytes partyAddress
  realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Ed51Rep)
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  cryptoFullLoadedCtx_curve25519 cryptoFullLoadedCtx_mlkem
)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolExtRoCtx_to_mergedRo)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  ProtocolExtSupplement publicKeyIsCanonicalAtom publicKeyIsCanonicalSpec
)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (public_key_is_canonical_sym_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3 (pqxdh_accept_sym_of_ctx_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (sessionStateWithSenderChainStackNeed)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (smNewStackNeed signal_message_new_valid_sym_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP STDIN_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrRecvSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (spqrRecvSym)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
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
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge2 (validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval mainValidPhys_default_le mainValidSlots_default_le
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable pqInputsFor_coins_entry
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps hrmStack_bounds
  mkCliParseExtDeps mkCliStoresExtDeps mkCliExtStoresSpqr
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots
  cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets cliStoresSpqrOps
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_cryptoFull
  nonProtocol_to_protocolExtRo nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cli_spqr_initial_state_of_nonProtocol)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliProtocolExtCrypto_of_nonProtocol cliSpqrSendExtDeps_of_core
  cliSpqrSendPanicExtDeps_of_ckNext cli_ck_message_keys_of_ctx cli_ck_next_chain_key_of_ctx
  cli_mkg_generate_keys_of_ctx cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff protocolExtWire_of_loaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_handshake_keys_derive_of_ctx cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_kem_pub_key_len_of_nonProtocol
  cli_mkg_generate_keys_of_ctx cli_pksm_try_from_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_ratchet_consume_mk_of_ctxs cli_ratchet_find_recv_ck_of_ctx
  cli_root_key_create_chain_of_ctx cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol cli_session_record_serialize_of_nonProtocol
  cli_set_session_state_of_ctx cli_signal_msg_try_from_of_ctx cli_signal_msg_verify_mac_of_ctx
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.SynPqxdh.RefuteHelpers (
  binaryRefinementRefuted_of_recv_prekey_ne
)
open BugInjection.Proofs.Computational.SynPqxdh.CommonWitness (
  synStB0 synStB0_in_domain synX
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob (
  natBug17SpqrInitB2A natBug17_initialize_bob_session_of_ctx_ok
  natBug17_spqr_initial_state_b2a_v0_of_nonProtocol
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17SpqrRecv (
  cli_spqr_recv_v0Downgrade_pool_of_nonProtocol spqr_recv_v0Downgrade_not_panic
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17Witness (
  natBug17Hops natBug17HrmStack natBug17Msg natBug17Msg_bytes_le_cap natBug17Msg_inner_lt
  natBug17ProtocolOps natBug17Rc natBug17RecvInp natBug17RecvInp_argv natBug17_recv_exec
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17Carve (
  natBug17FullPlacement natBug17LoadedCtx natBug17Pl natBug17TlsLayout natBug17WritableInit
  natBug17_carve_static natBug17_ckMsgKeys_ok natBug17_ckNext_ok natBug17_cliHrm_loaded_ok
  natBug17_cliStoresDirPut_ok natBug17_cliTryDecrypt_loaded_ok natBug17_codecs_ok
  natBug17_consumeMk_ok natBug17_derive_ok natBug17_edwardsTorsionFree_ok
  natBug17_findRecvChain_ok natBug17_initBobCode_loaded_ok natBug17_mkgGen_ok
  natBug17_nonProtocol_loaded_ok natBug17_parse_ok natBug17_pqxdhAccept_ok natBug17_pqxdhCanon_ok
  natBug17_protocolCodecsCore_ok natBug17_protocolCoreSubCtxs_ok natBug17_protocolSession_ok
  natBug17_ratchetPanicLoc_ok natBug17_ro470_loaded_ok
  natBug17_ro490_loaded_ok natBug17_rootKeyCreateChain_ok natBug17_sessionSerialize_ok
  natBug17_setSessionState_ok natBug17_writable_ok
)

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private theorem cliExtProtocol_replace_trPqrValid
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {ops : CliProtocolModelOps} {abortPre : SepProp} {v0 : List (BitVec 8) → Prop}
    (h : CliExtProtocol onExit pl ctx m F K { ops with trPqrValid := v0 } abortPre)
    (hrecv : ∀ stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa,
      AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
        (spqrRecvSpec F K ops.trPqrValid ops.spqrRecvTerminates m.Heap m.Block stPtr msgPtr sretPtr
          dqSt dqMsg stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
          ops.spqrRecvPhys ops.spqrRecvSlots ops.callStack))
    (hno_exc : ¬ ops.allowSampleNttExcuse) :
    CliExtProtocol onExit pl ctx m F K ops abortPre :=
  { h with spqr_recv_ok := fun _ => hrecv, spqr_recv_stuck := fun he => False.elim (hno_exc he) }

private theorem natBug17_pqxdhCanon_pl :
    LibsignalBinary.Proofs.Protocol.Placement.ProtocolPqxdhCanonPlacement natBug17Pl := {}

set_option maxRecDepth 4096 in
private theorem natBug17_edwardsTf_pl :
    LibsignalBinary.Proofs.Crypto.Curve25519.Edwards.EdwardsTorsionFreePlacement natBug17Pl := {}

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Natural/Bug17`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := natBug17_parse_ok
  let cmd : Cmd := .recv (partyAddress .A)
  let stdinBs : List (BitVec 8) := wirePrekey :: natBug17Msg.bytes
  let coinsBs : List (BitVec 8) := keyToBytes32 natBug17Rc
  let fs0 := initFsState (cliProcessInputs natBug17RecvInp)
  let oBug : Outcome := cliExecEval (cliRunEval natBug17Hops) cmd fs0 coinsBs stdinBs
  obtain ⟨hpre_exec, hne_out⟩ := natBug17_recv_exec
  have hpair := validAddressPair_partyAddress
  have hvA := validCliAddress_of_pair hpair .A
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvA cmd (Or.inr (Or.inr rfl))
  have hascii_inp : ∀ a ∈ natBug17RecvInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [natBug17RecvInp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack natBug17RecvInp.argv := by
    rw [natBug17RecvInp_argv]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr synStB0_in_domain
  have hdirs : ∀ d ∈ natBug17RecvInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams synStB0 cmd [] coinsBs stdinBs (by intro _ h; cases h)
  have hfiles : ∀ f ∈ natBug17RecvInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams synStB0 stdinBs natBug17Rc
    change ∀ f ∈ (CryptoVerification.SignalSession.pqRecvInputs realPEParams synStB0
      stdinBs natBug17Rc).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by simp [keyToBytes32]) stdinBs
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) = some (.file coinsBs) := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams synStB0 stdinBs natBug17Rc
    dsimp only [fs0, natBug17RecvInp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair synStB0 cmd (by intro _ h; cases h)
      coinsBs stdinBs
  let rName := bytesOfString (partyAddress .A).name
  let rDev := BitVec.ofNat 8 (partyAddress .A).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress .A).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEval natBug17Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full natBug17FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full natBug17FullPlacement
  let hplMut : MutantCliStartupPlacement natBug17Pl 0x241ad0#64 :=
    { startup := natBug17FullPlacement.startup, mallocng := natBug17FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := natBug17FullPlacement.entry_eq,
      entry_ge_mmap_min := natBug17FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := natBug17FullPlacement.reg_frame_zero,
      cxa_fin_zero := natBug17FullPlacement.cxa_fin_zero,
      dereg_frame_zero := natBug17FullPlacement.dereg_frame_zero,
      init_arr0 := natBug17FullPlacement.init_arr0, init_arr1 := natBug17FullPlacement.init_arr1,
      init_arr2 := natBug17FullPlacement.init_arr2, fini_arr0 := natBug17FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies natBug17FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies natBug17FullPlacement.wire
  have hfmt_load : natBug17LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx natBug17Pl :=
    nonProtocol_to_cliRuntimeFmt natBug17_nonProtocol_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := natBug17RecvInp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut natBug17TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => natBug17_carve_static hparse hl)
    (nonProtocol_to_core natBug17_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll natBug17_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    natBug17_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_recv_prekey_ne hparse synX synStB0 synStB0_in_domain
      natBug17Msg natBug17Rc natBug17Msg_bytes_le_cap natBug17Msg_inner_lt
      (fun _ _ h => by cases h) hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (natBug17Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp natBug17RecvInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (natBug17LoadedCtx ∗ emp) s0.sp natBug17RecvInp
      0x200040#64 0x241ad0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv natBug17Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv natBug17Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ natBug17LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        natBug17Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj natBug17_nonProtocol_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx natBug17Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (natBug17Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
      (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
    have hprost := protocolProstPrimitives_ok m natBug17FullPlacement.protocolFull.core
      (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.codecsCore)
      (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.allocDrop)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok.core)
    have hcrypto_ext := cliProtocolExtCrypto_of_nonProtocol natBug17FullPlacement natBug17RecvInp Q0
      s0.sp γ hnp hm_ctx
    have cf := crypto_full_satisfies natBug17FullPlacement.cryptoFull
    have hcfull := nonProtocol_to_cryptoFull hnp
    have hsupp_ext : ProtocolExtSupplement
        onExit natBug17Pl mainCtx CryptoGames.MLKEM.kyber1024Decaps :=
      { subtle_black_box_dalek_ok :=
          AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (cf.curve25519.subtle_black_box_u8_ok
              (Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 natBug17Pl)))
        subtle_black_box_hpke_ok :=
          AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (hwire.subtle_black_box_u8_ok (nonProtocol_to_wire hnp))
        kyber_decaps_term_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct =>
          AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (cf.mlkem.kyber1024_decaps_term_ok
              (Entails.trans hcfull (cryptoFullLoadedCtx_mlkem natBug17Pl))
              65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct (by decide : 36096 ≤ 65536)) }
    have hcanon : ∀ pkPtr dq pk,
        AbiCallOk onExit (natBug17Pl.atomAddr publicKeyIsCanonicalAtom.id) mainCtx
          (publicKeyIsCanonicalSpec pkPtr dq pk) :=
      fun pkPtr dq pk => natBug17_pqxdhCanon_pl.sym_22 ▸
        public_key_is_canonical_sym_ok (Rep := Ed51Rep) pkPtr dq pk
          natBug17FullPlacement.protocolFull.core natBug17_pqxdhCanon_pl
          (mainCtx_to_loaded natBug17_pqxdhCanon_ok)
          hcrypto_ext.mont_to_ed_ok
          (fun ptPtr dqPt pt Pt => hcrypto_ext.ed_torsion_free_ok ptPtr dqPt pt Pt
            natBug17_edwardsTf_pl (mainCtx_to_loaded natBug17_edwardsTorsionFree_ok))
    have hspqr_v0_recv := fun stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa =>
      cli_spqr_recv_v0Downgrade_pool_of_nonProtocol natBug17FullPlacement hrt hplFmt
        natBug17RecvInp Q0 s0.sp γ lseFlag hnp (mainCtx_to_loaded hfmt_load) hlse
        mainCtx_to_maxLogOff hm_ctx stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa
    let ops0 : CliProtocolModelOps :=
      { natBug17ProtocolOps with trPqrValid := cliProtocolOps.trPqrValid }
    have hproto0 : CliExtProtocol onExit natBug17Pl mainCtx m realCrypto.F realPqxdhPrims.K
        ops0 (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_ratchetCore (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := True)
        (spqrRecvTerm := natBug17ProtocolOps.spqrRecvTerminates)
        (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
        (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
        (bobPre := cliProtocolOps.bobPre) (bobEval := natBug17ProtocolOps.bobEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := cliProtocolOps.deriveKeys)
        (commitSpqrState := true)
        (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := True)
        hplStart hplFmt hrt hwire rfl natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok
        (fun _ => hfmt_load) (fun h => False.elim h)
        (fun sretPtr slicePtr dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok
            natBug17_protocolCodecsCore_ok sretPtr slicePtr dq bs pa sa)
        (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok
          natBug17_protocolCodecsCore_ok)
        (fun _ => natBug17_protocolSession_ok)
        (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
          natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok natBug17_setSessionState_ok)
        (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok natBug17_codecs_ok)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
          natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok natBug17_derive_ok)
        (fun sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk
            selfS rKp pa sa =>
          natBug17_initialize_bob_session_of_ctx_ok realCrypto.F CryptoGames.MLKEM.kyber1024Decaps
            natBug17SpqrInitB2A m sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
            kPub kSec ctBs oOpk selfS rKp pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots
            cliProtocolOps.callStack pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
            (4944 + pqxdhAcceptSubStack m) natBug17FullPlacement.protocolFull.core hrt
            (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.core)
            (mainCtx_to_loaded natBug17_protocolSession_ok)
            (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.allocDrop)
            (mainCtx_to_loaded natBug17_initBobCode_loaded_ok)
            (mainCtx_to_loaded natBug17_ro470_loaded_ok)
            (mainCtx_to_loaded natBug17_ro490_loaded_ok)
            (nonProtocol_to_runtime hnp) hm_ctx
            (fun pP aP srP dqPm dqK unauth aKey pa' sa' =>
              natBug17_spqr_initial_state_b2a_v0_of_nonProtocol natBug17FullPlacement hrt
                natBug17RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
                pP aP srP dqPm dqK unauth aKey pa' sa')
            (fun sretAccPtr =>
              pqxdh_accept_sym_of_ctx_ok realCrypto.F CryptoGames.MLKEM.kyber1024Decaps m
                sretAccPtr pPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS
                pa sa pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
                (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                natBug17FullPlacement.protocolFull.core natBug17_pqxdhCanon_pl hcrypto_ext hsupp_ext
                (mainCtx_to_loaded natBug17_pqxdhAccept_ok)
                (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.core)
                (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.crypto)
                (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.allocDrop)
                (mainCtx_to_loaded natBug17_pqxdhCanon_ok)
                (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
                (nonProtocol_to_runtime hnp) hm_ctx
                (cli_memset_uninit_of_nonProtocol natBug17FullPlacement hnp) hcanon)
            (by dsimp only [cliProtocolOps, pqxdhAcceptPhysNeed, initBobPostAcceptPhysNeed]; decide)
            (by dsimp only [cliProtocolOps, pqxdhAcceptSlotsNeed, initBobPostAcceptSlotsNeed]; decide)
            (by dsimp only [cliProtocolOps, pqxdhAcceptSubStack, initBobPostAcceptSubStack,
                  sessionStateWithSenderChainStackNeed]; rw [hms, hrs, hfs]; decide))
        (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok
          natBug17_rootKeyCreateChain_ok)
        (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart
          natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok natBug17_mkgGen_ok)
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok natBug17_findRecvChain_ok)
        (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp) hplStart hrt hwire
          natBug17TlsLayout rfl natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok
          natBug17_findRecvChain_ok natBug17_consumeMk_ok natBug17_ratchetPanicLoc_ok)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol natBug17FullPlacement hrt
            natBug17RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa =>
          abiCallOk_conseq (hspqr_v0_recv stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)
            (Nat.le_refl _)
            (fun _ => sepConj_mono_left _ (pure_elim fun
              ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h15, h16, h17, h18, h19⟩ =>
              pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, trivial, h15, h16, h17, h18, h19⟩))
            (fun _ _ => Entails.rfl))
        (fun h => False.elim h)
    have hproto : CliExtProtocol onExit natBug17Pl mainCtx m realCrypto.F realPqxdhPrims.K
        natBug17ProtocolOps (CliAbortPre abortTidEnv) :=
      cliExtProtocol_replace_trPqrValid (ops := natBug17ProtocolOps)
        (v0 := cliProtocolOps.trPqrValid) hproto0 hspqr_v0_recv (fun h => h)
    let ext : CliExternalSubsystemDeps onExit natBug17Pl mainCtx m realCrypto.F realPqxdhPrims.K
        natBug17ProtocolOps cliStoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok.core
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_core natBug17FullPlacement hrt natBug17RecvInp Q0
          s0.sp γ lseFlag hnp hlse mainCtx_to_maxLogOff hm_ctx
          (fun _ => cli_ck_message_keys_of_ctx natBug17FullPlacement natBug17RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded natBug17_ckMsgKeys_ok) hm_ctx)
          (fun _ => cli_mkg_generate_keys_of_ctx natBug17FullPlacement natBug17RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded natBug17_mkgGen_ok) hm_ctx)
          (fun _ => cli_ck_next_chain_key_of_ctx natBug17FullPlacement natBug17RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded natBug17_ckNext_ok) hm_ctx)
          (fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
              pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
              srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
            abiCallOk_conseq
              (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
                macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
                sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
                counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
                natBug17FullPlacement.protocolFull.core hrt
                (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.core)
                (mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.crypto)
                (mainCtx_to_loaded natBug17_codecs_ok) (nonProtocol_to_runtime hnp) hm_ctx
                (cli_sha256_compress_of_nonProtocol natBug17FullPlacement natBug17RecvInp Q0 s0.sp γ hnp hm_ctx)
                (cli_memcpy_uninit_of_nonProtocol natBug17FullPlacement hnp)
                (cli_memset_uninit_of_nonProtocol natBug17FullPlacement hnp))
              (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
                dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl))
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_ckNext natBug17FullPlacement hrt
          natBug17RecvInp Q0 s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded natBug17_protocolCoreSubCtxs_ok.crypto)
          (fun _ => mainCtx_to_loaded natBug17_ckNext_ok) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol natBug17FullPlacement natBug17TlsLayout
            natBug17RecvInp Q0 s0.sp γ lseFlag featWord
            (Entails.trans (sepConj_elim_left _ _) natBug17_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt natBug17_nonProtocol_loaded_ok hfmt_load
          natBug17_protocolCoreSubCtxs_ok.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart natBug17_protocolCoreSubCtxs_ok.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt natBug17_nonProtocol_loaded_ok natBug17_protocolCoreSubCtxs_ok.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug17_nonProtocol_loaded_ok
          natBug17_protocolCoreSubCtxs_ok
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug17_nonProtocol_loaded_ok
          natBug17_protocolCoreSubCtxs_ok
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug17_nonProtocol_loaded_ok
          natBug17_protocolCoreSubCtxs_ok natBug17_sessionSerialize_ok
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug17_nonProtocol_loaded_ok
          natBug17_protocolCoreSubCtxs_ok
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm _ _ =>
          False.elim (spqr_recv_v0Downgrade_not_panic hterm hpan) }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll natBug17FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj natBug17_cliStoresDirPut_ok) hm_ctx
      natBug17FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    obtain ⟨_, hstk_dec, hstk_rt⟩ := hrmStack_bounds m natBug17ProtocolOps cliStoresSpqrOps
    have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx natBug17Pl :=
      Entails.trans hload_proj natBug17_cliHrm_loaded_ok
    have htry_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx natBug17Pl :=
      Entails.trans hload_proj natBug17_cliTryDecrypt_loaded_ok
    have hpool_hs : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.HandshakeSmallPool
        onExit natBug17Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface
          natBug17FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm hwire
          hhrm_ctx (nonProtocol_to_wire hnp) ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv natBug17Pl) hplStart.cliAll.hrm hwire
        (nonProtocol_to_wire hnp) ext.runtimeCtx
    have hpool_rt : LibsignalBinary.Proofs.Cli.Ratchet.RatchetSmallPool onExit natBug17Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
          natBug17FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm
          hhrm_ctx ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv natBug17Pl)
    have hdec_pk := fun sr cp rp lp sp ip op skp kp np dct dr dl dsk df dt dsp
        ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa =>
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey.handshake_decrypt_prekey_ok m hpool_hs
        realCrypto.F realPqxdhPrims.K natBug17ProtocolOps cliStoresSpqrOps natBug17Hops
        (CliAbortRunEnv abortTidEnv) sr cp rp lp sp ip op skp kp np dct dr dl dsk df dt dsp
        ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa
        hplStart.cliAll.hrm natBug17FullPlacement.ndef_memcpy hhrm_ctx htry_ctx hm_ctx
        ext.protocol hs rfl rfl (Nat.le_max_left _ _) (Nat.le_max_left _ _) hstk_dec
        ⟨emp, by rw [sepConj_emp]; exact cliAbortRunEnv_with_fsEntries abortTidEnv ent⟩
    have hrt_c := LibsignalBinary.Proofs.Cli.Ratchet.cliRatchetContracts_ok m hpool_rt
      realCrypto.F realPqxdhPrims.K natBug17ProtocolOps cliStoresSpqrOps natBug17Hops
      (CliAbortRunEnv abortTidEnv) hplStart.cliAll.hrm natBug17FullPlacement.ndef_memcpy
      hhrm_ctx htry_ctx hm_ctx ext.protocol hs
      (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl rfl rfl
      (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_right _ _) hstk_rt
    have hrm : CliHrmContracts onExit natBug17Pl mainCtx m natBug17Hops (CliAbortRunEnv abortTidEnv) :=
      ⟨fun sr rp lp sp ip bp np dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 bdl tp pa sa =>
        LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
          (sepConj_elim_left _ _).trans
            (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdom, _, _⟩ =>
              pure_intro hdom),
       hdec_pk, hrt_c.encrypt_ok, hrt_c.decrypt_signal_ok⟩
    have hmain_deps : MainCalleeDeps onExit natBug17Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom natBug17Hops))
        (cliRunEval natBug17Hops) (cliRunPhys natBug17ProtocolOps natBug17Hops)
        (cliRunSlots natBug17ProtocolOps natBug17Hops) (cliRunStack m natBug17ProtocolOps natBug17Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m natBug17ProtocolOps natBug17Hops
            ext.protocol hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 natBug17RecvInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom natBug17Hops) (cliRunEval natBug17Hops)
        (cliRunPhys natBug17ProtocolOps natBug17Hops) (cliRunSlots natBug17ProtocolOps natBug17Hops)
        (cliRunStack m natBug17ProtocolOps natBug17Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some coinsBs) stdinBs [] (2 ^ 30) 130800,
      t.2.2, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some coinsBs) stdinBs []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + natBug17ProtocolOps.callStack + natBug17HrmStack ≤ 6283264 :=
        cli_stack_main_le
      have hhs : natBug17Hops.hrmStack = natBug17HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length natBug17RecvInp, natBug17RecvInp_argv]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd natBug17RecvInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr natBug17RecvInp_argv k
            (transparentArgvPairs_cliInputs0_length natBug17RecvInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le natBug17ProtocolOps cliStoresSpqrOps natBug17HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le stdinBs.length
      have hsa_ok := mainValidSlots_default_le natBug17ProtocolOps cliStoresSpqrOps natBug17HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le stdinBs.length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          coinsBs.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) →
          cliRunDom natBug17Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs ∧
          (∀ st' out, cliRunEval natBug17Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs = .ok (st', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st') :=
        fun pn pd had hcf hwin hnover => hpre_exec pn pd had hcf hwin hnover
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
        CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hpa_ok, hsa_ok, hpre_v⟩ ?_
      have hcap : coinsBs.length ≤ FILE_CAP := by simp [coinsBs, keyToBytes32]; decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
        dsimp only [v, LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, STDIN_CAP]
        exact decide_eq_true (by have := natBug17Msg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := by
        intro h; cases h.1
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
        dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, STDIN_CAP]
        exact decide_eq_true (by have := natBug17Msg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < stdinBs.length) := by
        intro h; cases h.1
      have hab_al : (if t.2.2 then abortEnv else emp) ⊢
          (match parseCliAddress uuidTryParse v.addrBytes with
           | some (pn, pd) =>
             if coinsBs.length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) ∧
                (cliRunEval natBug17Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs)
                  coinsBs).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]
        dsimp only
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
        cases hre : cliRunEval natBug17Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
        | panic =>
          have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
          have ho : oBug = .aborted := by
            dsimp only [oBug]; unfold cliExecEval
            change (match parseCliAddress uuidTryParse (LibsignalBinary.Proofs.Cli.MainBridge8.cmdAddrBytes cmd) with | _ => _) = _
            rw [hparse_addr]
            simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
            dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
              LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
              LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
            change (match cliRunEval natBug17Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with | _ => _) = _
            rw [hre]
          rw [ht2]; simp only [hcap, hwin, hnover, true_and, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact pure_sepConj_intro_left ho.symm Entails.rfl
        | err =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, and_false, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact Entails.rfl
        | ok val =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, and_false, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn natBug17Pl 1#64 0 ∗
          AtomSep.stdinStream stdinBs ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv natBug17Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit natBug17Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init natBug17Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn natBug17Pl 1#64 0 ∗
            AtomSep.stdinStream stdinBs ∗ CliHwStorageInv natBug17Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : coinsBs.length ≤ FILE_CAP := by simp [coinsBs, keyToBytes32]; decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
        dsimp only [v, LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, STDIN_CAP]
        exact decide_eq_true (by have := natBug17Msg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := by
        intro h; cases h.1
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
        dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, STDIN_CAP]
        exact decide_eq_true (by have := natBug17Msg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < stdinBs.length) := by
        intro h; cases h.1
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
      cases hre : cliRunEval natBug17Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
      | panic =>
        have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
        rw [ht2]; simp only [↓reduceIte]
        exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim _)
      | err =>
        have ht : t = ([], fs0.entries, false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 1 [] (fsView fs0) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval natBug17Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with | _ => _) = _
          rw [hre]
        rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
        refine Entails.trans (by sep_cancel : _ ⊢
          ⌜(2 ^ 30) - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
              (cliRunPhys natBug17ProtocolOps natBug17Hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots natBug17ProtocolOps natBug17Hops) stdinBs.length ≤ sa' ∧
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
        have ho : oBug = .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' }) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval natBug17Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with | _ => _) = _
          rw [hre]
        rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
        refine Entails.trans (by sep_cancel : _ ⊢
          ⌜(2 ^ 30) - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
              (cliRunPhys natBug17ProtocolOps natBug17Hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots natBug17ProtocolOps natBug17Hops) stdinBs.length ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          refine pure_sepConj_intro_left ⟨by decide, hr0, ?_⟩ Entails.rfl
          rw [LibsignalBinary.Proofs.Cli.MainExecStartup2.fsView_eq_of_entries_eq
            (fs2 := { fs0 with entries := commitStoresEntries fs0.entries st' }) rfl]
          exact ho.symm

end BugInjection.Proofs.Computational.Natural.Bug17

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
import GeneratedLean.BugInjectionMutantAtoms
import GeneratedLean.BugInjectionMutantPlacement
import ProofLib
import VerifiedLibraries.MuslRust
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.Handshake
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
import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
import BugInjection.Proofs.Computational.Tier1b.Bug01Witness
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Defs
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16GenKeys
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Witness
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Carve

/-!
# Computational Disproof Carrier for `Natural/Bug16` (`natural-16-spqr-message-key-salt-omitted`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes` on
`Natural/Bug16`'s stock-linked `libsignal-cli` ELF, where `MessageKeyGenerator::generate_keys`
passes `None` instead of `pq_key.as_deref()` as the HKDF salt — causing the first `send` ciphertext
to diverge from `pqSendModel` (`0-sorry`, `std3`-only axioms, `0` `Symbolic.*` imports).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace BugInjection.Proofs.Computational.Natural.Bug16

open Arm64
open Arm64.Process (bytesOfString initFsState)
open AtomSep (
  SepProp Entails VaGranularity emp stdoutStream stderrStream fsEntries
  false_elim pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepConj_emp sepConj_mono sepConj_mono_right
  sepConj_elim_left sepExists_sepConj_left
)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs fsView maxPlaintextBytes partyAddress
  realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (
  smNewStackNeed signal_message_new_valid_sym_ok
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval cliRunPhys cliRunSlots cliRunStack)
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
  pqCmd_argv_valid_for pqInputsFor_coins_entry pqInputsFor_files_loadable pqInputs_dirs_loadable
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqSendInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps hrmStack_bounds
  mkCliParseExtDeps mkCliStoresExtDeps mkCliExtStoresSpqr
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps
  cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets cliStoresSpqrOps
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cli_spqr_initial_state_of_nonProtocol)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliProtocolExtCrypto_of_nonProtocol cliSpqrSendExtDeps_of_core
  cliSpqrSendPanicExtDeps_of_ckNext cli_ck_message_keys_of_ctx cli_ck_next_chain_key_of_ctx
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff protocolExtWire_of_loaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_handshake_keys_derive_of_ctx cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_kem_pub_key_len_of_nonProtocol
  cli_pksm_try_from_of_ctx cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx
  cli_service_id_parse_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol cli_signal_msg_try_from_of_ctx
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (binaryRefinementRefuted_of_send_ne)
open BugInjection.Proofs.Computational.Tier1b.Bug01Witness (bug01Plaintext bug01SendSeed)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Defs (natBug16MkgGen)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16GenKeys (
  natBug16_mkg_generate_keys_sym_ok
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Witness (
  natBug16Hops natBug16HrmStack natBug16ProtocolOps natBug16SendInp natBug16SendInp_argv
  natBug16StoresSpqrOps natBug16_send_exec synStA1 synStA1_in_domain
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Carve (
  natBug16FullPlacement natBug16LoadedCtx natBug16Pl natBug16TlsLayout natBug16WritableInit
  natBug16_carve_static natBug16_ckMsgKeys_ok natBug16_ckNext_ok natBug16_cliHandshakeInit_loaded_ok
  natBug16_cliHrm_loaded_ok natBug16_cliStoresDirPut_ok natBug16_cliTryDecrypt_loaded_ok
  natBug16_codecs_ok natBug16_derive_ok natBug16_findRecvChain_ok
  natBug16_mutantMkgGen_loaded_ok natBug16_nonProtocol_loaded_ok natBug16_parse_ok
  natBug16_protocolCodecsCore_ok natBug16_protocolCoreSubCtxs_ok natBug16_protocolSession_ok
  natBug16_ro175_loaded_ok natBug16_rootKeyCreateChain_ok
  natBug16_sessionSerialize_ok natBug16_writable_ok
)

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Natural/Bug16`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := natBug16_parse_ok
  let cmd : Cmd := .send (partyAddress .B)
  let fs0 := initFsState (cliProcessInputs natBug16SendInp)
  let oBug : Outcome := cliExecEval (cliRunEval natBug16Hops) cmd fs0
    bug01SendSeed.toList bug01Plaintext
  obtain ⟨hpre_exec, hne_out⟩ := natBug16_send_exec
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inr (Or.inl rfl))
  have hascii_inp : ∀ a ∈ natBug16SendInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [natBug16SendInp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack natBug16SendInp.argv := by
    rw [natBug16SendInp_argv]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr synStA1_in_domain
  have hdirs : ∀ d ∈ natBug16SendInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams synStA1 cmd [] bug01SendSeed.toList bug01Plaintext
      (by intro _ h; cases h)
  have hfiles : ∀ f ∈ natBug16SendInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqSendInputsFor_partyAddress realPEParams synStA1 bug01Plaintext bug01SendSeed
    change ∀ f ∈ (CryptoVerification.SignalSession.pqSendInputs realPEParams synStA1
      bug01Plaintext bug01SendSeed).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by decide) bug01Plaintext
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file bug01SendSeed.toList) := by
    have hEq := pqSendInputsFor_partyAddress realPEParams synStA1 bug01Plaintext bug01SendSeed
    dsimp only [fs0, natBug16SendInp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair synStA1 cmd (extra := [])
      (by intro _ h; cases h) bug01SendSeed.toList bug01Plaintext
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .send (partyAddress .B).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEval natBug16Hops fs0.entries (.send rName rDev) {}
        bug01Plaintext bug01SendSeed.toList with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full natBug16FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full natBug16FullPlacement
  let hplMut : MutantCliStartupPlacement natBug16Pl 0x241ad0#64 :=
    { startup := natBug16FullPlacement.startup, mallocng := natBug16FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := natBug16FullPlacement.entry_eq,
      entry_ge_mmap_min := natBug16FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := natBug16FullPlacement.reg_frame_zero,
      cxa_fin_zero := natBug16FullPlacement.cxa_fin_zero,
      dereg_frame_zero := natBug16FullPlacement.dereg_frame_zero,
      init_arr0 := natBug16FullPlacement.init_arr0, init_arr1 := natBug16FullPlacement.init_arr1,
      init_arr2 := natBug16FullPlacement.init_arr2, fini_arr0 := natBug16FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies natBug16FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies natBug16FullPlacement.wire
  have hfmt_load : natBug16LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx natBug16Pl :=
    nonProtocol_to_cliRuntimeFmt natBug16_nonProtocol_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := natBug16SendInp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut natBug16TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => natBug16_carve_static hparse hl)
    (nonProtocol_to_core natBug16_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll natBug16_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    natBug16_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_send_ne hparse synStA1 synStA1_in_domain bug01Plaintext
      (by decide) bug01SendSeed hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (natBug16Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp natBug16SendInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (natBug16LoadedCtx ∗ emp) s0.sp natBug16SendInp
      0x200040#64 0x241ad0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv natBug16Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv natBug16Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ natBug16LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        natBug16Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj natBug16_nonProtocol_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx natBug16Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (natBug16Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
      (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
    have hprost := protocolProstPrimitives_ok m natBug16FullPlacement.protocolFull.core
      (mainCtx_to_loaded natBug16_protocolCoreSubCtxs_ok.codecsCore)
      (mainCtx_to_loaded natBug16_protocolCoreSubCtxs_ok.allocDrop)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok.core)
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
        onExit natBug16Pl mainCtx m realCrypto.F realPqxdhPrims.K natBug16ProtocolOps
        (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_ratchetCore (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := False) (spqrRecvTerm := fun _ _ => False)
        (allowSetSessionState := False) (allowAllocFormat := True) (allowConsumeMk := False)
        (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
        (bobPre := fun _ _ _ _ _ _ _ => False) (bobEval := cliProtocolOps.bobEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := cliProtocolOps.deriveKeys)
        (commitSpqrState := true)
        (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := True)
        hplStart hplFmt hrt hwire rfl natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok
        (fun _ => hfmt_load) (fun h => False.elim h)
        (fun sretPtr slicePtr dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok
            natBug16_protocolCodecsCore_ok sretPtr slicePtr dq bs pa sa)
        (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok
          natBug16_protocolCodecsCore_ok)
        (fun _ => natBug16_protocolSession_ok)
        (fun h => False.elim h) (fun h => False.elim h)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
          natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok natBug16_derive_ok)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun ⟨_, _, _, _, _, _, hpre, _, _⟩ => pure_intro hpre))
        (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok
          natBug16_rootKeyCreateChain_ok)
        (fun h => False.elim h)
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok
          natBug16_findRecvChain_ok)
        (fun h => False.elim h)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol natBug16FullPlacement hrt
            natBug16SendInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hterm, _, _⟩ =>
                pure_intro hterm))
        (fun h => False.elim h)
    have hsym_mkg : natBug16Pl.symAddr LibsignalBinary.Proofs.Protocol.RatchetKeys1.messageKeyGenGenerateKeysSym =
        natBug16Pl.atomAddr BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16GenKeys.natBug16MkgGenAtom.id := by
      decide
    have haddr_ext : natBug16Pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId =
        natBug16Pl.atomAddr
        LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId := by
      decide
    have haddr_exp : natBug16Pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId =
        natBug16Pl.atomAddr
        LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId := by
      decide
    have haddr_ro175 : natBug16Pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId =
        natBug16Pl.atomAddr
        LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId := by
      decide
    have hspqr_send := cliSpqrSendExtDeps_of_core natBug16FullPlacement hrt natBug16SendInp Q0
      s0.sp γ lseFlag (allowOtr := True) hnp hlse mainCtx_to_maxLogOff hm_ctx
      (mkgGen := natBug16MkgGen realCrypto.F)
      (fun _ => cli_ck_message_keys_of_ctx natBug16FullPlacement natBug16SendInp Q0 s0.sp γ hnp
        (mainCtx_to_loaded natBug16_protocolCoreSubCtxs_ok.crypto)
        (mainCtx_to_loaded natBug16_ckMsgKeys_ok) hm_ctx)
      (fun _ mkgPtr optKeyPtr sretPtr mkg salt pa sa =>
        natBug16_mkg_generate_keys_sym_ok m realCrypto.F mkgPtr optKeyPtr sretPtr mkg salt pa sa
          cliSpqrSendBudgets.mkgGenerateKeysStack
          (by dsimp only [cliSpqrSendBudgets]; rw [hfs]; decide)
          natBug16FullPlacement.protocolFull.core hsym_mkg
          (mainCtx_to_loaded natBug16_mutantMkgGen_loaded_ok)
          (mainCtx_to_loaded natBug16_ro175_loaded_ok)
          (mainCtx_to_loaded natBug16_protocolCoreSubCtxs_ok.crypto)
          (nonProtocol_to_runtime hnp) hm_ctx
          haddr_ext haddr_exp haddr_ro175
          (cliProtocolExtCrypto_of_nonProtocol natBug16FullPlacement natBug16SendInp Q0 s0.sp γ hnp hm_ctx)
          (cli_memset_uninit_of_nonProtocol natBug16FullPlacement hnp))
      (fun _ => cli_ck_next_chain_key_of_ctx natBug16FullPlacement natBug16SendInp Q0 s0.sp γ hnp
        (mainCtx_to_loaded natBug16_protocolCoreSubCtxs_ok.crypto)
        (mainCtx_to_loaded natBug16_ckNext_ok) hm_ctx)
      (fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
          pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
          srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
        abiCallOk_conseq
          (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
            macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
            sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
            counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
            natBug16FullPlacement.protocolFull.core hrt
            (mainCtx_to_loaded natBug16_protocolCoreSubCtxs_ok.core)
            (mainCtx_to_loaded natBug16_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded natBug16_codecs_ok) (nonProtocol_to_runtime hnp) hm_ctx
            (cli_sha256_compress_of_nonProtocol natBug16FullPlacement natBug16SendInp Q0 s0.sp γ hnp hm_ctx)
            (cli_memcpy_uninit_of_nonProtocol natBug16FullPlacement hnp)
            (cli_memset_uninit_of_nonProtocol natBug16FullPlacement hnp))
          (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
            dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl))
    let ext : CliExternalSubsystemDeps onExit natBug16Pl mainCtx m realCrypto.F realPqxdhPrims.K
        natBug16ProtocolOps natBug16StoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv)
        (mkgGen := natBug16MkgGen realCrypto.F) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok.core
        protocol := hproto
        spqrSend := hspqr_send
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_ckNext natBug16FullPlacement hrt
          natBug16SendInp Q0 s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded natBug16_protocolCoreSubCtxs_ok.crypto)
          (fun _ => mainCtx_to_loaded natBug16_ckNext_ok) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol natBug16FullPlacement natBug16TlsLayout
            natBug16SendInp Q0 s0.sp γ lseFlag featWord
            (Entails.trans (sepConj_elim_left _ _) natBug16_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt natBug16_nonProtocol_loaded_ok hfmt_load
          natBug16_protocolCoreSubCtxs_ok.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart natBug16_protocolCoreSubCtxs_ok.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug16_nonProtocol_loaded_ok
          natBug16_protocolCoreSubCtxs_ok
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug16_nonProtocol_loaded_ok
          natBug16_protocolCoreSubCtxs_ok
        session_record_serialize_ok := by
          have h1 : natBug16StoresSpqrOps.sessEnc = cliStoresSpqrOps.sessEnc := by
            dsimp only [natBug16StoresSpqrOps, cliStoresSpqrOps,
              LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps]
          have h2 : natBug16StoresSpqrOps.sessSerBounded = cliStoresSpqrOps.sessSerBounded := by
            dsimp only [natBug16StoresSpqrOps, cliStoresSpqrOps,
              LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps]
          rw [h1, h2]
          exact cli_session_record_serialize_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
            natBug16_nonProtocol_loaded_ok natBug16_protocolCoreSubCtxs_ok natBug16_sessionSerialize_ok
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug16_nonProtocol_loaded_ok
          natBug16_protocolCoreSubCtxs_ok
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hterm _ _ =>
          False.elim hterm }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll natBug16FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj natBug16_cliStoresDirPut_ok) hm_ctx
      natBug16FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    obtain ⟨hstk_init, hstk_dec, hstk_rt⟩ := hrmStack_bounds m natBug16ProtocolOps natBug16StoresSpqrOps
    have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx natBug16Pl :=
      Entails.trans hload_proj natBug16_cliHrm_loaded_ok
    have hhinit_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHandshakeInitCodeCtx natBug16Pl :=
      Entails.trans hload_proj natBug16_cliHandshakeInit_loaded_ok
    have htry_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx natBug16Pl :=
      Entails.trans hload_proj natBug16_cliTryDecrypt_loaded_ok
    have hpool_hs : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.HandshakeSmallPool
        onExit natBug16Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface
          natBug16FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm hwire
          hhrm_ctx (nonProtocol_to_wire hnp) ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv natBug16Pl) hplStart.cliAll.hrm hwire
        (nonProtocol_to_wire hnp) ext.runtimeCtx
    have hpool_rt : LibsignalBinary.Proofs.Cli.Ratchet.RatchetSmallPool onExit natBug16Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
          natBug16FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm
          hhrm_ctx ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv natBug16Pl)
    have hhs_c := LibsignalBinary.Proofs.Cli.Handshake.cliHandshakeContracts_ok m hpool_hs
      realCrypto.F realPqxdhPrims.K natBug16ProtocolOps natBug16StoresSpqrOps natBug16Hops
      (CliAbortRunEnv abortTidEnv) hplStart.cliAll.hrm natBug16FullPlacement.ndef_memcpy
      hhrm_ctx hhinit_ctx htry_ctx hm_ctx ext.protocol hs
      (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl rfl rfl
      (Nat.le_refl _) (Nat.le_refl _) hstk_init
      (fun _ => Nat.le_max_left _ _) (fun _ => Nat.le_max_left _ _) hstk_dec
    have hrt_c := LibsignalBinary.Proofs.Cli.Ratchet.cliRatchetContracts_ok m hpool_rt
      realCrypto.F realPqxdhPrims.K natBug16ProtocolOps natBug16StoresSpqrOps natBug16Hops
      (CliAbortRunEnv abortTidEnv) hplStart.cliAll.hrm natBug16FullPlacement.ndef_memcpy
      hhrm_ctx htry_ctx hm_ctx ext.protocol hs
      (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl rfl rfl
      (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_right _ _) hstk_rt
    have hrm : CliHrmContracts onExit natBug16Pl mainCtx m natBug16Hops (CliAbortRunEnv abortTidEnv) :=
      ⟨hhs_c.initiate_ok, hhs_c.decrypt_prekey_ok, hrt_c.encrypt_ok, hrt_c.decrypt_signal_ok⟩
    have hmain_deps : MainCalleeDeps onExit natBug16Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom natBug16Hops))
        (cliRunEval natBug16Hops) (cliRunPhys natBug16ProtocolOps natBug16Hops)
        (cliRunSlots natBug16ProtocolOps natBug16Hops) (cliRunStack m natBug16ProtocolOps natBug16Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m natBug16ProtocolOps natBug16Hops
            ext.protocol hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 natBug16SendInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom natBug16Hops) (cliRunEval natBug16Hops)
        (cliRunPhys natBug16ProtocolOps natBug16Hops) (cliRunSlots natBug16ProtocolOps natBug16Hops)
        (cliRunStack m natBug16ProtocolOps natBug16Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some bug01SendSeed.toList) bug01Plaintext [] (2 ^ 30) 130800,
      t.2.2, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some bug01SendSeed.toList) bug01Plaintext []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + natBug16ProtocolOps.callStack + natBug16HrmStack ≤ 6283264 :=
        cli_stack_main_le
      have hhs : natBug16Hops.hrmStack = natBug16HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length natBug16SendInp, natBug16SendInp_argv]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd natBug16SendInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr natBug16SendInp_argv k
            (transparentArgvPairs_cliInputs0_length natBug16SendInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le natBug16ProtocolOps natBug16StoresSpqrOps natBug16HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le bug01Plaintext.length
      have hsa_ok := mainValidSlots_default_le natBug16ProtocolOps natBug16StoresSpqrOps natBug16HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le bug01Plaintext.length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          bug01SendSeed.toList.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v bug01Plaintext = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < bug01Plaintext.length) →
          cliRunDom natBug16Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v bug01Plaintext)
            bug01SendSeed.toList ∧
          (∀ st' out, cliRunEval natBug16Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v bug01Plaintext)
            bug01SendSeed.toList = .ok (st', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st') :=
        fun pn pd had hcf hwin hnover => hpre_exec pn pd had hcf hwin hnover
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
        CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hpa_ok, hsa_ok, hpre_v⟩ ?_
      have hab_al : (if t.2.2 then abortEnv else emp) ⊢
          (match parseCliAddress uuidTryParse v.addrBytes with
           | some (pn, pd) =>
             if bug01SendSeed.toList.length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v bug01Plaintext = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < bug01Plaintext.length) ∧
                (cliRunEval natBug16Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v bug01Plaintext)
                  bug01SendSeed.toList).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]
        dsimp only
        have hcap : bug01SendSeed.toList.length ≤ FILE_CAP := by decide
        have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v bug01Plaintext = true := rfl
        have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < bug01Plaintext.length) := by
          decide
        have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd bug01Plaintext = true := rfl
        have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
            maxPlaintextBytes < bug01Plaintext.length) := by
          decide
        rw [show v.toCallVal rName rDev = .send rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v bug01Plaintext = bug01Plaintext from rfl]
        cases hre : cliRunEval natBug16Hops fs0.entries (.send rName rDev) {}
            bug01Plaintext bug01SendSeed.toList with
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
            change (match cliRunEval natBug16Hops fs0.entries (.send rName rDev) {}
              bug01Plaintext bug01SendSeed.toList with | _ => _) = _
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
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn natBug16Pl 1#64 0 ∗
          AtomSep.stdinStream bug01Plaintext ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv natBug16Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit natBug16Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init natBug16Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn natBug16Pl 1#64 0 ∗
            AtomSep.stdinStream bug01Plaintext ∗ CliHwStorageInv natBug16Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : bug01SendSeed.toList.length ≤ FILE_CAP := by decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v bug01Plaintext = true := rfl
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < bug01Plaintext.length) := by
        decide
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd bug01Plaintext = true := rfl
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < bug01Plaintext.length) := by
        decide
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .send rName rDev from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v bug01Plaintext = bug01Plaintext from rfl]
      cases hre : cliRunEval natBug16Hops fs0.entries (.send rName rDev) {}
          bug01Plaintext bug01SendSeed.toList with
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
          change (match cliRunEval natBug16Hops fs0.entries (.send rName rDev) {}
            bug01Plaintext bug01SendSeed.toList with | _ => _) = _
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
              (cliRunPhys natBug16ProtocolOps natBug16Hops) bug01Plaintext.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots natBug16ProtocolOps natBug16Hops) bug01Plaintext.length ≤ sa' ∧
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
          change (match cliRunEval natBug16Hops fs0.entries (.send rName rDev) {}
            bug01Plaintext bug01SendSeed.toList with | _ => _) = _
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
              (cliRunPhys natBug16ProtocolOps natBug16Hops) bug01Plaintext.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots natBug16ProtocolOps natBug16Hops) bug01Plaintext.length ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          refine pure_sepConj_intro_left ⟨by decide, hr0, ?_⟩ Entails.rfl
          rw [LibsignalBinary.Proofs.Cli.MainExecStartup2.fsView_eq_of_entries_eq
            (fs2 := { fs0 with entries := commitStoresEntries fs0.entries st' }) rfl]
          exact ho.symm

end BugInjection.Proofs.Computational.Natural.Bug16

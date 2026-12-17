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
import BugInjection.Proofs.Computational.SynPqxdh.RefuteHelpers
import BugInjection.Proofs.Computational.SynPqxdh.CommonWitness
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Defs
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Derive
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Witness
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Carve

/-!
# Computational Disproof Carrier of `Natural/Bug01` (`natural-01-pqxdh-pqr-chain-key-alias`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`natural-01-pqxdh-pqr-chain-key-alias` (`HandshakeKeys::derive` expands 64 bytes instead of 96
and aliases `pqr_key := chain_key`, breaking the PQXDH+SPQR key separation caught ONLY by the
computational specification).

## Proof Structure
1. **Static ELF64 carving (`NaturalBug01Carve`):** carves `mutantCliElfBytes` against `natBug01Pl`,
   aliasing the 5 `Runtime → RustStd` and 11 `Protocol → MutantAtoms` overlapping atoms.
2. **Patched machine-code contract (`NaturalBug01Derive`):** proves
   `natBug01_handshake_keys_derive_sym_ok` matching `handshakeKeysDeriveSpec` with
   `deriveKeys := natBug01DeriveKeys realCrypto.F`.
3. **Whole-process execution (`MutantStartup` + `MainExec`):** reuses `Cli` (`Handshake`,
   `Ratchet`, `MainRun`, `MainExec`) via `cliExtProtocol_of_ratchetCore` (`bobPre := False`,
   `allowSampleNttExcuse := False`, `allowSignalMsgVerifyMac := False`,
   `allowSetSessionState := False`, `allowConsumeMk := False`, `spqrRecvTerm := False`) to drive
   `_start → __init_libc → .init_array → main → .fini_array → exit` on `natBug01InitInp`.
4. **Pure separation (`NaturalBug01Witness` + `RefuteHelpers`):** the committed `sessions/`
   protobuf record embeds the aliased `spqrV1Init .a2b ck` state rather than `spqrV1Init .a2b pqr`,
   refuting `CliPqxdhElfCorrect` via Clause 1 (`init`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Natural.Bug01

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
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess bundleDir cliProcessInputs fsView
  maxPlaintextBytes partyAddress publicBundleOf realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (smNewStackNeed signal_message_new_valid_sym_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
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
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  bundleFilesFlat_publicBundle validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval mainValidPhys_default_le mainValidSlots_default_le
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable pqInputsFor_coins_entry
  publicBundle_files_loadable
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqInitInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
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
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_core cliSpqrSendPanicExtDeps_of_ckNext
  cli_ck_message_keys_of_ctx cli_ck_next_chain_key_of_ctx cli_mkg_generate_keys_of_ctx
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff protocolExtWire_of_loaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_identity_key_decode_of_nonProtocol cli_identity_key_pair_try_from_of_nonProtocol
  cli_kem_pub_key_len_of_nonProtocol cli_pksm_try_from_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx
  cli_service_id_parse_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol cli_signal_msg_try_from_of_ctx
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.SynPqxdh.RefuteHelpers (
  binaryRefinementRefuted_of_init_ne
)
open BugInjection.Proofs.Computational.SynPqxdh.CommonWitness (
  synBundleB synStA0 synStA0_in_domain synTInit synX
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Defs (natBug01DeriveKeys)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Derive (
  natBug01_handshake_keys_derive_sym_ok
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Witness (
  natBug01Hops natBug01HrmStack natBug01InitCmd natBug01InitFs0 natBug01InitInp
  natBug01InitInp_argv natBug01ProtocolOps natBug01_init_exec
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Carve (
  natBug01FullPlacement natBug01LoadedCtx natBug01Pl natBug01TlsLayout natBug01WritableInit
  natBug01_carve_static natBug01_ckMsgKeys_ok natBug01_ckNext_ok natBug01_cliHandshakeInit_loaded_ok
  natBug01_cliHrm_loaded_ok natBug01_cliStoresDirPut_ok natBug01_cliTryDecrypt_loaded_ok
  natBug01_codecs_ok natBug01_findRecvChain_ok natBug01_mkgGen_ok natBug01_mutantDerive_loaded_ok
  natBug01_nonProtocol_loaded_ok natBug01_parse_ok natBug01_protocolCodecsCore_ok
  natBug01_protocolCoreSubCtxs_ok natBug01_protocolSession_ok
  natBug01_ro362_loaded_ok natBug01_rootKeyCreateChain_ok natBug01_sessionSerialize_ok
  natBug01_writable_ok
)

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Natural/Bug01`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := natBug01_parse_ok
  let cmd : Cmd := natBug01InitCmd
  let fs0 := initFsState (cliProcessInputs natBug01InitInp)
  let oBug : Outcome := cliExecEval (cliRunEval natBug01Hops) cmd fs0 synTInit.toList []
  obtain ⟨hpre_exec, hne_out⟩ := natBug01_init_exec
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inl rfl)
  have hascii_inp : ∀ a ∈ natBug01InitInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [natBug01InitInp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack natBug01InitInp.argv := by
    rw [natBug01InitInp_argv]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr synStA0_in_domain
  have hdirs : ∀ d ∈ natBug01InitInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams synStA0 cmd ((publicBundleOf synBundleB).files bundleDir)
      synTInit.toList [] (by intro d hd; simp [cmd, natBug01InitCmd] at hd; exact hd)
  have hfiles : ∀ f ∈ natBug01InitInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqInitInputsFor_partyAddress realPEParams synStA0 synBundleB synTInit
    change ∀ f ∈ (CryptoVerification.SignalSession.pqInitInputs realPEParams synStA0
      synBundleB synTInit).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (publicBundle_files_loadable synBundleB)
      (by simp [synTInit.toList_length]; decide) []
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file synTInit.toList) := by
    have hEq := pqInitInputsFor_partyAddress realPEParams synStA0 synBundleB synTInit
    dsimp only [fs0, natBug01InitFs0, natBug01InitInp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair synStA0 cmd
      (bundleFilesFlat_publicBundle synBundleB) synTInit.toList []
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .init (partyAddress .B).text bundleDir
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEval natBug01Hops fs0.entries (.init rName rDev (bytesOfString bundleDir)) {}
        [] synTInit.toList with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full natBug01FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full natBug01FullPlacement
  let hplMut : MutantCliStartupPlacement natBug01Pl 0x241ad0#64 :=
    { startup := natBug01FullPlacement.startup, mallocng := natBug01FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := natBug01FullPlacement.entry_eq,
      entry_ge_mmap_min := natBug01FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := natBug01FullPlacement.reg_frame_zero,
      cxa_fin_zero := natBug01FullPlacement.cxa_fin_zero,
      dereg_frame_zero := natBug01FullPlacement.dereg_frame_zero,
      init_arr0 := natBug01FullPlacement.init_arr0, init_arr1 := natBug01FullPlacement.init_arr1,
      init_arr2 := natBug01FullPlacement.init_arr2, fini_arr0 := natBug01FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies natBug01FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies natBug01FullPlacement.wire
  have hfmt_load : natBug01LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx natBug01Pl :=
    nonProtocol_to_cliRuntimeFmt natBug01_nonProtocol_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := natBug01InitInp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut natBug01TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => natBug01_carve_static hparse hl)
    (nonProtocol_to_core natBug01_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll natBug01_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    natBug01_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_init_ne hparse synX synStA0 synStA0_in_domain rfl
      synBundleB synTInit hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (natBug01Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp natBug01InitInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (natBug01LoadedCtx ∗ emp) s0.sp natBug01InitInp
      0x200040#64 0x241ad0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv natBug01Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv natBug01Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ natBug01LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        natBug01Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj natBug01_nonProtocol_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx natBug01Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (natBug01Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
      (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
    have hprost := protocolProstPrimitives_ok m natBug01FullPlacement.protocolFull.core
      (mainCtx_to_loaded natBug01_protocolCoreSubCtxs_ok.codecsCore)
      (mainCtx_to_loaded natBug01_protocolCoreSubCtxs_ok.allocDrop)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok.core)
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
        onExit natBug01Pl mainCtx m realCrypto.F realPqxdhPrims.K natBug01ProtocolOps
        (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_ratchetCore (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := False) (spqrRecvTerm := fun _ _ => False)
        (allowSetSessionState := False) (allowAllocFormat := True) (allowConsumeMk := False)
        (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
        (bobPre := fun _ _ _ _ _ _ _ => False) (bobEval := cliProtocolOps.bobEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := natBug01DeriveKeys realCrypto.F)
        (commitSpqrState := true)
        (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := True)
        hplStart hplFmt hrt hwire rfl natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok
        (fun _ => hfmt_load) (fun h => False.elim h)
        (fun sretPtr slicePtr dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok
            natBug01_protocolCodecsCore_ok sretPtr slicePtr dq bs pa sa)
        (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok
          natBug01_protocolCodecsCore_ok)
        (fun _ => natBug01_protocolSession_ok)
        (fun h => False.elim h) (fun h => False.elim h)
        (fun sretPtr secPtr dq secBs pa sa =>
          natBug01_handshake_keys_derive_sym_ok realCrypto.F m.Heap sretPtr secPtr dq secBs pa sa
            cliProtocolOps.callStack (by dsimp only [cliProtocolOps]; decide)
            natBug01FullPlacement.protocolFull.core (by decide)
            (mainCtx_to_loaded natBug01_mutantDerive_loaded_ok)
            (mainCtx_to_loaded natBug01_ro362_loaded_ok)
            (mainCtx_to_loaded natBug01_protocolCoreSubCtxs_ok.crypto)
            (nonProtocol_to_runtime hnp)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (cli_sha256_compress_of_nonProtocol natBug01FullPlacement natBug01InitInp Q0 s0.sp γ hnp hm_ctx pa sa)
            (cli_memset_uninit_of_nonProtocol natBug01FullPlacement hnp))
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun ⟨_, _, _, _, _, _, hpre, _, _⟩ => pure_intro hpre))
        (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok
          natBug01_rootKeyCreateChain_ok)
        (fun h => False.elim h)
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok
          natBug01_findRecvChain_ok)
        (fun h => False.elim h)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol natBug01FullPlacement hrt
            natBug01InitInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hterm, _, _⟩ =>
                pure_intro hterm))
        (fun h => False.elim h)
    let ext : CliExternalSubsystemDeps onExit natBug01Pl mainCtx m realCrypto.F realPqxdhPrims.K
        natBug01ProtocolOps cliStoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok.core
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_core natBug01FullPlacement hrt natBug01InitInp Q0
          s0.sp γ lseFlag hnp hlse mainCtx_to_maxLogOff hm_ctx
          (fun _ => cli_ck_message_keys_of_ctx natBug01FullPlacement natBug01InitInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded natBug01_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded natBug01_ckMsgKeys_ok) hm_ctx)
          (fun _ => cli_mkg_generate_keys_of_ctx natBug01FullPlacement natBug01InitInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded natBug01_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded natBug01_mkgGen_ok) hm_ctx)
          (fun _ => cli_ck_next_chain_key_of_ctx natBug01FullPlacement natBug01InitInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded natBug01_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded natBug01_ckNext_ok) hm_ctx)
          (fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
              pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
              srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
            abiCallOk_conseq
              (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
                macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
                sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
                counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
                natBug01FullPlacement.protocolFull.core hrt
                (mainCtx_to_loaded natBug01_protocolCoreSubCtxs_ok.core)
                (mainCtx_to_loaded natBug01_protocolCoreSubCtxs_ok.crypto)
                (mainCtx_to_loaded natBug01_codecs_ok) (nonProtocol_to_runtime hnp) hm_ctx
                (cli_sha256_compress_of_nonProtocol natBug01FullPlacement natBug01InitInp Q0 s0.sp γ hnp hm_ctx)
                (cli_memcpy_uninit_of_nonProtocol natBug01FullPlacement hnp)
                (cli_memset_uninit_of_nonProtocol natBug01FullPlacement hnp))
              (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
                dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl))
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_ckNext natBug01FullPlacement hrt
          natBug01InitInp Q0 s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded natBug01_protocolCoreSubCtxs_ok.crypto)
          (fun _ => mainCtx_to_loaded natBug01_ckNext_ok) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol natBug01FullPlacement natBug01TlsLayout
            natBug01InitInp Q0 s0.sp γ lseFlag featWord
            (Entails.trans (sepConj_elim_left _ _) natBug01_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt natBug01_nonProtocol_loaded_ok hfmt_load
          natBug01_protocolCoreSubCtxs_ok.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart natBug01_protocolCoreSubCtxs_ok.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt natBug01_nonProtocol_loaded_ok natBug01_protocolCoreSubCtxs_ok.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug01_nonProtocol_loaded_ok
          natBug01_protocolCoreSubCtxs_ok
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug01_nonProtocol_loaded_ok
          natBug01_protocolCoreSubCtxs_ok
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug01_nonProtocol_loaded_ok
          natBug01_protocolCoreSubCtxs_ok natBug01_sessionSerialize_ok
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug01_nonProtocol_loaded_ok
          natBug01_protocolCoreSubCtxs_ok
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hterm _ _ =>
          False.elim hterm }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll natBug01FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj natBug01_cliStoresDirPut_ok) hm_ctx
      natBug01FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    obtain ⟨hstk_init, hstk_dec, hstk_rt⟩ := hrmStack_bounds m natBug01ProtocolOps cliStoresSpqrOps
    have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx natBug01Pl :=
      Entails.trans hload_proj natBug01_cliHrm_loaded_ok
    have hhinit_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHandshakeInitCodeCtx natBug01Pl :=
      Entails.trans hload_proj natBug01_cliHandshakeInit_loaded_ok
    have htry_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx natBug01Pl :=
      Entails.trans hload_proj natBug01_cliTryDecrypt_loaded_ok
    have hpool_hs : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.HandshakeSmallPool
        onExit natBug01Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface
          natBug01FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm hwire
          hhrm_ctx (nonProtocol_to_wire hnp) ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv natBug01Pl) hplStart.cliAll.hrm hwire
        (nonProtocol_to_wire hnp) ext.runtimeCtx
    have hpool_rt : LibsignalBinary.Proofs.Cli.Ratchet.RatchetSmallPool onExit natBug01Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
          natBug01FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm
          hhrm_ctx ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv natBug01Pl)
    have hhs_c := LibsignalBinary.Proofs.Cli.Handshake.cliHandshakeContracts_ok m hpool_hs
      realCrypto.F realPqxdhPrims.K natBug01ProtocolOps cliStoresSpqrOps natBug01Hops
      (CliAbortRunEnv abortTidEnv) hplStart.cliAll.hrm natBug01FullPlacement.ndef_memcpy
      hhrm_ctx hhinit_ctx htry_ctx hm_ctx ext.protocol hs
      (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl rfl rfl
      (Nat.le_refl _) (Nat.le_refl _) hstk_init
      (fun _ => Nat.le_max_left _ _) (fun _ => Nat.le_max_left _ _) hstk_dec
    have hrt_c := LibsignalBinary.Proofs.Cli.Ratchet.cliRatchetContracts_ok m hpool_rt
      realCrypto.F realPqxdhPrims.K natBug01ProtocolOps cliStoresSpqrOps natBug01Hops
      (CliAbortRunEnv abortTidEnv) hplStart.cliAll.hrm natBug01FullPlacement.ndef_memcpy
      hhrm_ctx htry_ctx hm_ctx ext.protocol hs
      (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl rfl rfl
      (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_right _ _) hstk_rt
    have hrm : CliHrmContracts onExit natBug01Pl mainCtx m natBug01Hops (CliAbortRunEnv abortTidEnv) :=
      ⟨hhs_c.initiate_ok, hhs_c.decrypt_prekey_ok, hrt_c.encrypt_ok, hrt_c.decrypt_signal_ok⟩
    have hmain_deps : MainCalleeDeps onExit natBug01Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom natBug01Hops))
        (cliRunEval natBug01Hops) (cliRunPhys natBug01ProtocolOps natBug01Hops)
        (cliRunSlots natBug01ProtocolOps natBug01Hops) (cliRunStack m natBug01ProtocolOps natBug01Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m natBug01ProtocolOps natBug01Hops
            ext.protocol hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 natBug01InitInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom natBug01Hops) (cliRunEval natBug01Hops)
        (cliRunPhys natBug01ProtocolOps natBug01Hops) (cliRunSlots natBug01ProtocolOps natBug01Hops)
        (cliRunStack m natBug01ProtocolOps natBug01Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some synTInit.toList) [] [] (2 ^ 30) 130800,
      t.2.2, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some synTInit.toList) [] []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + natBug01ProtocolOps.callStack + natBug01HrmStack ≤ 6283264 :=
        cli_stack_main_le
      have hhs : natBug01Hops.hrmStack = natBug01HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length natBug01InitInp, natBug01InitInp_argv]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd natBug01InitInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr natBug01InitInp_argv k
            (transparentArgvPairs_cliInputs0_length natBug01InitInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le natBug01ProtocolOps cliStoresSpqrOps natBug01HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le 0
      have hsa_ok := mainValidSlots_default_le natBug01ProtocolOps cliStoresSpqrOps natBug01HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le 0
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          synTInit.toList.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < ([] : List (BitVec 8)).length) →
          cliRunDom natBug01Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v [])
            synTInit.toList ∧
          (∀ st' out, cliRunEval natBug01Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v [])
            synTInit.toList = .ok (st', out) →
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
             if synTInit.toList.length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < ([] : List (BitVec 8)).length) ∧
                (cliRunEval natBug01Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v [])
                  synTInit.toList).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]
        dsimp only
        have hcap : synTInit.toList.length ≤ FILE_CAP := by simp [synTInit.toList_length]; decide
        have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true := rfl
        have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < ([] : List (BitVec 8)).length) := by
          decide
        have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd [] = true := rfl
        have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
            maxPlaintextBytes < ([] : List (BitVec 8)).length) := by
          decide
        rw [show v.toCallVal rName rDev = .init rName rDev (bytesOfString bundleDir) from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v [] = [] from rfl]
        cases hre : cliRunEval natBug01Hops fs0.entries (.init rName rDev (bytesOfString bundleDir))
            {} [] synTInit.toList with
        | panic =>
          have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
          have ho : oBug = .aborted := by
            dsimp only [oBug]; unfold cliExecEval
            change (match parseCliAddress uuidTryParse (LibsignalBinary.Proofs.Cli.MainBridge8.cmdAddrBytes cmd) with | _ => _) = _
            rw [hparse_addr]
            simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
            dsimp only [cmd, natBug01InitCmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
              LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
              LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
            change (match cliRunEval natBug01Hops fs0.entries (.init rName rDev (bytesOfString bundleDir)) {}
              [] synTInit.toList with | _ => _) = _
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
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn natBug01Pl 1#64 0 ∗
          AtomSep.stdinStream [] ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv natBug01Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit natBug01Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init natBug01Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn natBug01Pl 1#64 0 ∗
            AtomSep.stdinStream [] ∗ CliHwStorageInv natBug01Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : synTInit.toList.length ≤ FILE_CAP := by simp [synTInit.toList_length]; decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true := rfl
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < ([] : List (BitVec 8)).length) := by
        decide
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd [] = true := rfl
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < ([] : List (BitVec 8)).length) := by
        decide
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .init rName rDev (bytesOfString bundleDir) from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v [] = [] from rfl]
      cases hre : cliRunEval natBug01Hops fs0.entries (.init rName rDev (bytesOfString bundleDir))
          {} [] synTInit.toList with
      | panic =>
        have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
        rw [ht2]; simp only [↓reduceIte]
        exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim _)
      | err =>
        have ht : t = ([], fs0.entries, false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 1 [] (fsView fs0) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, natBug01InitCmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval natBug01Hops fs0.entries (.init rName rDev (bytesOfString bundleDir)) {}
            [] synTInit.toList with | _ => _) = _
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
              (cliRunPhys natBug01ProtocolOps natBug01Hops) 0 ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots natBug01ProtocolOps natBug01Hops) 0 ≤ sa' ∧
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
          dsimp only [cmd, natBug01InitCmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval natBug01Hops fs0.entries (.init rName rDev (bytesOfString bundleDir)) {}
            [] synTInit.toList with | _ => _) = _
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
              (cliRunPhys natBug01ProtocolOps natBug01Hops) 0 ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots natBug01ProtocolOps natBug01Hops) 0 ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          refine pure_sepConj_intro_left ⟨by decide, hr0, ?_⟩ Entails.rfl
          rw [LibsignalBinary.Proofs.Cli.MainExecStartup2.fsView_eq_of_entries_eq
            (fs2 := { fs0 with entries := commitStoresEntries fs0.entries st' }) rfl]
          exact ho.symm

end BugInjection.Proofs.Computational.Natural.Bug01

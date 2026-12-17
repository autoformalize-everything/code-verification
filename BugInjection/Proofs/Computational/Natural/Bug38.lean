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
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.Handshake
import LibsignalBinary.Proofs.Cli.RatchetEncrypt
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
import BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk
import BugInjection.Proofs.Computational.SynPqxdh.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.SynPqxdh.Bug10Witness
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Witness
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecrypt
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Carve

/-!
# Computational Disproof Carrier of `Natural/Bug38` (`natural-38-triple-ratchet-decrypt-drops-spqr-state`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`natural-38-triple-ratchet-decrypt-drops-spqr-state` (`TripleRatchet::decrypt` drops `new_pqr_state`
from `spqr::recv` instead of committing it to `self.pqr_state`, so `sessions/alice.1` retains the
stale 158-byte initial SPQR state instead of the `≥ 200`-byte post-`recv` state).

## Proof Structure
1. **Static ELF64 carving (`NaturalBug38Carve`):** carves `mutantCliElfBytes` against `natBug38Pl`,
   aliasing all 71 pruned `CliAtoms` (only 4 atoms changed bytes) and discharging clean
   `CliHrmLoadedCtx`, `CliHandshakeInitCodeCtx`, all clean `Protocol` leaves, and the 3-atom
   `NatBug38TryDecryptLoadedCtx`.
2. **Patched machine-code contract (`NaturalBug38TryDecrypt`):** proves
   `natBug38_try_decrypt_with_state_ok` against `HandshakeTryDecrypt0.tryDecryptWithStateSpec`
   with `commitSpqrState := false` and discharges `spqr::recv` excuse-free via
   `cli_spqr_recv_zeroChunk_pool_of_nonProtocol`.
3. **Whole-process execution (`MutantStartup` + `MainExec`):** wires
   `cliHandshakeContracts_of_try_dom_ok`, `ratchet_encrypt_of_dom_ok`, and vacuous
   `decrypt_signal_ok` (`decSignalDom := False`) to drive `_start → main → exit` on `bug10RecvInp`.
4. **Pure separation (`NaturalBug38Witness` + `RefuteHelpers`):** mutant commits a strictly shorter
   `sessions/alice.1` record (`158` B vs `≥ 200` B `pqRatchetState`), refuting `CliPqxdhElfCorrect`
   via Clause 4 (`recv` pre-key).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Natural.Bug38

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
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.LibsignalSpqrV1 (spqrV1Init)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (wirePrekey)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs fsView maxPlaintextBytes partyAddress
  realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (smNewStackNeed signal_message_new_valid_sym_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP STDIN_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom)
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
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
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
  cli_handshake_keys_derive_of_ctx cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_initialize_bob_session_of_ctxs
  cli_kem_pub_key_len_of_nonProtocol cli_mkg_generate_keys_of_ctx cli_pksm_try_from_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol cli_protocolExtWire_of_nonProtocol
  cli_protocol_addr_fmt_of_nonProtocol cli_public_key_eq_of_nonProtocol
  cli_public_key_serialize_of_nonProtocol cli_ratchet_consume_mk_of_ctxs
  cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx
  cli_service_id_parse_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol cli_set_session_state_of_ctx
  cli_signal_msg_try_from_of_ctx cli_signal_msg_verify_mac_of_ctx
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
open BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk (synPqMsg0)
open BugInjection.Proofs.Computational.SynPqxdh.SpqrRecvNoDecaps (
  cli_spqr_recv_zeroChunk_pool_of_nonProtocol spqr_recv_zeroChunk_not_panic
)
open BugInjection.Proofs.Computational.SynPqxdh.Bug10Witness (
  bug10RecvInp bug10RecvInp_argv synCleanMsg synCleanMsg_bytes_le_cap synCleanMsg_inner_lt synRc
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Witness (
  natBug38Hops natBug38HrmStack natBug38ProtocolOps natBug38TryDecryptPred natBug38_recv_exec
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecrypt (
  natBug38TryDecryptAtom natBug38_try_decrypt_with_state_ok
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Carve (
  natBug38FullPlacement natBug38LoadedCtx natBug38Pl natBug38TlsLayout natBug38WritableInit
  natBug38_carve_static natBug38_ckMsgKeys_ok natBug38_ckNext_ok
  natBug38_cliHandshakeInit_loaded_ok natBug38_cliHrm_loaded_ok natBug38_cliStoresDirPut_ok
  natBug38_codecs_ok natBug38_consumeMk_ok natBug38_derive_ok natBug38_edwardsTorsionFree_ok
  natBug38_findRecvChain_ok natBug38_initBob_ok natBug38_mkgGen_ok
  natBug38_nonProtocol_loaded_ok natBug38_parse_ok natBug38_pqxdhAccept_ok natBug38_pqxdhCanon_ok
  natBug38_protocolCodecsCore_ok natBug38_protocolCoreSubCtxs_ok natBug38_protocolSession_ok
  natBug38_ratchetPanicLoc_ok natBug38_rootKeyCreateChain_ok
  natBug38_sessionSerialize_ok natBug38_setSessionState_ok natBug38_tryDecrypt_loaded_ok
  natBug38_vt115_eq natBug38_writable_ok
)

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private theorem natBug38_pqxdhCanon_pl :
    LibsignalBinary.Proofs.Protocol.Placement.ProtocolPqxdhCanonPlacement natBug38Pl := {}

set_option maxRecDepth 4096 in
private theorem natBug38_edwardsTf_pl :
    LibsignalBinary.Proofs.Crypto.Curve25519.Edwards.EdwardsTorsionFreePlacement natBug38Pl := {}

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Natural/Bug38`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := natBug38_parse_ok
  let cmd : Cmd := .recv (partyAddress .A)
  let stdinBs : List (BitVec 8) := wirePrekey :: synCleanMsg.bytes
  let coinsBs : List (BitVec 8) := keyToBytes32 synRc
  let fs0 := initFsState (cliProcessInputs bug10RecvInp)
  let oBug : Outcome := cliExecEval (cliRunEval natBug38Hops) cmd fs0 coinsBs stdinBs
  obtain ⟨hpre_exec, hne_out⟩ := natBug38_recv_exec
  have hpair := validAddressPair_partyAddress
  have hvA := validCliAddress_of_pair hpair .A
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvA cmd (Or.inr (Or.inr rfl))
  have hascii_inp : ∀ a ∈ bug10RecvInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [bug10RecvInp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack bug10RecvInp.argv := by
    rw [bug10RecvInp_argv]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr synStB0_in_domain
  have hdirs : ∀ d ∈ bug10RecvInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams synStB0 cmd [] coinsBs stdinBs (by intro _ h; cases h)
  have hfiles : ∀ f ∈ bug10RecvInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams synStB0 stdinBs synRc
    change ∀ f ∈ (CryptoVerification.SignalSession.pqRecvInputs realPEParams synStB0
      stdinBs synRc).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by simp [keyToBytes32]) stdinBs
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) = some (.file coinsBs) := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams synStB0 stdinBs synRc
    dsimp only [fs0, bug10RecvInp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair synStB0 cmd (by intro _ h; cases h)
      coinsBs stdinBs
  let rName := bytesOfString (partyAddress .A).name
  let rDev := BitVec.ofNat 8 (partyAddress .A).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress .A).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEval natBug38Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full natBug38FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full natBug38FullPlacement
  let hplMut : MutantCliStartupPlacement natBug38Pl 0x241ad0#64 :=
    { startup := natBug38FullPlacement.startup, mallocng := natBug38FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := natBug38FullPlacement.entry_eq,
      entry_ge_mmap_min := natBug38FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := natBug38FullPlacement.reg_frame_zero,
      cxa_fin_zero := natBug38FullPlacement.cxa_fin_zero,
      dereg_frame_zero := natBug38FullPlacement.dereg_frame_zero,
      init_arr0 := natBug38FullPlacement.init_arr0, init_arr1 := natBug38FullPlacement.init_arr1,
      init_arr2 := natBug38FullPlacement.init_arr2, fini_arr0 := natBug38FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies natBug38FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies natBug38FullPlacement.wire
  have hfmt_load : natBug38LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx natBug38Pl :=
    nonProtocol_to_cliRuntimeFmt natBug38_nonProtocol_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := bug10RecvInp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut natBug38TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => natBug38_carve_static hparse hl)
    (nonProtocol_to_core natBug38_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll natBug38_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    natBug38_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_recv_prekey_ne hparse synX synStB0 synStB0_in_domain
      synCleanMsg synRc synCleanMsg_bytes_le_cap synCleanMsg_inner_lt
      (fun _ _ h => by cases h) hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (natBug38Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp bug10RecvInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (natBug38LoadedCtx ∗ emp) s0.sp bug10RecvInp
      0x200040#64 0x241ad0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv natBug38Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv natBug38Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ natBug38LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        natBug38Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj natBug38_nonProtocol_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx natBug38Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (natBug38Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
      (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
    have hprost := protocolProstPrimitives_ok m natBug38FullPlacement.protocolFull.core
      (mainCtx_to_loaded natBug38_protocolCoreSubCtxs_ok.codecsCore)
      (mainCtx_to_loaded natBug38_protocolCoreSubCtxs_ok.allocDrop)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok.core)
    have hproto : CliExtProtocol onExit natBug38Pl mainCtx m realCrypto.F realPqxdhPrims.K
        natBug38ProtocolOps (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_ratchetCore (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := True)
        (spqrRecvTerm := fun s ms =>
          ms = synPqMsg0 ∧ ∃ pqr0, s = spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0)
        (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
        (dhRatchetEvict := true)
        (tryDecryptPred := natBug38TryDecryptPred realCrypto.F realPqxdhPrims.K cliProtocolOps)
        (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := cliProtocolOps.deriveKeys)
        (commitSpqrState := false)
        (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := True)
        hplStart hplFmt hrt hwire rfl natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok
        (fun _ => hfmt_load) (fun h => False.elim h)
        (fun sretPtr slicePtr dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok
            natBug38_protocolCodecsCore_ok sretPtr slicePtr dq bs pa sa)
        (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok
          natBug38_protocolCodecsCore_ok)
        (fun _ => natBug38_protocolSession_ok)
        (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
          natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok natBug38_setSessionState_ok)
        (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok natBug38_codecs_ok)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
          natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok natBug38_derive_ok)
        (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) hplStart hrt hwire
          natBug38_pqxdhCanon_pl natBug38_edwardsTf_pl
          natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok natBug38_pqxdhAccept_ok
          natBug38_initBob_ok natBug38_pqxdhCanon_ok natBug38_edwardsTorsionFree_ok
          (cli_spqr_initial_state_b2a_bounded_of_nonProtocol natBug38FullPlacement hrt
            bug10RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide)))
        (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok
          natBug38_rootKeyCreateChain_ok)
        (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart
          natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok natBug38_mkgGen_ok)
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok natBug38_findRecvChain_ok)
        (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp) hplStart hrt hwire
          natBug38TlsLayout rfl natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok
          natBug38_findRecvChain_ok natBug38_consumeMk_ok natBug38_ratchetPanicLoc_ok)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol natBug38FullPlacement hrt
            bug10RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa =>
          cli_spqr_recv_zeroChunk_pool_of_nonProtocol natBug38FullPlacement hrt hplFmt
            bug10RecvInp Q0 s0.sp γ lseFlag hnp (mainCtx_to_loaded hfmt_load) hlse
            mainCtx_to_maxLogOff hm_ctx stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)
        (fun h => False.elim h)
    let ext : CliExternalSubsystemDeps onExit natBug38Pl mainCtx m realCrypto.F realPqxdhPrims.K
        natBug38ProtocolOps cliStoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok.core
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_core natBug38FullPlacement hrt bug10RecvInp Q0
          s0.sp γ lseFlag hnp hlse mainCtx_to_maxLogOff hm_ctx
          (fun _ => cli_ck_message_keys_of_ctx natBug38FullPlacement bug10RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded natBug38_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded natBug38_ckMsgKeys_ok) hm_ctx)
          (fun _ => cli_mkg_generate_keys_of_ctx natBug38FullPlacement bug10RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded natBug38_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded natBug38_mkgGen_ok) hm_ctx)
          (fun _ => cli_ck_next_chain_key_of_ctx natBug38FullPlacement bug10RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded natBug38_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded natBug38_ckNext_ok) hm_ctx)
          (fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
              pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
              srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
            abiCallOk_conseq
              (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
                macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
                sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
                counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
                natBug38FullPlacement.protocolFull.core hrt
                (mainCtx_to_loaded natBug38_protocolCoreSubCtxs_ok.core)
                (mainCtx_to_loaded natBug38_protocolCoreSubCtxs_ok.crypto)
                (mainCtx_to_loaded natBug38_codecs_ok) (nonProtocol_to_runtime hnp) hm_ctx
                (cli_sha256_compress_of_nonProtocol natBug38FullPlacement bug10RecvInp Q0 s0.sp γ hnp hm_ctx)
                (cli_memcpy_uninit_of_nonProtocol natBug38FullPlacement hnp)
                (cli_memset_uninit_of_nonProtocol natBug38FullPlacement hnp))
              (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
                dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl))
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_ckNext natBug38FullPlacement hrt
          bug10RecvInp Q0 s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded natBug38_protocolCoreSubCtxs_ok.crypto)
          (fun _ => mainCtx_to_loaded natBug38_ckNext_ok) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol natBug38FullPlacement natBug38TlsLayout
            bug10RecvInp Q0 s0.sp γ lseFlag featWord
            (Entails.trans (sepConj_elim_left _ _) natBug38_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt natBug38_nonProtocol_loaded_ok hfmt_load
          natBug38_protocolCoreSubCtxs_ok.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart natBug38_protocolCoreSubCtxs_ok.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt natBug38_nonProtocol_loaded_ok natBug38_protocolCoreSubCtxs_ok.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug38_nonProtocol_loaded_ok
          natBug38_protocolCoreSubCtxs_ok
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug38_nonProtocol_loaded_ok
          natBug38_protocolCoreSubCtxs_ok
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug38_nonProtocol_loaded_ok
          natBug38_protocolCoreSubCtxs_ok natBug38_sessionSerialize_ok
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire natBug38_nonProtocol_loaded_ok
          natBug38_protocolCoreSubCtxs_ok
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm _ _ =>
          False.elim (spqr_recv_zeroChunk_not_panic hterm hpan) }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll natBug38FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj natBug38_cliStoresDirPut_ok) hm_ctx
      natBug38FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    obtain ⟨hstk_init, hstk_dec, hstk_rt⟩ := hrmStack_bounds m natBug38ProtocolOps cliStoresSpqrOps
    have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx natBug38Pl :=
      Entails.trans hload_proj natBug38_cliHrm_loaded_ok
    have hhinit_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHandshakeInitCodeCtx natBug38Pl :=
      Entails.trans hload_proj natBug38_cliHandshakeInit_loaded_ok
    have htd_ctx : mainCtx ⊢ BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecrypt.NatBug38TryDecryptLoadedCtx natBug38Pl :=
      Entails.trans hload_proj natBug38_tryDecrypt_loaded_ok
    have hpool_hs : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.HandshakeSmallPool
        onExit natBug38Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface
          natBug38FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm hwire
          hhrm_ctx (nonProtocol_to_wire hnp) ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv natBug38Pl) hplStart.cliAll.hrm hwire
        (nonProtocol_to_wire hnp) ext.runtimeCtx
    have htd_addr : natBug38Pl.atomAddr tryDecryptWithStateAtom.id =
        natBug38Pl.atomAddr natBug38TryDecryptAtom.id := by decide
    have htry_hs := fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp' pA sA =>
      htd_addr ▸ natBug38_try_decrypt_with_state_ok m realCrypto.F realPqxdhPrims.K
        natBug38ProtocolOps (CliAbortPre abortTidEnv) hplStart.cliAll.hrm htd_ctx ext.runtimeCtx
        hm_ctx ext.protocol ext.protocol_addr_fmt_ok natBug38_vt115_eq
        (fun _ _ _ _ _ _ _ _ h => h) (by simp [natBug38ProtocolOps])
        sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp' pA sA rfl rfl
    have hhs_c := LibsignalBinary.Proofs.Cli.Handshake.cliHandshakeContracts_of_try_dom_ok m hpool_hs
      realCrypto.F realPqxdhPrims.K natBug38ProtocolOps cliStoresSpqrOps natBug38Hops
      (CliAbortRunEnv abortTidEnv) hplStart.cliAll.hrm hhrm_ctx hhinit_ctx hm_ctx
      ext.protocol hs htry_hs (cliAbortRunEnv_with_fsEntries abortTidEnv)
      (fun _ _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) rfl rfl
      (Nat.le_refl _) (Nat.le_refl _) hstk_init
      (fun _ => Nat.le_max_left _ _) (fun _ => Nat.le_max_left _ _) hstk_dec
    have henc_rt := fun sr pp rp lp sp ip np dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp' pa sa =>
      LibsignalBinary.Proofs.Cli.RatchetEncrypt.ratchet_encrypt_of_dom_ok m realCrypto.F realPqxdhPrims.K
        natBug38ProtocolOps cliStoresSpqrOps natBug38Hops (CliAbortRunEnv abortTidEnv)
        sr pp rp lp sp ip np dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp' pa sa
        hplStart.cliAll.hrm hhrm_ctx hm_ctx ext.protocol hs
        (cliAbortRunEnv_with_fsEntries abortTidEnv) (fun _ _ _ _ _ _ _ _ _ _ h => h) rfl
        (Nat.le_max_right _ _) (Nat.le_max_right _ _) hstk_rt
    have hrm : CliHrmContracts onExit natBug38Pl mainCtx m natBug38Hops (CliAbortRunEnv abortTidEnv) :=
      ⟨hhs_c.initiate_ok, hhs_c.decrypt_prekey_ok, henc_rt,
       fun sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp' pa sa =>
         LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
           (sepConj_elim_left _ _).trans
             (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdom, _, _⟩ =>
               pure_intro hdom)⟩
    have hmain_deps : MainCalleeDeps onExit natBug38Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom natBug38Hops))
        (cliRunEval natBug38Hops) (cliRunPhys natBug38ProtocolOps natBug38Hops)
        (cliRunSlots natBug38ProtocolOps natBug38Hops) (cliRunStack m natBug38ProtocolOps natBug38Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m natBug38ProtocolOps natBug38Hops
            ext.protocol hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 bug10RecvInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom natBug38Hops) (cliRunEval natBug38Hops)
        (cliRunPhys natBug38ProtocolOps natBug38Hops) (cliRunSlots natBug38ProtocolOps natBug38Hops)
        (cliRunStack m natBug38ProtocolOps natBug38Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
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
      have hsm : 143152 + natBug38ProtocolOps.callStack + natBug38HrmStack ≤ 6283264 :=
        cli_stack_main_le
      have hhs : natBug38Hops.hrmStack = natBug38HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length bug10RecvInp, bug10RecvInp_argv]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd bug10RecvInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr bug10RecvInp_argv k
            (transparentArgvPairs_cliInputs0_length bug10RecvInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le natBug38ProtocolOps cliStoresSpqrOps natBug38HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le stdinBs.length
      have hsa_ok := mainValidSlots_default_le natBug38ProtocolOps cliStoresSpqrOps natBug38HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le stdinBs.length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          coinsBs.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) →
          cliRunDom natBug38Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs ∧
          (∀ st' out, cliRunEval natBug38Hops fs0.entries (v.toCallVal pn pd) {}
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
        exact decide_eq_true (by have := synCleanMsg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := by
        intro h; cases h.1
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
        dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, STDIN_CAP]
        exact decide_eq_true (by have := synCleanMsg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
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
                (cliRunEval natBug38Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs)
                  coinsBs).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]
        dsimp only
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
        cases hre : cliRunEval natBug38Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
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
            change (match cliRunEval natBug38Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with | _ => _) = _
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
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn natBug38Pl 1#64 0 ∗
          AtomSep.stdinStream stdinBs ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv natBug38Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit natBug38Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init natBug38Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn natBug38Pl 1#64 0 ∗
            AtomSep.stdinStream stdinBs ∗ CliHwStorageInv natBug38Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : coinsBs.length ≤ FILE_CAP := by simp [coinsBs, keyToBytes32]; decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
        dsimp only [v, LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, STDIN_CAP]
        exact decide_eq_true (by have := synCleanMsg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := by
        intro h; cases h.1
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
        dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, STDIN_CAP]
        exact decide_eq_true (by have := synCleanMsg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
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
      cases hre : cliRunEval natBug38Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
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
          change (match cliRunEval natBug38Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with | _ => _) = _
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
              (cliRunPhys natBug38ProtocolOps natBug38Hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots natBug38ProtocolOps natBug38Hops) stdinBs.length ≤ sa' ∧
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
          change (match cliRunEval natBug38Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with | _ => _) = _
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
              (cliRunPhys natBug38ProtocolOps natBug38Hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots natBug38ProtocolOps natBug38Hops) stdinBs.length ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          refine pure_sepConj_intro_left ⟨by decide, hr0, ?_⟩ Entails.rfl
          rw [LibsignalBinary.Proofs.Cli.MainExecStartup2.fsView_eq_of_entries_eq
            (fs2 := { fs0 with entries := commitStoresEntries fs0.entries st' }) rfl]
          exact ho.symm

end BugInjection.Proofs.Computational.Natural.Bug38

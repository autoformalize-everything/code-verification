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
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Runtime.Utf8Core
import LibsignalBinary.Proofs.Runtime.StartupCli.StackProj
import LibsignalBinary.Proofs.Runtime.PanicHookSpec
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.RatchetEncrypt
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainExecDefs
import LibsignalBinary.Proofs.Cli.MainExecParse1
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkPanicHookBase
import LibsignalBinary.Proofs.Cli.LinkPanicHookEnv
import LibsignalBinary.Proofs.Cli.LinkPanicHookSync
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1b.StripExecStartup
import BugInjection.Proofs.Computational.Tier1b.PanicFmtAny
import BugInjection.Proofs.Computational.Tier1b.Bug17Witness
import BugInjection.Proofs.Computational.Bug17.Carve
import BugInjection.Proofs.Computational.Bug17.MainSendKit
import BugInjection.Proofs.Computational.Bug17.MainSend

/-!
# Computational Disproof Carrier of `Synthetic/Bug17` (`synthetic-pre-abort-stdout-exfil`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-pre-abort-stdout-exfil` (`main.rs` writes `identity-key-pair` and plaintext `stdin`
to `stdout` after `write_stdout(out)` on `send`, then aborts via `panic!`).

## Proof Structure
1. **Stripped-execute ELF64 carving (`Bug17.Carve`):** carves `mutantCliElfBytes` under
   `stripExecMem (inRange 0x29f000 0x2d7000)` (`Perm.rx → Perm.ro` over all `libcrux_ml_kem`
   and `libcrux_sha3` code), certifying `NoWeirdExec` (`bug17_exec_are_rx`) and
   `¬ CliReachesSampleNttStuck` (`bug17_not_reaches_sampleNtt`) via `inRange` + trampoline checks.
2. **Send-only `run` + mutated `main` abort (`MainRun.cli_run_send_ok` + `Bug17.MainSend{1,2}`):**
   proves `bug17_main_send_abort_ok` on `bug17SendInp` (post-`init` + 1-`send` state whose SPQR
   V1 state is `.keysSampled`, performing zero ML-KEM calls), showing that mutated `main` commits
   `st'`, flushes `outBs ++ bug17IdKeyPairBytes ++ bug17Plaintext` to `stdout`, and calls
   `panic_fmt` → `SIGABRT` (`signal = some 6`, `stdout ≠ []`).
3. **Whole-process adequacy & refutation (`StripExecStartup` + `ComputationalDisproof`):**
   obtains a real `ProcessExitsWith Program.pureMem s0 out` with `out.signal = some 6 ∧ out.stdout ≠ []`
   and `¬ CliReachesSampleNttStuck elf bug17SendInp`; since `OutcomeMatchesProcess .aborted`
   requires `out.stdout = []`, `cliRun elf bug17SendInp = none`, refuting `CliPqxdhElfCorrect`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug17

open Arm64
open Arm64.Process (ProcessOutcome bytesOfString initFsState)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches StackBelow
  CodeAtomLoaded BssDataAtomInit emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsTo_append
  ptsTo_va_bound stdinStream stdoutStream stderrStream fsEntries fdCredit sigActionsOwn
  sigMaskOwn sigPendingOwn tpidrOwn false_elim pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim
  sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepConj_elim_right sepForall_intro sepImp_intro
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr execveEnvpPtr)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8 copyTlsTp8_mod8)
open VerifiedLibraries.RustStd (
  rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.E2E (UnreachedPqxdhPrimitives)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs cliRun maxPlaintextBytes
  partyAddress realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  TransparentExecveStackLayout transparentArgvPairs
)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackProj (
  envp_null_ptsTo valid_and_sp
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (
  transparent_argvPtr_tail_bound
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookWritableInit)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (signal_message_new_valid_sym_ok)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolFullLoadedCtx_to_allocDrop protocolFullLoadedCtx_to_codecs
  protocolFullLoadedCtx_to_codecsCoreNoTryFrom protocolFullLoadedCtx_to_core
  protocolFullLoadedCtx_to_crypto protocolFullLoadedCtx_to_findRecvChain
  protocolFullLoadedCtx_to_ratchetPqxdh
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  protocolRatchetPqxdhCtx_to_handshakeKeysDerive
  protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
)
open LibsignalBinary.Proofs.Cli.StoresDefs (idKeyPairFileBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  StoresState parseCliAddress CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  cliRunDom cliRunEval cliRunPhys cliRunSlots cliRunStack
)
open LibsignalBinary.Proofs.Cli.MainRun (cliRunSendBoundedDom cli_run_send_ok)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  COMMIT_ENTRY_PHYS COMMIT_ENTRY_SLOTS COMMIT_PHYS COMMIT_SLOTS
  coinsPathBytes cmdSendBytes commitStoresEntries
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliInputs0 cliInputs0_valid cliMainSym cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliMainStartupCtx CliMainSpatialPre
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2OnExit)
open LibsignalBinary.Proofs.Cli.MainBridge2 (validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  mainValidPhys_default_le mainValidSlots_default_le
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable pqInputsFor_coins_entry
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqSendInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps hrmStack_bounds mkCliExtStoresSpqr mkCliParseExtDeps mkCliStoresExtDeps
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots
  cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (EmptyEnviron)
open LibsignalBinary.Proofs.Cli.LinkPanicHookSync (is_zero_slow_path_sym_ok)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full panicHookExtraPlacement_of_full
  cliPanicLocContracts_of_nonProtocolNoMlKem
  cli_memcpy_uninit_of_nonProtocolNoMlKem cli_memset_uninit_of_nonProtocolNoMlKem
  mainCtx_to_lse mainCtx_to_mCtx mainCtx_to_maxLogOff
  noMlKem_to_cliAll noMlKem_to_memcpy noMlKem_to_panicHook noMlKem_to_panicHookExtra
  noMlKem_to_runtime noMlKem_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full noMlKem_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_decode_varint_slow_gib2_of_nonProtocolNoMlKem cli_spqr_initial_state_of_nonProtocolNoMlKem
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cli_sha256_compress_of_nonProtocolNoMlKem
  cliSpqrSendExtDeps_of_nonProtocolNoMlKem cliSpqrSendPanicExtDeps_of_nonProtocolNoMlKem
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (protocolExtWire_of_loaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCoreNoMlKem
  cli_decode_varint_slow_of_nonProtocolNoMlKem cli_handshake_keys_derive_of_noMlKem
  cli_identity_key_decode_of_nonProtocolNoMlKem cli_identity_key_pair_try_from_of_nonProtocolNoMlKem
  cli_kem_pub_key_len_of_nonProtocolNoMlKem cli_pre_key_record_deserialize_of_nonProtocolNoMlKem
  cli_protocolExtWire_of_nonProtocolNoMlKem cli_protocol_addr_fmt_of_nonProtocolNoMlKem
  cli_public_key_eq_of_nonProtocolNoMlKem cli_public_key_serialize_of_nonProtocolNoMlKem
  cli_ratchet_find_recv_ck_of_noMlKem cli_root_key_create_chain_of_noMlKem
  cli_service_id_parse_of_nonProtocolNoMlKem cli_session_record_deserialize_of_nonProtocolNoMlKem
  cli_session_record_serialize_of_nonProtocolNoMlKem
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement mutantMkMallocngGib2OnExit
)
open BugInjection.Proofs.Computational.Tier1b.StripExecStartup (
  cli_mutant_runsTo_stripExec_abort_gib2
)
open BugInjection.Proofs.Computational.Tier1b.PanicFmtAny (PanicHookAbortPreAny)
open BugInjection.Proofs.Computational.Tier1b.Bug17Witness (
  bug17Hops bug17HrmStack bug17IdKeyPairBytes bug17OtrSendPre bug17Plaintext
  bug17ProtocolOps bug17SendInp bug17SendInp_argv bug17SendSeed bug17SignalMessageNew
  bug17StA2 bug17StoresSpqrOps bug17_send_exec bug17_stA2_in_domain emptyStoresState
  idKeyPairPathBytes
)
open BugInjection.Proofs.Computational.Bug17.Carve (
  bug17FullPlacement bug17LoadedCtx bug17MainAtom bug17Pl bug17TlsLayout bug17WritableInit
  bug17_carve_static bug17_cliHrm_loaded_ok bug17_cliParse_loaded_ok
  bug17_cliSrcStr_loaded_ok bug17_cliStoresDirPut_ok bug17_exec_are_rx bug17_mutantMain_loaded_ok
  bug17_nonProtocolNoMlKem_loaded_ok bug17_not_reaches_sampleNtt
  bug17_panicLoc_loaded_ok bug17_panicStr_loaded_ok bug17_parse_ok
  bug17_protocolCoreSubCtxs_ok bug17_protocolFull_loaded_ok
  bug17_startupCli_loaded_ok bug17_startupCore_loaded_ok bug17_writable_ok
)
open BugInjection.Proofs.Computational.Bug17.MainSendKit (
  Bug17MainDeps bug17MainStackNeed
)
open BugInjection.Proofs.Computational.Bug17.MainSend (bug17_main_send_abort_ok)

private theorem utf8ValidateAux_ascii : ∀ (bs : List (BitVec 8)) (idx : Nat),
    (∀ b ∈ bs, b.toNat < 0x80) → LibsignalBinary.Proofs.Runtime.Defs.utf8ValidateAux idx bs = none
  | [], _, _ => by unfold LibsignalBinary.Proofs.Runtime.Defs.utf8ValidateAux; rfl
  | b :: rest, idx, h => by
      rw [LibsignalBinary.Proofs.Runtime.Utf8Core.utf8ValidateAux_step_ascii
        (h b (List.mem_cons_self ..))]
      exact utf8ValidateAux_ascii rest (idx + 1) fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private theorem dup_ctx_local {ctx P Q : SepProp} [SepPersistent ctx]
    (hp : ctx ⊢ P) (hq : ctx ⊢ Q) : ctx ⊢ P ∗ Q :=
  Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono hp hq)

private theorem execveEnvpPtr_align8_local {sp0 : BitVec 64} (hsp : sp0.toNat % 16 = 0)
    (inputs : Arm64.Process.ProcessInputs) :
    (execveEnvpPtr sp0 inputs).toNat % 8 = 0 := by
  dsimp only [execveEnvpPtr]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem mainCtx_to_emptyEnviron_bug17 {onExit : ProcessOutcome → Prop}
    {m : VerifiedLibraries.Mallocng.MallocngIface onExit bug17Pl}
    {ExtraLoaded : SepProp} [SepPersistent ExtraLoaded]
    {sp0 : BitVec 64} {i : CryptoVerification.SignalSession.Inputs}
    {phdrAddr entryAddr tp : BitVec 64} {phnum : Nat}
    {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      EmptyEnviron bug17Pl .discarded .discarded (execveEnvpPtr sp0 (cliInputs0 i)) := by
  let ctx := CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
  have henvPtr : ctx ⊢ ptsToU64 (bug17Pl.symAddr "__environ") .discarded
      (execveEnvpPtr sp0 (cliInputs0 i)) := by
    dsimp only [ctx, CliMainStartupCtx]; sep_frame
  have hstk : ctx ⊢ TransparentExecveStackLayout sp0 (cliInputs0 i) phdrAddr 56 phnum entryAddr := by
    dsimp only [ctx, CliMainStartupCtx]; sep_frame
  have hnull0 : TransparentExecveStackLayout sp0 (cliInputs0 i) phdrAddr 56 phnum entryAddr ⊢
      ptsToU64 (execveEnvpPtr sp0 (cliInputs0 i)) .discarded 0#64 := by
    have h := envp_null_ptsTo (sp := sp0) (inputs := cliInputs0 i)
      (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr)
    have henvp_nil : (cliInputs0 i).envp = [] := rfl
    simpa [henvp_nil] using h
  have hnull : ctx ⊢ ptsToU64 (execveEnvpPtr sp0 (cliInputs0 i)) .discarded 0#64 :=
    Entails.trans hstk hnull0
  have hvsp : ctx ⊢ ⌜(cliInputs0 i).Valid ∧ sp0 = _ ∧ sp0.toNat % 16 = 0⌝ :=
    Entails.trans hstk valid_and_sp
  have hbnd : ctx ⊢ ⌜(execveEnvpPtr sp0 (cliInputs0 i)).toNat + 8 ≤ USER_VA_LIMIT⌝ := by
    refine Entails.trans hnull ?_
    simpa [AtomSep.ptsToU64, leBytes64] using
      ptsTo_va_bound (addr := execveEnvpPtr sp0 (cliInputs0 i)) (dq := .discarded)
        (bs := leBytes64 0#64) (by decide)
  refine Entails.trans (dup_ctx_local hvsp (dup_ctx_local hbnd (dup_ctx_local henvPtr hnull))) ?_
  apply pure_sepConj_elim_left; rintro ⟨_, _, hsp16⟩
  apply pure_sepConj_elim_left; intro hbnd_va
  have hbnd8 : (execveEnvpPtr sp0 (cliInputs0 i)).toNat + 8 ≤ 2 ^ 64 := by
    dsimp only [USER_VA_LIMIT] at hbnd_va; omega
  have hpure_env : (execveEnvpPtr sp0 (cliInputs0 i)).toNat % 8 = 0 ∧
      (execveEnvpPtr sp0 (cliInputs0 i)).toNat + 8 ≤ 2 ^ 64 ∧
      (bug17Pl.symAddr "__environ").toNat % 8 = 0 ∧
      (bug17Pl.symAddr "__environ").toNat + 8 ≤ 2 ^ 64 :=
    ⟨execveEnvpPtr_align8_local hsp16 (cliInputs0 i), hbnd8,
      bug17FullPlacement.extra.environ_align, bug17FullPlacement.extra.environ_bound⟩
  dsimp only [EmptyEnviron]
  exact pure_sepConj_intro_left hpure_env (by sep_perm)

private theorem cliAbortEnv_to_wand_any {outBs : List (BitVec 8)}
    {entries' : FsPath → Option FsEntry} :
    CliAbortEnv bug17Pl (copyTlsTp8 (bug17Pl.atomAddr builtin_tlsAtom.id)) mutantCliBinPtTlsInitBytes ⊢
      (∀ₛ outNow : List (BitVec 8),
        ⌜outNow = [] ++ outBs ++ bug17IdKeyPairBytes ++ bug17Plaintext⌝ -∗
        (stdoutStream outNow ∗ fsEntries .full entries') -∗
          PanicHookAbortPreAny (fun out => out.signal = some 6 ∧ out.stdout ≠ [])
            bug17Pl (copyTlsTp8 (bug17Pl.atomAddr builtin_tlsAtom.id))) := by
  let onExit : ProcessOutcome → Prop := fun out => out.signal = some 6 ∧ out.stdout ≠ []
  let tp := copyTlsTp8 (bug17Pl.atomAddr builtin_tlsAtom.id)
  change CliAbortEnv bug17Pl tp mutantCliBinPtTlsInitBytes ⊢ _
  have htp_mod : tp.toNat % 8 = 0 := copyTlsTp8_mod8 (bug17Pl.atomAddr builtin_tlsAtom.id)
  have hp16_bnd : (tp + 0x10#64).toNat + 80 ≤ 2 ^ 64 := bug17FullPlacement.tp_tls_bound
  have hp16_mod : (tp + 0x10#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; change (tp.toNat + 16) % 2 ^ 64 % 8 = 0; omega
  have hp40_eq : tp + 0x40#64 = (tp + 0x10#64) + 48#64 := by
    rw [BitVec.add_assoc]; rfl
  have hp40_nat : (tp + 0x40#64).toNat = (tp + 0x10#64).toNat + 48 := by
    rw [hp40_eq, BitVec.toNat_add]; change ((tp + 0x10#64).toNat + 48) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have htls40_align : (tp + 0x40#64).toNat % 8 = 0 := by omega
  have htls40_bound : (tp + 0x40#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have htlen : mutantCliBinPtTlsInitBytes.length = 48 := bug17TlsLayout.tdata_len
  have hrep32 : List.replicate 32 (0#8 : BitVec 8) =
      List.replicate 24 0#8 ++ List.replicate 8 0#8 := rfl
  have hsplit_tls :
      ptsTo (tp + 16#64) .full (mutantCliBinPtTlsInitBytes ++ List.replicate 32 0#8) ⊢
        ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) := by
    rw [hrep32]
    have hb1 : mutantCliBinPtTlsInitBytes.length +
        (List.replicate 24 (0#8 : BitVec 8) ++ List.replicate 8 (0#8 : BitVec 8)).length ≤
        2 ^ 64 := by simp [htlen]
    rw [ptsTo_append (addr := tp + 16#64) (dq := .full) (bs1 := mutantCliBinPtTlsInitBytes) hb1]
    have hadj : (tp + 16#64) + BitVec.ofNat 64 mutantCliBinPtTlsInitBytes.length = tp + 0x40#64 := by
      rw [htlen]; exact hp40_eq.symm
    rw [hadj]
    have hb2 : (List.replicate 24 (0#8 : BitVec 8)).length +
        (List.replicate 8 (0#8 : BitVec 8)).length ≤ 2 ^ 64 := by simp
    rw [ptsTo_append (addr := tp + 0x40#64) (dq := .full) (bs1 := List.replicate 24 0#8)
      (bs2 := List.replicate 8 0#8) hb2]
    sep_frame
  refine sepForall_intro fun outNow => sepImp_intro ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜outNow = [] ++ outBs ++ bug17IdKeyPairBytes ++ bug17Plaintext⌝ ∗
      CliAbortEnv bug17Pl tp mutantCliBinPtTlsInitBytes) ?_
  refine pure_sepConj_elim_left fun houtNow => sepImp_intro ?_
  dsimp only [CliAbortEnv, PanicHookAbortPreAny]
  refine Entails.trans ?_ (sepExists_intro _ Dfrac.full)
  refine Entails.trans ?_ (sepExists_intro _ (fun _ => ({} : Arm64.SigAction)))
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine Entails.trans ?_ (sepExists_intro _ outNow)
  refine Entails.trans ?_ (sepExists_intro _ entries')
  have hpure : (tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 24 ≤ 2 ^ 64 ∧
      (({} : Arm64.SigAction)).handler = Arm64.SIG_DFL ∧
      (0#64 &&& Arm64.SIGABRT_BIT) = 0#64 ∧
      (∀ errBytes (fs : Arm64.FsState),
        fs.entries = entries' →
        onExit { exitCode := 134#64, signal := some 6, stdout := outNow,
                 stderr := errBytes, fs := fs }) := by
    refine ⟨htls40_align, htls40_bound, rfl, by simp, fun _ _ _ => ⟨rfl, ?_⟩⟩
    rw [houtNow]; intro hnil
    have hlen := congrArg List.length hnil
    simp [bug17Plaintext] at hlen
  refine pure_sepConj_intro_left hpure ?_
  have hkeep :
      (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 168#64) .discarded 1#32 ∗
        ptsTo (tp + 16#64) .full (mutantCliBinPtTlsInitBytes ++ List.replicate 32 0#8) ∗
        AtomSep.RWDataAtomInit VerifiedLibraries.RustStd.rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom bug17Pl ∗
        BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom bug17Pl ∗
        PanicHookWritableInit bug17Pl ∗
        BssDataAtomInit VerifiedLibraries.MuslRust.abort_lockAtom bug17Pl ∗
        sigActionsOwn (fun _ => {}) ∗ AtomSep.sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗
        sigPendingOwn 0#64 ∗ AtomSep.fdOwn 1#64 .full AtomSep.stdioOutFdEntry ∗
        AtomSep.fdOwn 2#64 .full AtomSep.stdioOutFdEntry ∗ stderrStream []) ∗
      (stdoutStream outNow ∗ fsEntries .full entries') ⊢
      ptsTo (tp + 16#64) .full (mutantCliBinPtTlsInitBytes ++ List.replicate 32 0#8) ∗
      BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom bug17Pl ∗
      PanicHookWritableInit bug17Pl ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗
      sigPendingOwn 0#64 ∗ stdoutStream outNow ∗ stderrStream [] ∗ fsEntries .full entries' := by
    sep_frame
  refine Entails.trans hkeep ?_
  sep_rw [hsplit_tls]
  sep_perm

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug17`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug17_parse_ok
  let cmd : Cmd := .send (partyAddress .B)
  let stdinBs : List (BitVec 8) := bug17Plaintext
  let coinsBs : List (BitVec 8) := bug17SendSeed.toList
  let fs0 := initFsState (cliProcessInputs bug17SendInp)
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let addrBs := bytesOfString (partyAddress .B).text
  obtain ⟨hpre_exec, idPeerK, idPeerV, sessK, sessV, outBs,
      heval_run, hcommit_ok, hout_lt, hik_file, hik_anc, hik_le⟩ := bug17_send_exec
  let st' : StoresState := { identityPeers := [(idPeerK, idPeerV)], sessions := [(sessK, sessV)] }
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inr (Or.inl rfl))
  have hascii_inp : ∀ a ∈ bug17SendInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [bug17SendInp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack bug17SendInp.argv := by
    rw [bug17SendInp_argv]; exact hfit
  have hdomFor := (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr bug17_stA2_in_domain
  have hdirs : ∀ d ∈ bug17SendInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams bug17StA2 cmd [] coinsBs stdinBs
      (by intro _ h; cases h)
  have hfiles : ∀ f ∈ bug17SendInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqSendInputsFor_partyAddress realPEParams bug17StA2 stdinBs bug17SendSeed
    change ∀ f ∈ (CryptoVerification.SignalSession.pqSendInputs realPEParams bug17StA2
      stdinBs bug17SendSeed).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by decide) stdinBs
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file coinsBs) := by
    have hEq := pqSendInputsFor_partyAddress realPEParams bug17StA2 stdinBs bug17SendSeed
    dsimp only [fs0, bug17SendInp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair bug17StA2 cmd (extra := [])
      (by intro _ h; cases h) coinsBs stdinBs
  have hcoins_anc : Arm64.ancestorWalkErrno? { entries := fs0.entries }
      (AtomSep.cStringOfBytes coinsPathBytes) = none := by
    rw [show AtomSep.cStringOfBytes coinsPathBytes = "coins" by decide]; rfl
  have hrun_dom : cliRunSendBoundedDom bug17Hops fs0.entries (.send rName rDev) {} stdinBs coinsBs := by
    have hp := (hpre_exec rName rDev hparse_addr (by decide) (by decide) (by decide)).1
    exact ⟨⟨rName, rDev, rfl⟩, by decide, hp⟩
  have hrun_eval : cliRunEval bug17Hops fs0.entries (.send rName rDev) {} stdinBs coinsBs =
      .ok (st', outBs) := heval_run
  have hik_file' : (commitStoresEntries fs0.entries st')
      (Arm64.normalizePath (AtomSep.cStringOfBytes idKeyPairFileBytes)) =
      some (.file bug17IdKeyPairBytes) := by
    rw [show idKeyPairFileBytes = idKeyPairPathBytes by decide]; exact hik_file
  have hik_anc' : Arm64.ancestorWalkErrno? { entries := commitStoresEntries fs0.entries st' }
      (AtomSep.cStringOfBytes idKeyPairFileBytes) = none := by
    rw [show idKeyPairFileBytes = idKeyPairPathBytes by decide]; exact hik_anc
  let onExit : ProcessOutcome → Prop := fun out => out.signal = some 6 ∧ out.stdout ≠ []
  let hplStart := cliStartupPlacement_of_full bug17FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug17FullPlacement
  let hplMut : MutantCliStartupPlacement bug17Pl 0x241b10#64 :=
    { startup := bug17FullPlacement.startup
      mallocng := bug17FullPlacement.mallocng
      cliAll := bug17FullPlacement.cliAll
      sym_errno := bug17FullPlacement.extra.sym_errno
      entry_ge_mmap_min := by decide }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug17FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug17FullPlacement.wire
  have hres := cli_mutant_runsTo_stripExec_abort_gib2 (elf := elf) (i := bug17SendInp)
    (onExit := onExit) (pl := bug17Pl) (entryAddr := 0x241b10#64) (phdrAddr := 0x200040#64)
    (tdataVaddr := mutantCliBinTlsVaddr) (phnum := 9) (tlsIdx := mutantCliBinTlsIdx)
    (badLo := 0x29f000) (badHi := 0x2d7000)
    (phdrBytes := mutantCliBinPhdrBytes) (tdataBytes := mutantCliBinPtTlsInitBytes)
    (LoadedCtx := bug17LoadedCtx) (WritableInit := bug17WritableInit)
    (by decide) (by decide) (by decide) (bug17_exec_are_rx hparse)
    hplMut bug17TlsLayout hwf hentry hphdr hphent hphnum hbrk
    hascii_inp hfit_inp hdirs hfiles
    (fun s0 hload => bug17_carve_static hparse hload)
    bug17_startupCore_loaded_ok bug17_startupCli_loaded_ok bug17_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · obtain ⟨s0, hload, ⟨out, hexit, hsig, hstdout⟩, havoid⟩ := hres
    have hNoStuck := bug17_not_reaches_sampleNtt hparse hload havoid
    have hunm : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out := by
      intro o ho
      cases o with
      | exited _ _ _ => rcases ho with ⟨hnil, _⟩; rw [hsig] at hnil; cases hnil
      | aborted => exact hstdout ho.2.2.1
    have hNone : cliRun elf bug17SendInp = none :=
      BugInjection.Computational.cliRun_eq_none_of_exitsWith_unmatched hload hexit hunm
    refine BugInjection.Computational.binaryRefinementRefuted_of_not_correct hparse ?_
    intro hCorr
    let dummyX : UnreachedPqxdhPrimitives :=
      { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [], scalarMul := fun _ _ => [],
        scalarAdd := fun _ _ => [], kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
        isValidDhTriple := fun _ _ _ => false }
    have hSend := ((hCorr dummyX).1 bug17StA2 bug17_stA2_in_domain).2.1
      bug17Plaintext bug17SendSeed (by decide)
    rcases hSend with ⟨o', hRun', _⟩ | ⟨_, hStuck⟩
    · dsimp only [bug17SendInp] at hNone; rw [hNone] at hRun'; cases hRun'
    · exact hNoStuck hStuck
  · let tp := copyTlsTp8 (bug17Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2OnExit onExit hplStart s0.sp bug17SendInp 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug17LoadedCtx ∗ emp) s0.sp bug17SendInp 0x200040#64
      0x241b10#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug17Pl tp mutantCliBinPtTlsInitBytes
    have hm_eq : mutantMkMallocngGib2OnExit hplMut s0.sp bug17SendInp onExit 0x200040#64 9 γ = m := rfl
    have hload_proj : mainCtx ⊢ bug17LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolNoMlKemLoaded
        bug17Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug17_nonProtocolNoMlKem_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug17Pl :=
      noMlKem_to_cliAll hnp
    have hrt_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx bug17Pl :=
      noMlKem_to_runtime hnp
    have hw_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Wire.Spec.WireLoadedCtx bug17Pl :=
      noMlKem_to_wire hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ ptsToU8 (bug17Pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag :=
      mainCtx_to_lse bug17FullPlacement
    have hlog_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx bug17Pl :=
      mainCtx_to_maxLogOff
    have hprotFull : mainCtx ⊢ LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.ProtocolFullLoadedCtx bug17Pl :=
      Entails.trans hload_proj bug17_protocolFull_loaded_ok
    have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx bug17Pl :=
      Entails.trans hload_proj bug17_cliHrm_loaded_ok
    have hrat_full : mainCtx ⊢ LibsignalBinary.Proofs.Protocol.Placement.ProtocolRatchetPqxdhCtx bug17Pl :=
      protocolFullLoadedCtx_to_ratchetPqxdh hprotFull
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol onExit bug17Pl mainCtx m
        realCrypto.F realPqxdhPrims.K bug17ProtocolOps ⌜False⌝ :=
      cliExtProtocol_of_ratchetCoreNoMlKem (onExit := onExit) (ExtraCtx := emp)
        (allowExcuse := False) (allowVerifyMac := False)
        (spqrRecvTerm := fun _ _ => False) (allowSetSessionState := False)
        (allowAllocFormat := False) (allowConsumeMk := False)
        (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
        (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
        (createChainEval := cliProtocolOps.createChainEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := cliProtocolOps.deriveKeys)
        (commitSpqrState := true)
        (signalMsgTryFromDom := fun _ => False)
        (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := fun _ _ h => False.elim h)
        (allowPksmTryFrom := False) (allowSetUnack := False) (allowMlKem := False)
        hplStart ⌜False⌝ hplFmt hrt hwire bug17_nonProtocolNoMlKem_loaded_ok
        (fun h => False.elim h) (fun h => False.elim h)
        bug17_protocolCoreSubCtxs_ok (fun h => False.elim h) (fun h => False.elim h)
        (fun _ _ _ _ _ _ h => False.elim h) (fun h => False.elim h)
        (fun h => False.elim h) (fun h => False.elim h) (fun h => False.elim h)
        (cli_handshake_keys_derive_of_noMlKem (onExit := onExit) (ExtraCtx := emp)
          hplStart bug17_nonProtocolNoMlKem_loaded_ok bug17_protocolCoreSubCtxs_ok
          ((protocolFullLoadedCtx_to_ratchetPqxdh bug17_protocolFull_loaded_ok).trans
            protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
        (fun h => False.elim h) (fun h => False.elim h)
        (cli_root_key_create_chain_of_noMlKem (onExit := onExit) (ExtraCtx := emp)
          hplStart hrt bug17_nonProtocolNoMlKem_loaded_ok bug17_protocolCoreSubCtxs_ok
          ((protocolFullLoadedCtx_to_ratchetPqxdh bug17_protocolFull_loaded_ok).trans
            protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
        (fun h => False.elim h)
        (cli_ratchet_find_recv_ck_of_noMlKem (onExit := onExit) (ExtraCtx := emp)
          hplStart bug17_nonProtocolNoMlKem_loaded_ok bug17_protocolCoreSubCtxs_ok
          (protocolFullLoadedCtx_to_findRecvChain bug17_protocolFull_loaded_ok))
        (fun h => False.elim h)
        (cli_spqr_initial_state_of_nonProtocolNoMlKem (onExit := onExit) bug17FullPlacement hrt
          bug17SendInp s0.sp γ hnp hlog_ctx hm_ctx)
        (fun h => False.elim h) (fun h => False.elim h)
    have hp0 := cliPanicLocContracts_of_nonProtocolNoMlKem (onExit := onExit) (phnum := 9)
      bug17FullPlacement bug17SendInp s0.sp γ lseFlag featWord
      (Entails.trans (sepConj_elim_left bug17LoadedCtx emp) bug17_nonProtocolNoMlKem_loaded_ok)
      (false_elim _)
    have hspqrPanic := cliSpqrSendPanicExtDeps_of_nonProtocolNoMlKem (onExit := onExit)
      (allowOtr := True) (allowMlKem := False) bug17FullPlacement hrt bug17SendInp s0.sp γ lseFlag
      hnp (fun h => False.elim h) (fun _ => protocolFullLoadedCtx_to_crypto hprotFull)
      (fun _ => hrat_full) hlse hm_ctx hp0
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hwire_ext := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx m hm_ctx (by omega)
    have hprost := protocolProstPrimitives_ok m bug17FullPlacement.protocolFull.core
      (protocolFullLoadedCtx_to_codecsCoreNoTryFrom hprotFull)
      (protocolFullLoadedCtx_to_allocDrop hprotFull)
      hrt_ctx hm_ctx hwire_ext
      (cli_decode_varint_slow_gib2_of_nonProtocolNoMlKem (onExit := onExit) bug17FullPlacement hrt
        hwire bug17SendInp s0.sp γ hnp hm_ctx)
    have hspqrSend := cliSpqrSendExtDeps_of_nonProtocolNoMlKem (onExit := onExit)
      (allowOtr := True) (allowMlKem := False) bug17FullPlacement hrt bug17SendInp s0.sp γ lseFlag
      hnp (fun h => False.elim h) (fun _ => protocolFullLoadedCtx_to_crypto hprotFull)
      (fun _ => hrat_full) hlse hlog_ctx hm_ctx
      (smBuild := bug17SignalMessageNew realCrypto.F)
      fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
        sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter
        prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
        abiCallOk_conseq
          (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
            macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
            sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
            counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
            bug17FullPlacement.protocolFull.core hrt
            (protocolFullLoadedCtx_to_core hprotFull)
            (protocolFullLoadedCtx_to_crypto hprotFull)
            (protocolFullLoadedCtx_to_codecs hprotFull)
            hrt_ctx hm_ctx
            (cli_sha256_compress_of_nonProtocolNoMlKem (onExit := onExit) bug17FullPlacement
              bug17SendInp s0.sp γ hnp hm_ctx)
            (cli_memcpy_uninit_of_nonProtocolNoMlKem (onExit := onExit) bug17FullPlacement hnp)
            (cli_memset_uninit_of_nonProtocolNoMlKem (onExit := onExit) bug17FullPlacement hnp))
          (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
            have hmf : m.mallocStackNeed.max m.freeStackNeed ≤ 8192 :=
              Nat.max_le.mpr ⟨m.mallocStackNeed_le, Nat.le_trans m.freeStackNeed_le (by decide)⟩
            dsimp only [smNewStackNeed, cliSpqrSendBudgets]; omega)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    have ext : CliExternalSubsystemDeps onExit bug17Pl mainCtx m realCrypto.F realPqxdhPrims.K
        bug17ProtocolOps bug17StoresSpqrOps cliSpqrSendBudgets
        cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots
        cliCallocStack cliHookStack ⌜False⌝
        (bug17SignalMessageNew realCrypto.F)
        (fun g s => g.generateKeys realCrypto.F s) False :=
      { runtime := hrt, runtimeCtx := hrt_ctx, wire := hwire, wireCtx := hw_ctx
        protocolWire := cli_protocolExtWire_of_nonProtocolNoMlKem (onExit := onExit) (ExtraCtx := emp)
          hplStart hrt hwire bug17_nonProtocolNoMlKem_loaded_ok bug17_protocolCoreSubCtxs_ok.core
        protocol := hproto
        spqrSend := hspqrSend
        spqrSendPanic := hspqrPanic
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocolNoMlKem (onExit := onExit)
          (ExtraCtx := emp) hplStart hrt hwire bug17_nonProtocolNoMlKem_loaded_ok
          bug17_protocolCoreSubCtxs_ok.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocolNoMlKem (onExit := onExit)
          (ExtraCtx := emp) hplStart hrt hwire bug17_nonProtocolNoMlKem_loaded_ok
          bug17_protocolCoreSubCtxs_ok.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocolNoMlKem (onExit := onExit)
          (ExtraCtx := emp) hplStart hrt hwire bug17_nonProtocolNoMlKem_loaded_ok
          bug17_protocolCoreSubCtxs_ok.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocolNoMlKem (onExit := onExit)
          (ExtraCtx := emp) hplStart hplFmt hrt bug17_nonProtocolNoMlKem_loaded_ok
          (noMlKem_to_cliRuntimeFmt bug17_nonProtocolNoMlKem_loaded_ok)
          bug17_protocolCoreSubCtxs_ok.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocolNoMlKem (onExit := onExit)
          (ExtraCtx := emp) hplStart bug17_protocolCoreSubCtxs_ok.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocolNoMlKem (onExit := onExit)
          (ExtraCtx := emp) hplStart bug17_nonProtocolNoMlKem_loaded_ok
          bug17_protocolCoreSubCtxs_ok.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocolNoMlKem (onExit := onExit)
          (ExtraCtx := emp) hplStart hrt bug17_nonProtocolNoMlKem_loaded_ok
          bug17_protocolCoreSubCtxs_ok.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocolNoMlKem
          (onExit := onExit) (ExtraCtx := emp) hplStart hrt hwire
          bug17_nonProtocolNoMlKem_loaded_ok bug17_protocolCoreSubCtxs_ok
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocolNoMlKem
          (onExit := onExit) (ExtraCtx := emp) hplStart hrt hwire
          bug17_nonProtocolNoMlKem_loaded_ok bug17_protocolCoreSubCtxs_ok
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocolNoMlKem
          (onExit := onExit) (ExtraCtx := emp) hplStart hrt hwire
          bug17_nonProtocolNoMlKem_loaded_ok bug17_protocolCoreSubCtxs_ok
          (LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolFullLoadedCtx_to_sessionSerialize
            bug17_protocolFull_loaded_ok)
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocolNoMlKem
          (onExit := onExit) (ExtraCtx := emp) hplStart hrt hwire
          bug17_nonProtocolNoMlKem_loaded_ok bug17_protocolCoreSubCtxs_ok
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hterm _ _ =>
          False.elim hterm }
    have hpExt := mkCliParseExtDeps bug17FullPlacement.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps bug17FullPlacement.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr (allowMlKem := False) (otrSendPre := bug17OtrSendPre)
      bug17FullPlacement.cliAll bug17FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj bug17_cliStoresDirPut_ok) hm_ctx (by decide)
      cli_dec_phys_le cli_dec_slots_le cli_add_phys_le cli_add_slots_le ext
      (fun h => False.elim h) (fun _ _ _ _ h => h)
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      bug17FullPlacement.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      bug17FullPlacement.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          bug17FullPlacement.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrt_ctx hm_ctx
    obtain ⟨_, _, hstk_rt⟩ := hrmStack_bounds m bug17ProtocolOps bug17StoresSpqrOps
    have henc := fun sr pp rp lp sp ip np dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp' pa sa =>
      LibsignalBinary.Proofs.Cli.RatchetEncrypt.ratchet_encrypt_ok m realCrypto.F realPqxdhPrims.K
        bug17ProtocolOps bug17StoresSpqrOps bug17Hops ⌜False⌝ sr pp rp lp sp ip np dp dr dl df dt dsp
        ent pt rn rd ln ld c1 c2 c3 tp' pa sa bug17FullPlacement.cliAll.hrm hhrm_ctx hm_ctx
        hproto hs (fun _ => sepConj_elim_left _ _) rfl rfl (Nat.le_max_right _ _)
        (Nat.le_max_right _ _) hstk_rt
    have hrun := cli_run_send_ok m bug17ProtocolOps bug17Hops hleaf henc
      bug17FullPlacement.cliAll hcli_ctx hrt_ctx hm_ctx
    have deps : Bug17MainDeps onExit mainCtx m (cliRunSendBoundedDom bug17Hops)
        (cliRunEval bug17Hops) (cliRunPhys bug17ProtocolOps bug17Hops)
        (cliRunSlots bug17ProtocolOps bug17Hops) (cliRunStack m bug17ProtocolOps bug17Hops) ⌜False⌝ :=
      { codeMain := Entails.trans hload_proj bug17_mutantMain_loaded_ok
        runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
        memcpyCtx := noMlKem_to_memcpy hnp
        ioCtx := Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
          (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
        mainDataCtx := Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
          (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
        parseCtx := Entails.trans hload_proj bug17_cliParse_loaded_ok
        panicStrRo := Entails.trans hload_proj bug17_panicStr_loaded_ok
        panicLocRo := Entails.trans hload_proj bug17_panicLoc_loaded_ok
        cliSrcStrRo := Entails.trans hload_proj bug17_cliSrcStr_loaded_ok
        address_ok := hleaf.cli_address_ok
        run_ok := hrun }
    let pairs := transparentArgvPairs (cliInputs0 bug17SendInp)
    have hplen : pairs.length = 2 := by
      rw [transparentArgvPairs_cliInputs0_length, bug17SendInp_argv]; rfl
    have hpair0 : (pairs[0]'(by omega)).2 = cmdSendBytes := by
      rw [transparentArgvPairs_cliInputs0_snd bug17SendInp 0 (by change 0 < pairs.length; omega)]
      have harg0 : bug17SendInp.argv[0]'(by rw [bug17SendInp_argv]; decide) = "send" := by
        exact list_getElem_congr bug17SendInp_argv 0 _ (by decide)
      rw [harg0]; decide
    have hpair1 : (pairs[1]'(by omega)).2 = addrBs := by
      rw [transparentArgvPairs_cliInputs0_snd bug17SendInp 1 (by change 1 < pairs.length; omega)]
      have harg1 : bug17SendInp.argv[1]'(by rw [bug17SendInp_argv]; decide) = (partyAddress .B).text := by
        exact list_getElem_congr bug17SendInp_argv 1 _ (by decide)
      rw [harg1]
    obtain ⟨sendPtr, addrPtr, hpairs_eq⟩ :
        ∃ sendPtr addrPtr, pairs = [(sendPtr, cmdSendBytes), (addrPtr, addrBs)] := by
      match hpm : pairs with
      | [(p0, b0), (p1, b1)] =>
        have hb0 : b0 = cmdSendBytes := by simpa [hpm] using hpair0
        have hb1 : b1 = addrBs := by simpa [hpm] using hpair1
        exact ⟨p0, p1, by rw [hb0, hb1]⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp [hpm] at hplen
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
    have hargv_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 16 ≤ 2 ^ 64 := by
      have htb := transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      rw [← hsp_eq] at htb
      change (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 at htb
      omega
    have hctx_argv : mainCtx ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64)
          [(sendPtr, cmdSendBytes), (addrPtr, addrBs)] := by
      rw [← hpairs_eq]
      dsimp only [mainCtx, CliMainStartupCtx, pairs]; sep_cancel
    have htp : mainCtx ⊢ tpidrOwn .discarded tp := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have htid : mainCtx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32 := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have henv : mainCtx ⊢ EmptyEnviron bug17Pl .discarded .discarded
        (execveEnvpPtr s0.sp (cliInputs0 bug17SendInp)) := mainCtx_to_emptyEnviron_bug17
    have his_zero := is_zero_slow_path_sym_ok (onExit := onExit) tp .full 1#64
      bug17FullPlacement.panicHook (panicHookExtraPlacement_of_full bug17FullPlacement)
      (noMlKem_to_panicHook hnp)
    have hstk_le : bug17MainStackNeed m (cliRunStack m bug17ProtocolOps bug17Hops) ≤ 6283264 := by
      unfold bug17MainStackNeed cliRunStack
      have hm_le := m.mallocStackNeed_le; have hr_le := m.reallocStackNeed_le; have hf_le := m.freeStackNeed_le
      have hsm := cli_stack_main_le
      change 143152 + bug17ProtocolOps.callStack + bug17HrmStack ≤ 6283264 at hsm
      have hhs : bug17Hops.hrmStack = bug17HrmStack := rfl
      rw [hhs]; omega
    have hphys_le : 3 * IO_STEP_PHYS + 3 * IO_CALL_PHYS +
        cliRunPhys bug17ProtocolOps bug17Hops stdinBs.length + 2 * COMMIT_ENTRY_PHYS ≤ 2 ^ 30 := by
      have hmp := mainValidPhys_default_le bug17ProtocolOps bug17StoresSpqrOps bug17HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le stdinBs.length
      have hho : bug17Hops = LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps
          bug17ProtocolOps bug17StoresSpqrOps bug17HrmStack := rfl
      have hmin : LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP.min stdinBs.length = stdinBs.length := by
        decide
      have hle : cliRunPhys bug17ProtocolOps bug17Hops stdinBs.length ≤
          (cliRunPhys bug17ProtocolOps bug17Hops 0).max
            (cliRunPhys bug17ProtocolOps bug17Hops stdinBs.length) :=
        Nat.le_max_right _ _
      dsimp only [LibsignalBinary.Proofs.Cli.MainExecDefs.mainValidPhys, IO_STEP_PHYS, IO_CALL_PHYS,
        COMMIT_PHYS, COMMIT_ENTRY_PHYS] at hmp ⊢
      rw [← hho, hmin] at hmp
      omega
    have hslots_le : 3 * IO_STEP_SLOTS + 3 * IO_CALL_SLOTS +
        cliRunSlots bug17ProtocolOps bug17Hops stdinBs.length + 2 * COMMIT_ENTRY_SLOTS ≤ 130800 := by
      have hms := mainValidSlots_default_le bug17ProtocolOps bug17StoresSpqrOps bug17HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le stdinBs.length
      have hho : bug17Hops = LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps
          bug17ProtocolOps bug17StoresSpqrOps bug17HrmStack := rfl
      have hmin : LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP.min stdinBs.length = stdinBs.length := by
        decide
      have hle : cliRunSlots bug17ProtocolOps bug17Hops stdinBs.length ≤
          (cliRunSlots bug17ProtocolOps bug17Hops 0).max
            (cliRunSlots bug17ProtocolOps bug17Hops stdinBs.length) :=
        Nat.le_max_right _ _
      dsimp only [LibsignalBinary.Proofs.Cli.MainExecDefs.mainValidSlots, IO_STEP_SLOTS,
        IO_CALL_SLOTS, COMMIT_SLOTS, COMMIT_ENTRY_SLOTS] at hms ⊢
      rw [← hho, hmin] at hms
      omega
    let innerSpec : AbiSpec :=
      { stackNeed := bug17MainStackNeed m (cliRunStack m bug17ProtocolOps bug17Hops)
        pre := fun rb =>
          ⌜rb.x0 = 3#64 ∧ rb.x1 = execveArgvPtr s0.sp⌝ ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug17Pl 1#64 0 ∗
          fdCredit 1 ∗ fsEntries .full fs0.entries ∗ stdinStream stdinBs ∗ stdoutStream [] ∗
          CliHwStorageInv bug17Pl ∗
          (∀ₛ outNow : List (BitVec 8),
            ⌜outNow = [] ++ outBs ++ bug17IdKeyPairBytes ++ stdinBs⌝ -∗
            (stdoutStream outNow ∗ fsEntries .full (commitStoresEntries fs0.entries st')) -∗
              PanicHookAbortPreAny onExit bug17Pl tp) ∗
          m.Heap (2 ^ 30) 130800
        post := fun _ _ => ⌜False⌝ }
    have hinner_ok : AbiCallOk onExit (bug17Pl.symAddr cliMainSym) mainCtx innerSpec := by
      rw [show bug17Pl.symAddr cliMainSym = bug17Pl.atomAddr bug17MainAtom.id by decide]
      apply AbiCallOk.of_exact_stack; intro rb0 hsp0_al
      refine Reaches.assert_pure
        (φ := bug17MainStackNeed m (cliRunStack m bug17ProtocolOps bug17Hops) ≤ rb0.sp.toNat)
        (by dsimp only [StackBelow]; sep_frame) fun hsp0_bnd => ?_
      dsimp only [innerSpec]
      refine Reaches.mono_pre
        (P' := ⌜rb0.x0 = 3#64 ∧ rb0.x1 = execveArgvPtr s0.sp⌝ ∗
          (mainCtx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (bug17MainStackNeed m (cliRunStack m bug17ProtocolOps bug17Hops)) ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug17Pl 1#64 0 ∗
            fdCredit 1 ∗ fsEntries .full fs0.entries ∗ stdinStream stdinBs ∗ stdoutStream [] ∗
            CliHwStorageInv bug17Pl ∗
            (∀ₛ outNow : List (BitVec 8),
              ⌜outNow = [] ++ outBs ++ bug17IdKeyPairBytes ++ stdinBs⌝ -∗
              (stdoutStream outNow ∗ fsEntries .full (commitStoresEntries fs0.entries st')) -∗
                PanicHookAbortPreAny onExit bug17Pl tp) ∗
            m.Heap (2 ^ 30) 130800 ∗ emp))
        (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
      have hparse_addr' : parseCliAddress uuidTryParse addrBs = some (rName, rDev) := hparse_addr
      have haddr_len : addrBs.length ≤ 16384 := by
        have hlt : (partyAddress .B).text.length ≤ 40 :=
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length hvB).2
        dsimp only [addrBs, bytesOfString]; rw [List.length_map, String.length_toList]; omega
      have haddr_utf8 : LibsignalBinary.Proofs.Runtime.Defs.utf8Validate addrBs = none := by
        refine utf8ValidateAux_ascii addrBs 0 fun b hb => ?_
        rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
        have hlt := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_ascii hvB c hc).2.1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt
      exact bug17_main_send_abort_ok deps hsp0_al hsp0_bnd hx0 hx1 haddr_len hargv_bnd
        haddr_utf8 hparse_addr' (by decide) hcoins_ent hcoins_anc (by decide) hctx_argv
        st' rfl hrun_dom hrun_eval hcommit_ok hout_lt hik_file' hik_anc' hik_le
        bug17FullPlacement.panicHook (panicHookExtraPlacement_of_full bug17FullPlacement)
        (noMlKem_to_panicHook hnp) (noMlKem_to_panicHookExtra hnp)
        htp htid hlse henv his_zero hphys_le hslots_le
    refine ⟨innerSpec, true, emp, ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, hstk_le, hinner_ok, ?_, ?_⟩
    · intro rb_in hx0 hx1
      rw [hplen] at hx0
      dsimp only [innerSpec, CliMainSpatialPre, AtomSep.VaGranularity.initSupply]
      simp only [↓reduceIte, sepConj_emp]
      refine pure_sepConj_intro_left ⟨hx0, hx1⟩ ?_
      refine Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug17Pl 1#64 0 ∗
        fdCredit 1 ∗ fsEntries .full fs0.entries ∗ stdinStream stdinBs ∗ stdoutStream [] ∗
        (LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug17Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug17Pl) ∗
        abortEnv ∗ m.Heap (2 ^ 30) 130800) ?_
      sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug17Pl]
      sep_rw [cliAbortEnv_to_wand_any (outBs := outBs) (entries' := commitStoresEntries fs0.entries st')]
      dsimp only [CliHwStorageInv]
      sep_perm
    · intro _ _ _ _ _
      dsimp only [innerSpec]; simp only [↓reduceIte, sepConj_emp]; exact Entails.rfl

end BugInjection.Proofs.Computational.Synthetic.Bug17

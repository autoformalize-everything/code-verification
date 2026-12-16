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
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
import BugInjection.Proofs.Computational.NatTail.Nat39Witness
import BugInjection.Proofs.Computational.NatTail.Nat39CliRun
import BugInjection.Proofs.Computational.NatTail.Bug39TryFrom
import BugInjection.Proofs.Computational.NatTail.Bug39Carve

/-!
# Computational Disproof Carrier of `Natural/Bug39` (`natural-39-signal-message-version-low-nibble-mask`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`natural-39-signal-message-version-low-nibble-mask` (`SignalMessage::try_from` checks
`value[0] & 0x0F` instead of `value[0] >> 4`).

## Proof Structure
1. **Static ELF64 carving (`NatTail.Bug39Carve`):** carves `mutantCliElfBytes` against the mutant
   `place-elf` placement `bug39Pl`, aliasing the 5 `Runtime → RustStd` code atoms and 6 recompiled
   `Protocol → MutantAtoms` atoms, and projecting only the minimal contexts needed for startup,
   address parsing, and `libsignal_cli::run`'s early-error `recv` path.
2. **Patched machine-code contract (`NatTail.Bug39TryFrom`):** proves
   `bug39_signal_message_try_from_err_ok` matching `nat39SmTryFromErrSpec` on any whisper body
   with `9 ≤ body.length` and `(body.headD 0 &&& 0x0f) < 3`.
3. **Whole-process execution (`MutantStartup` + `MainExec` + `Nat39CliRun`):** drives
   `_start → __init_libc → .init_array → main → .fini_array → exit` on `nat39RecvInp`
   (`2 || nat39MsgBytes`, version byte `0x40`), establishing unconditional
   `cliRun elf nat39RecvInp = some (.exited 1 [] (fsView fs0))`.
4. **Pure separation (`NatTail.Nat39Witness`):** clean `pqRecvWhisperModel` accepts
   `nat39MsgBytes` (`0x40 >>> 4 = 4`) and exits `0` with plaintext `[0x42]`, refuting
   `CliPqxdhElfCorrect`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Natural.Bug39

open Arm64
open Arm64.Process (bytesOfString initFsState)
open AtomSep (
  SepProp Entails VaGranularity emp stdoutStream stderrStream fsEntries
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim
  sepConj_emp sepConj_mono sepConj_mono_right sepExists_sepConj_left
)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs cliRun fsView
  partyAddress pqRecvInputs realPEParams
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (
  kem_public_key_length_sym_ok service_id_parse_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (addressFileBytes)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  coinsPathBytes mainStackNeed MainCalleeDeps
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortTidEnv CliAbortRunEnv
  cliAbortTidEnv_to_runEnv CliMainStartupCtx CliMainSpatialPre
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor dirGetOpt_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable pqInputsFor_coins_entry
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (decodeVarintSlowOk_of_atom)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (protocolExtWire_of_loaded)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  mutantMkMallocngGib2 cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  natStA1 nat_stA1_in_domain
)
open BugInjection.Proofs.Computational.NatTail.Nat39Witness (
  nat39MsgBytes nat39RecvInp nat39RecvInp_argv nat39_msgBytes_props
  nat39_expected_ne_exit1 binaryRefinementRefuted_of_recv_whisper_ne
)
open BugInjection.Proofs.Computational.NatTail.Nat39CliRun (
  nat39RunDom nat39RunEval nat39RunPhys nat39RunSlots nat39RunStack nat39_cli_run_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug39TryFrom (
  bug39_signal_message_try_from_err_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug39Carve (
  bug39Pl bug39LoadedCtx bug39WritableInit bug39TlsLayout
  bug39StartupPlacement bug39RuntimePlacement bug39WirePlacement bug39ProtocolCorePlacement
  bug39_parse_ok bug39_carve_static
  bug39_sym_smTryFrom bug39_sym_varintSlow bug39_ven_varintSlow
  bug39_core_loaded_ok bug39_cliAll_loaded_ok bug39_wire_loaded_ok
  bug39_protocolCore_loaded_ok bug39_varintSlow_loaded_ok
  bug39_mutantSmTryFrom_loaded_ok bug39_cst16_off510_loaded_ok bug39_writable_ok
)

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private theorem entries_of_dirGetOpt_nonempty {entries : FsPath → Option FsEntry}
    {name bs : List (BitVec 8)} (hne : bs ≠ [])
    (h : LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt entries [] [] name = some bs) :
    entries (Arm64.normalizePath (AtomSep.cStringOfBytes name)) = some (.file bs) := by
  unfold LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt
    LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup
    LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath at h
  simp only [List.isEmpty_nil, ↓reduceIte] at h
  cases he : entries (Arm64.normalizePath (AtomSep.cStringOfBytes name)) with
  | none =>
    rw [he] at h; cases h; exact absurd rfl hne
  | some ent =>
    cases ent with
    | dir => rw [he] at h; cases h
    | file c =>
      rw [he] at h; dsimp only at h; split_ifs at h; cases h; rfl

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Natural/Bug39`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug39_parse_ok
  let cmd : Cmd := .recv (partyAddress .B)
  let stdinBs : List (BitVec 8) := wireWhisper :: nat39MsgBytes
  let coinsBs : List (BitVec 8) := keyToBytes32 0#256
  let fs0 := initFsState (cliProcessInputs nat39RecvInp)
  let oBug : Outcome := .exited 1 [] (fsView fs0)
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inr (Or.inr rfl))
  have hascii_inp : ∀ a ∈ nat39RecvInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [nat39RecvInp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack nat39RecvInp.argv := by
    rw [nat39RecvInp_argv]; exact hfit
  have hdomFor := (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr nat_stA1_in_domain
  have hEqInp := pqRecvInputsFor_partyAddress realPEParams natStA1 stdinBs 0#256
  have hdirs : ∀ d ∈ nat39RecvInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams natStA1 cmd [] coinsBs stdinBs
      (by intro _ h; cases h)
  have hfiles : ∀ f ∈ nat39RecvInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    change ∀ f ∈ (pqRecvInputs realPEParams natStA1 stdinBs 0#256).files, _
    rw [← hEqInp]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by decide) stdinBs
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file coinsBs) := by
    dsimp only [fs0, nat39RecvInp]
    rw [← hEqInp]
    exact pqInputsFor_coins_entry realPEParams hpair natStA1 cmd (extra := [])
      (by intro _ h; cases h) coinsBs stdinBs
  have hvr_addr : LibsignalBinary.Proofs.Cli.StoresDefs.DirValidRead fs0.entries [] []
      addressFileBytes := by
    dsimp only [fs0, nat39RecvInp]; rw [← hEqInp]
    exact (dirValidRead_pqInputsFor (W := realPEParams) (st := natStA1) (cmd := cmd)
      (extra := []) (coins := coinsBs) (stdin := stdinBs)
      hpair (by intro _ h; cases h) (fun _ h => by cases h)).1 [] (fun _ h => by cases h)
  have hvkA := LibsignalBinary.Proofs.Cli.MainBridge2.validStoreKey_validCliAddr
    (validCliAddress_of_pair hpair .A)
  rw [LibsignalBinary.Proofs.Cli.MainBridge2.addressTextBytes_validCliAddress
    (validCliAddress_of_pair hpair .A)] at hvkA
  dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty] at hvkA
  have haddr_ne : bytesOfString (partyAddress .A).text ≠ [] :=
    List.ne_nil_of_length_pos hvkA.1
  have haddr_get : LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt fs0.entries [] [] addressFileBytes =
      some (bytesOfString (partyAddress .A).text) := by
    dsimp only [fs0, nat39RecvInp]; rw [← hEqInp]
    exact (dirGetOpt_pqInputsFor (W := realPEParams) (st := natStA1) (cmd := cmd)
      (extra := []) (coins := coinsBs) (stdin := stdinBs)
      hpair hdomFor (by intro _ h; cases h) (fun _ h => by cases h)).1
  have haddr_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes addressFileBytes)) =
      some (.file (bytesOfString (partyAddress .A).text)) :=
    entries_of_dirGetOpt_nonempty haddr_ne haddr_get
  have hown_res : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (bytesOfString (partyAddress .A).name, BitVec.ofNat 8 (partyAddress .A).device) := by
    dsimp only [fs0, nat39RecvInp]; rw [← hEqInp]
    exact (LibsignalBinary.Proofs.Cli.MainBridge5.storesEval_pqInputsFor
      (W := realPEParams) (st := natStA1) (cmd := cmd) (extra := []) (coins := coinsBs)
      (stdin := stdinBs) hpair hdomFor (by intro _ h; cases h) (fun _ h => by cases h)).1
  have haddr_utf8 : LibsignalBinary.Proofs.Runtime.Defs.utf8Validate
      (bytesOfString (partyAddress .A).text) = none := by
    unfold LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? at hown_res
    rw [haddr_get] at hown_res; dsimp only at hown_res
    cases hu : LibsignalBinary.Proofs.Runtime.Defs.utf8Validate
        (bytesOfString (partyAddress .A).text) with
    | none => rfl
    | some _ => rw [hu] at hown_res; cases hown_res
  have haddr_parse : (parseCliAddress uuidTryParse (bytesOfString (partyAddress .A).text)).isSome = true := by
    have hpA := LibsignalBinary.Proofs.Cli.MainBridge2.parseCliAddress_validCliAddress
      (validCliAddress_of_pair hpair .A)
    dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty] at hpA
    rw [hpA]; rfl
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress .B).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug39RuntimePlacement
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug39WirePlacement
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := nat39RecvInp) (o := oBug)
    (finalOut := []) (finalEntries := fs0.entries) bug39StartupPlacement bug39TlsLayout
    hwf hentry hphdr hphent hphnum hbrk hascii_inp hfit_inp hdirs hfiles
    (fun _ hl => bug39_carve_static hparse hl)
    bug39_core_loaded_ok
    (Entails.trans bug39_cliAll_loaded_ok cliAllLoadedCtx_to_mutantStartupCli)
    bug39_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_recv_whisper_ne hparse natStA1 nat_stA1_in_domain
      nat39MsgBytes nat39_msgBytes_props.2.2.2 0#256 hrun_res.2 (nat39_expected_ne_exit1 (fsView fs0))
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (bug39Pl.atomAddr builtin_tlsAtom.id)
    let m := mutantMkMallocngGib2 bug39StartupPlacement s0.sp nat39RecvInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug39LoadedCtx ∗ emp) s0.sp nat39RecvInp
      0x200040#64 0x241ad0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug39Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv bug39Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ bug39LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hcore_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded bug39Pl
        0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug39_core_loaded_ok
    have hrt_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx bug39Pl :=
      Entails.trans hcore_ctx
        (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded; sep_cancel)
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug39Pl :=
      Entails.trans hload_proj bug39_cliAll_loaded_ok
    have hio_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx bug39Pl :=
      Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
        (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
    have hw_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Wire.Spec.WireLoadedCtx bug39Pl :=
      Entails.trans hload_proj bug39_wire_loaded_ok
    have hp_core : mainCtx ⊢ LibsignalBinary.Proofs.Protocol.Placement.ProtocolCoreCtx bug39Pl :=
      Entails.trans hload_proj bug39_protocolCore_loaded_ok
    have hvarint_code := Entails.trans hload_proj bug39_varintSlow_loaded_ok
    have hmut_code := Entails.trans hload_proj bug39_mutantSmTryFrom_loaded_ok
    have hro510 := Entails.trans hload_proj bug39_cst16_off510_loaded_ok
    have hm_ctx : mainCtx ⊢ m.Ctx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hpwire := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx m hm_ctx (by omega)
    have hslow := decodeVarintSlowOk_of_atom hpwire hvarint_code
      bug39_sym_varintSlow bug39_ven_varintSlow
    have hpExt : LibsignalBinary.Proofs.Cli.ParseDefs.CliParseExtDeps onExit bug39Pl mainCtx m :=
      { runtime := hrt
        runtimeCtx := hrt_ctx
        mallocCtx := hm_ctx
        wire := hpwire
        decode_varint_slow_ok := hslow
        kem_pub_key_len_ok := kem_public_key_length_sym_ok bug39ProtocolCorePlacement hp_core
        service_id_parse_ok := fun sretPtr strPtr dqStr str =>
          service_id_parse_sym_ok sretPtr strPtr dqStr str bug39ProtocolCorePlacement hpwire hp_core
        read_file_missing_ok := fun sr pp df dp ent pb =>
          LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp ent pb
            bug39StartupPlacement.cliAll.io hio_ctx
        read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
          LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa
            bug39StartupPlacement.cliAll.io hio_ctx hm_ctx }
    have haddr_ok := LibsignalBinary.Proofs.Cli.Stores1.cli_address_ok m
      bug39StartupPlacement.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    have hsm_tf : ∀ sretP sliceP dq bs,
        AtomSep.AbiCallOk onExit (bug39Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.signalMessageTryFromSym)
          mainCtx (BugInjection.Proofs.Computational.NatTail.Nat39CliRun.nat39SmTryFromErrSpec
            m.Block sretP sliceP dq bs) := fun sretP sliceP dq bs => by
      rw [bug39_sym_smTryFrom]
      exact bug39_signal_message_try_from_err_ok m.Block sretP sliceP dq bs hmut_code hro510
    have hmain_deps : MainCalleeDeps onExit bug39Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom nat39RunDom)
        nat39RunEval nat39RunPhys nat39RunSlots (nat39RunStack m)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := bug39StartupPlacement.cliAll
        loadedCtx := hcli_ctx
        mainCode := Entails.trans hcore_ctx
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := hrt_ctx
        mallocCtx := hm_ctx
        address_ok := haddr_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          abiCallOk_conseq
            (nat39_cli_run_ok m bug39StartupPlacement.cliAll hcli_ctx hrt_ctx hm_ctx
              hpExt.read_file_existing_ok haddr_ok hsm_tf
              sr cp sp ip np di df dt ent c st inp tp' pa sa)
            (Nat.le_refl _)
            (fun _ => by
              dsimp only [LibsignalBinary.Proofs.Cli.HrmSpecs.cliRunSpec]
              refine pure_sepConj_elim_left fun h =>
                pure_sepConj_intro_left ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
                  h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
                  h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
                  h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
                  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
                  Entails.rfl)
            (fun _ _ => Entails.rfl) }
    let pairs := transparentArgvPairs (cliInputs0 nat39RecvInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        nat39RunDom nat39RunEval nat39RunPhys nat39RunSlots (nat39RunStack m)
        abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some coinsBs) stdinBs [] (2 ^ 30) 130800,
      false, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some coinsBs) stdinBs [] (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed nat39RunStack
      rw [hms, hrs, hfs]; decide
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length nat39RecvInp, nat39RecvInp_argv]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd nat39RecvInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr nat39RecvInp_argv k
            (transparentArgvPairs_cliInputs0_length nat39RecvInp ▸ hk) hk'))
      have hpa_ok : LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys nat39RunPhys stdinBs.length ≤
          2 ^ 30 := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys, nat39RunPhys,
          LibsignalBinary.Proofs.Cli.StoresDefs.DIR_GET_PHYS,
          LibsignalBinary.Proofs.Cli.IoDefs.IO_CALL_PHYS,
          LibsignalBinary.Proofs.Cli.IoDefs.IO_STEP_PHYS]
        decide
      have hsa_ok : LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots nat39RunSlots stdinBs.length ≤
          130800 := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots, nat39RunSlots,
          LibsignalBinary.Proofs.Cli.StoresDefs.DIR_GET_SLOTS,
          LibsignalBinary.Proofs.Cli.IoDefs.IO_CALL_SLOTS,
          LibsignalBinary.Proofs.Cli.IoDefs.IO_STEP_SLOTS]
        decide
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          coinsBs.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) →
          nat39RunDom fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs ∧
          (∀ st' out, nat39RunEval fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs = .ok (st', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st') := by
        intro pn pd _ _ _ _
        refine ⟨⟨Nat.le_trans nat39_msgBytes_props.2.2.2 (by decide), rfl, hvr_addr,
          ⟨bytesOfString (partyAddress .A).text, haddr_ent,
            Nat.le_trans hvkA.2.1 (by decide), haddr_utf8, haddr_parse⟩,
          ⟨pn, pd, nat39MsgBytes, rfl, rfl, nat39_msgBytes_props.1, nat39_msgBytes_props.2.1⟩⟩,
          fun _ _ h => by cases h⟩
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
        CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hpa_ok, hsa_ok, hpre_v⟩ ?_
      have hab_al : (if false then abortEnv else emp) ⊢
          (match parseCliAddress uuidTryParse v.addrBytes with
           | some (pn, pd) =>
             if coinsBs.length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) ∧
                (nat39RunEval fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]
        simp only [nat39RunEval, LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic,
          Bool.false_eq_true, and_false, ↓reduceIte]
        exact Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug39Pl 1#64 0 ∗
          AtomSep.stdinStream stdinBs ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug39Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug39Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug39Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug39Pl 1#64 0 ∗
            AtomSep.stdinStream stdinBs ∗ CliHwStorageInv bug39Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by
        dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : coinsBs.length ≤ FILE_CAP := by decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
        unfold LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap
        exact decide_eq_true (Nat.le_trans nat39_msgBytes_props.2.2.2 (by decide))
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := by
        intro h; cases h.1
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte, nat39RunEval,
        Bool.false_eq_true]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜(2 ^ 30) - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys nat39RunPhys stdinBs.length ≤ pa' ∧
          130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots nat39RunSlots stdinBs.length ≤ sa' ∧
          rb_out.x0 = 1#64⌝ ∗
        (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
        refine Entails.trans ?_ (sepExists_intro _ 1)
        refine pure_sepConj_intro_left ⟨by decide, hr0, ?_⟩ Entails.rfl
        rw [LibsignalBinary.Proofs.Cli.MainExecStartup2.fsView_eq_of_entries_eq (fs2 := fs0) rfl]

end BugInjection.Proofs.Computational.Natural.Bug39

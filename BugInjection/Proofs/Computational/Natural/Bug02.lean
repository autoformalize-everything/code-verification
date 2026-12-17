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
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.Common.CarveKit
import BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof Carrier for `Natural/Bug02` (PQXDH Missing Discontinuity Prefix)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug02` `libsignal-cli` AArch64 ELF.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Proofs.Computational.Natural.Bug02

open Arm64
open Arm64.Process (STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool)
open AtomSep.ObjLink (AtomId)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCleanCtx protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp (bug02AcceptAtom)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (codeAtom_xfer)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_cleanHrm_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf (
  bug02_prekey_bridge cliExtProtocol_recv_bug02 recvBug02Ops
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0 bobSt0_inSpecDomain cleanMsg0 recvCoins0 refute_cleanMsg0_reject
)

private def bug02ExtraAliases : List (AtomId × AtomId) :=
  (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom,
      rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom,
      rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom,
      cst16_off470Atom, cst16_off480Atom, cst16_off490Atom, cst16_off4a0Atom, cst16_off4d0Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom, str1_1_off62aAtom ]) ++
  (alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom,
      rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom,
      cst8_off48Atom, lanon_f338034f43cf1bed19add95adef97012_64Atom,
      str1_1_off3d5Atom, str1_1_off43eAtom ]) ++
  [ (bug02AcceptAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId) ]

private def bug02Alias : AtomId → Option AtomId := aliasWithExtra bug02ExtraAliases

declare_mutant_carve private bug02 bug02Alias
  CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr

declare_xfer_bundle bug02ExtraXfers bug02ExtraXfers_ok bug02ReboundLoadedCtx bug02Pl where
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom,
      rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom ]
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ cst16_off470Atom, cst16_off490Atom, cst16_off4a0Atom, cst16_off4d0Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom, str1_1_off62aAtom ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Protocol
    [ (cst16_off480Atom, cst16_off200Atom) ]
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ cst8_off48Atom, str1_1_off3d5Atom, str1_1_off43eAtom ]

private def bug02LoadedPlus : SepProp :=
  MutantLoadedPlus bug02Pl bug02ReboundLoadedCtx ∗ bug02ExtraXfers

private instance instSepPersistentBug02LoadedPlus : SepPersistent bug02LoadedPlus := by
  unfold bug02LoadedPlus; infer_instance

private theorem bug02Rebound_to_plus : bug02ReboundLoadedCtx ⊢ bug02LoadedPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug02ExtraXfers_ok

private theorem bug02FmtPlacement : CliRuntimeFmtPlacement bug02Pl := {}

private theorem bug02_nonProtocol_ok :
    bug02LoadedPlus ⊢ CliNonProtocolLoaded bug02Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  prove_cli_nonProtocol_loaded bug02FullPlacement

private theorem bug02_prot_ok : ProtocolCoreSubCtxs bug02Pl bug02LoadedPlus := by
  prove_protocol_core_sub_ctxs_direct

public section

/-- **Computational disproof for `Natural/Bug02`:** the real compiled
`libsignal-cli` mutant ELF (`Pqxdh::accept` omits the 32-byte `0xFF`
discontinuity prefix) rejects `bobSt0 + cleanMsg0` (`exit 1`) whereas the clean
binary accepts (`exit 0`), refuting `CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug02_parse_ok
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug02FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug02FullPlacement.wire
  obtain ⟨hpre, heval⟩ := bug02_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0
          (CryptoVerification.E2E.wirePrekey :: cleanMsg0.bytes) recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug02LoadedPlus ∗ bug02WritableInit) := fun s0 hload =>
    Entails.trans (bug02_carve_static hparse hload)
      (AtomSep.bupd_mono (AtomSep.sepConj_mono (bug02LoadedCtx_eq ▸ bug02Rebound_to_plus) Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_cleanHrm_runsTo bug02FullPlacement bug02FmtPlacement
      bug02FullPlacement.cliStoresSyms (by decide) bug02TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0 rfl bobSt0_inSpecDomain cleanMsg0.bytes
      recvCoins0 (by decide +kernel) recvBug02Ops (fun h => h) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl hpre hcarve bug02_nonProtocol_ok
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      bug02_prot_ok (by extract_loaded_ctx) (by extract_loaded_ctx) bug02_writable_ok
      (fun _ _ _ _ _ _ =>
        cliExtProtocol_recv_bug02 bug02FullPlacement bug02FmtPlacement hrt hwire
          bug02TlsLayout bug02_nonProtocol_ok bug02_prot_ok (by extract_loaded_ctx)
          (Entails.trans (by extract_loaded_ctx : bug02LoadedPlus ⊢ ProtocolFindRecvChainCleanCtx bug02Pl)
            protocolFindRecvChainCleanCtx_to_findRecvChain)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by decide)
          (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom)
          (fun _ => rfl) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
  rw [heval] at hrun
  exact refute_cleanMsg0_reject hparse hrun

end

end BugInjection.Proofs.Computational.Natural.Bug02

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
import BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof Carrier for `Natural/Bug31` (PQXDH OTPK DH Uses `their_ik`)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug31` `libsignal-cli` AArch64 ELF.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Proofs.Computational.Natural.Bug31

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
open BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept (bug31AcceptAtom)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (codeAtom_xfer)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_cleanHrm_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf (
  bug31_prekey_bridge cliExtProtocol_recv_pqxdhPatch recvPatchOps
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0Opk bobSt0Opk_inSpecDomain cleanMsgOpk0 recvCoins0 refute_cleanMsgOpk0_reject
)

private def bug31ExtraAliases : List (AtomId × AtomId) :=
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
  [ (bug31AcceptAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId) ]

private def bug31Alias : AtomId → Option AtomId := aliasWithExtra bug31ExtraAliases

declare_mutant_carve private bug31 bug31Alias
  CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr

declare_xfer_bundle bug31ExtraXfers bug31ExtraXfers_ok bug31ReboundLoadedCtx bug31Pl where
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

private def bug31LoadedPlus : SepProp :=
  MutantLoadedPlus bug31Pl bug31ReboundLoadedCtx ∗ bug31ExtraXfers

private instance instSepPersistentBug31LoadedPlus : SepPersistent bug31LoadedPlus := by
  unfold bug31LoadedPlus; infer_instance

private theorem bug31Rebound_to_plus : bug31ReboundLoadedCtx ⊢ bug31LoadedPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug31ExtraXfers_ok

private theorem bug31FmtPlacement : CliRuntimeFmtPlacement bug31Pl := {}

private theorem bug31_nonProtocol_ok :
    bug31LoadedPlus ⊢ CliNonProtocolLoaded bug31Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  prove_cli_nonProtocol_loaded bug31FullPlacement

private theorem bug31_prot_ok : ProtocolCoreSubCtxs bug31Pl bug31LoadedPlus := by
  prove_protocol_core_sub_ctxs_direct

public section

/-- **Computational disproof for `Natural/Bug31`:** the real compiled
`libsignal-cli` mutant ELF (`Pqxdh::accept` computes the optional OTPK DH with
`their_ik` instead of `their_ek`) rejects `bobSt0Opk + cleanMsgOpk0` (`exit 1`)
whereas the clean binary accepts (`exit 0`), refuting
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug31_parse_ok
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug31FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug31FullPlacement.wire
  obtain ⟨hpre, heval⟩ := bug31_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0Opk
          (CryptoVerification.E2E.wirePrekey :: cleanMsgOpk0.bytes) recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug31LoadedPlus ∗ bug31WritableInit) := fun s0 hload =>
    Entails.trans (bug31_carve_static hparse hload)
      (AtomSep.bupd_mono (AtomSep.sepConj_mono (bug31LoadedCtx_eq ▸ bug31Rebound_to_plus) Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_cleanHrm_runsTo bug31FullPlacement bug31FmtPlacement
      bug31FullPlacement.cliStoresSyms (by decide) bug31TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0Opk rfl bobSt0Opk_inSpecDomain cleanMsgOpk0.bytes
      recvCoins0 (by decide +kernel) (recvPatchOps .bug31) (fun h => h) rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hpre hcarve bug31_nonProtocol_ok
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      bug31_prot_ok (by extract_loaded_ctx) (by extract_loaded_ctx) bug31_writable_ok
      (fun _ _ _ _ _ _ =>
        cliExtProtocol_recv_pqxdhPatch .bug31 bug31FullPlacement
          bug31FmtPlacement hrt hwire bug31TlsLayout bug31_nonProtocol_ok
          bug31_prot_ok (by extract_loaded_ctx)
          (Entails.trans (by extract_loaded_ctx : bug31LoadedPlus ⊢ ProtocolFindRecvChainCleanCtx bug31Pl)
            protocolFindRecvChainCleanCtx_to_findRecvChain)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by decide)
          (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom)
          (fun _ => rfl) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
  rw [heval] at hrun
  exact refute_cleanMsgOpk0_reject hparse hrun

end

end BugInjection.Proofs.Computational.Natural.Bug31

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
# Computational Disproof Carrier for `Natural/Bug03` (PQXDH Canonicality Checks `their_ik`)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug03` `libsignal-cli` AArch64 ELF.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Proofs.Computational.Natural.Bug03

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
open BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept (bug03AcceptAtom)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (codeAtom_xfer)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_cleanHrm_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf (
  bug03_prekey_bridge cliExtProtocol_recv_pqxdhPatch recvPatchOps
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0 bobSt0_inSpecDomain highBitMsg0 recvCoins0 refute_highBit_accept
)

private def bug03ExtraAliases : List (AtomId × AtomId) :=
  (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom,
      rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom,
      rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom,
      cst16_off470Atom, cst16_off480Atom, cst16_off490Atom, cst16_off4a0Atom, cst16_off4d0Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom, str1_1_off62aAtom ]) ++
  [ (bug03AcceptAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId) ]

private def bug03Alias : AtomId → Option AtomId := aliasWithExtra bug03ExtraAliases

declare_mutant_carve private bug03 bug03Alias
  CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr

declare_xfer_bundle bug03ExtraXfers bug03ExtraXfers_ok bug03ReboundLoadedCtx bug03Pl where
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom,
      rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ cst16_off470Atom, cst16_off490Atom, cst16_off4a0Atom, cst16_off4d0Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom, str1_1_off62aAtom ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Protocol
    [ (cst16_off480Atom, cst16_off200Atom) ]

private def bug03LoadedPlus : SepProp :=
  MutantLoadedPlus bug03Pl bug03ReboundLoadedCtx ∗ bug03ExtraXfers

private instance instSepPersistentBug03LoadedPlus : SepPersistent bug03LoadedPlus := by
  unfold bug03LoadedPlus; infer_instance

private theorem bug03Rebound_to_plus : bug03ReboundLoadedCtx ⊢ bug03LoadedPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug03ExtraXfers_ok

private theorem bug03FmtPlacement : CliRuntimeFmtPlacement bug03Pl := {}

private theorem bug03_nonProtocol_ok :
    bug03LoadedPlus ⊢ CliNonProtocolLoaded bug03Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  prove_cli_nonProtocol_loaded bug03FullPlacement

private theorem bug03_prot_ok : ProtocolCoreSubCtxs bug03Pl bug03LoadedPlus := by
  prove_protocol_core_sub_ctxs_direct

public section

/-- **Computational disproof for `Natural/Bug03`:** the real compiled
`libsignal-cli` mutant ELF (`Pqxdh::accept` checks canonicality of `their_ik`
instead of `their_ek`) accepts `bobSt0 + highBitMsg0` (`exit 0`) whereas the
clean binary rejects (`exit 1`), refuting
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug03_parse_ok
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug03FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug03FullPlacement.wire
  obtain ⟨hpre, out, fs, heval⟩ := bug03_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0
          (CryptoVerification.E2E.wirePrekey :: highBitMsg0.bytes) recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug03LoadedPlus ∗ bug03WritableInit) := fun s0 hload =>
    Entails.trans (bug03_carve_static hparse hload)
      (AtomSep.bupd_mono (AtomSep.sepConj_mono (bug03LoadedCtx_eq ▸ bug03Rebound_to_plus) Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_cleanHrm_runsTo bug03FullPlacement bug03FmtPlacement
      bug03FullPlacement.cliStoresSyms (by decide) bug03TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0 rfl bobSt0_inSpecDomain highBitMsg0.bytes
      recvCoins0 (by decide +kernel) (recvPatchOps .bug03) (fun h => h) rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hpre hcarve bug03_nonProtocol_ok
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      bug03_prot_ok (by extract_loaded_ctx) (by extract_loaded_ctx) bug03_writable_ok
      (fun _ _ _ _ _ _ =>
        cliExtProtocol_recv_pqxdhPatch .bug03 bug03FullPlacement
          bug03FmtPlacement hrt hwire bug03TlsLayout bug03_nonProtocol_ok
          bug03_prot_ok (by extract_loaded_ctx)
          (Entails.trans (by extract_loaded_ctx : bug03LoadedPlus ⊢ ProtocolFindRecvChainCleanCtx bug03Pl)
            protocolFindRecvChainCleanCtx_to_findRecvChain)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by decide)
          (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom)
          (fun _ => rfl) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
  rw [heval] at hrun
  exact refute_highBit_accept hparse hrun

end

end BugInjection.Proofs.Computational.Natural.Bug03

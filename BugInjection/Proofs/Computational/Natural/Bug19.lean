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
import BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof Carrier for `Natural/Bug19` (`RootKey::create_chain` Omits Salt)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug19` `libsignal-cli` AArch64 ELF.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Proofs.Computational.Natural.Bug19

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
open BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain (bug19CreateChainAtom)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (codeAtom_xfer roData_xfer)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_cleanHrm_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom (
  cliExtProtocol_recv_bug19 recvBug19Ops
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf (bug19_prekey_bridge)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0 bobSt0_inSpecDomain cleanMsg0 recvCoins0 refute_cleanMsg0_reject
)

private def bug19ExtraAliases : List (AtomId × AtomId) :=
  (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chainAtom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom ]) ++
  [ (bug19CreateChainAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chainAtomId) ]

private def bug19Alias : AtomId → Option AtomId := aliasWithExtra bug19ExtraAliases

declare_mutant_carve private bug19 bug19Alias
  CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr

private def bug19LoadedPlus : SepProp :=
  MutantLoadedPlus bug19Pl bug19ReboundLoadedCtx ∗
  AtomSep.RODataAtomLoaded
    LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom bug19Pl

private instance instSepPersistentBug19LoadedPlus : SepPersistent bug19LoadedPlus := by
  unfold bug19LoadedPlus; infer_instance

private theorem bug19Rebound_to_plus : bug19ReboundLoadedCtx ⊢ bug19LoadedPlus :=
  dup_entails (by prove_mutant_loaded_plus)
    (roData_xfer CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom)

private theorem bug19FmtPlacement : CliRuntimeFmtPlacement bug19Pl := {}

private theorem bug19_nonProtocol_ok :
    bug19LoadedPlus ⊢ CliNonProtocolLoaded bug19Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  prove_cli_nonProtocol_loaded bug19FullPlacement

private theorem bug19_prot_ok : ProtocolCoreSubCtxs bug19Pl bug19LoadedPlus := by
  prove_protocol_core_sub_ctxs_direct

public section

/-- **Computational disproof for `Natural/Bug19`:** the real compiled
`libsignal-cli` mutant ELF (`RootKey::create_chain` omits prior root salt)
rejects `bobSt0 + cleanMsg0` (`exit 1`) whereas the clean binary accepts
(`exit 0`), refuting `CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug19_parse_ok
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug19FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug19FullPlacement.wire
  obtain ⟨hpre, heval⟩ := bug19_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0
          (CryptoVerification.E2E.wirePrekey :: cleanMsg0.bytes) recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug19LoadedPlus ∗ bug19WritableInit) := fun s0 hload =>
    Entails.trans (bug19_carve_static hparse hload)
      (AtomSep.bupd_mono (AtomSep.sepConj_mono (bug19LoadedCtx_eq ▸ bug19Rebound_to_plus) Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_cleanHrm_runsTo bug19FullPlacement bug19FmtPlacement
      bug19FullPlacement.cliStoresSyms (by decide) bug19TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0 rfl bobSt0_inSpecDomain cleanMsg0.bytes
      recvCoins0 (by decide +kernel) recvBug19Ops (fun h => h) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl hpre hcarve bug19_nonProtocol_ok
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      bug19_prot_ok (by extract_loaded_ctx) (by extract_loaded_ctx) bug19_writable_ok
      (fun _ _ _ _ _ _ =>
        cliExtProtocol_recv_bug19 bug19FullPlacement bug19FmtPlacement hrt hwire
          bug19TlsLayout bug19_nonProtocol_ok bug19_prot_ok (by extract_loaded_ctx)
          (Entails.trans (by extract_loaded_ctx : bug19LoadedPlus ⊢ ProtocolFindRecvChainCleanCtx bug19Pl)
            protocolFindRecvChainCleanCtx_to_findRecvChain)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx)
          (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chainAtom)
          (by extract_loaded_ctx) (by decide) (fun _ => rfl)
          (by extract_loaded_ctx) (by extract_loaded_ctx))
  rw [heval] at hrun
  exact refute_cleanMsg0_reject hparse hrun

end

end BugInjection.Proofs.Computational.Natural.Bug19

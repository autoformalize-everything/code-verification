/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant -- proof-setup: allow-public-import
public meta import GeneratedLean.BugInjectionMutant -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantPlacement -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit
public import BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms
import BugInjection.Proofs.Computational.NatTail.InitiateHelpers

/-!
# Static ELF64 Carving & Placement Projection for `Natural/Bug34` (`NatTail.Bug34Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` for
`natural-34-ratchet-alice-base-key-ratchet` via `Common.CarveKit` and projects
all clean `Cli`/`Protocol` loaded contexts plus `Bug34InitCtx`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug34Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (ProtocolFullLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  aliasUnit codeAtom_xfer roData_xfer
)
open BugInjection.Proofs.Computational.NatTail.InitiateHelpers (
  storesTraitVtablesLoaded_of_ctx
)
open BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a (
  Bug34InitPlacement Bug34InitCtx
)

#guard CryptoVerification.BugInjection.mutant == "natural-34-initiator-session-ratchet-key-as-base-key"

@[expose] def bug34AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_cli_handshake"
    (alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
      [ rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom,
        str1_1_off3d5Atom,
        rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom ])
    id

declare_mutant_carve bug34 bug34AliasCanonId 0x241ad0#64

/-- Concrete `Bug34InitPlacement` proof for `bug34Pl`. -/
theorem bug34InitPlacement : Bug34InitPlacement bug34Pl where
  runtime := bug34FullPlacement.runtime
  coins := bug34FullPlacement.cliAll.hrm.coins
  sym_memcpy := bug34FullPlacement.cliAll.hrm.sym_memcpy
  sym_initiate := by decide
  no_veneers := bug34FullPlacement.cliAll.hrm.no_veneers

private def bug34LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug34Pl bug34ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug34Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off3d5Atom bug34Pl

private instance instSepPersistentBug34LoadedCtxPlus :
    SepPersistent bug34LoadedCtxPlus := by
  unfold bug34LoadedCtxPlus; infer_instance

private theorem bug34LoadedCtx_to_plus :
    bug34ReboundLoadedCtx ⊢ bug34LoadedCtxPlus := by
  unfold bug34LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus)
    (dup_entails
      (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom)
      (roData_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom))

theorem bug34_nonProtocol_loaded_ok :
    bug34LoadedCtx ⊢
      CliNonProtocolLoaded bug34Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug34LoadedCtx_eq]
  refine Entails.trans bug34LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded bug34FullPlacement

theorem bug34_protocolFull_loaded_ok :
    bug34LoadedCtx ⊢ ProtocolFullLoadedCtx bug34Pl :=
  bug34LoadedCtx_eq ▸ Entails.trans bug34LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug34_edwardsTorsionFree_ok :
    bug34LoadedCtx ⊢ EdwardsTorsionFreeCtx bug34Pl :=
  bug34LoadedCtx_eq ▸ Entails.trans bug34LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug34_cliStoresDirPut_ok :
    bug34LoadedCtx ⊢ CliStoresDirPutCtx bug34Pl :=
  bug34LoadedCtx_eq ▸ Entails.trans bug34LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug34_ratchetPanicLoc_loaded_ok :
    bug34LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug34Pl :=
  bug34LoadedCtx_eq ▸ Entails.trans bug34LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug34_initCtx_ok : Bug34InitCtx bug34Pl bug34LoadedCtx where
  initiate := bug34LoadedCtx_eq ▸ (by extract_loaded_ctx)
  kemPubSer := bug34LoadedCtx_eq ▸ (by extract_loaded_ctx)
  memcpy := bug34LoadedCtx_eq ▸ (by extract_loaded_ctx)
  coins := bug34LoadedCtx_eq ▸ (by extract_loaded_ctx)
  storesVt := bug34LoadedCtx_eq ▸ storesTraitVtablesLoaded_of_ctx
    (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
    (by extract_loaded_ctx) (by extract_loaded_ctx)
  cst8Off48 := bug34LoadedCtx_eq ▸ (by extract_loaded_ctx)
  dropSs := bug34LoadedCtx_eq ▸
    codeAtom_xfer LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  dropChain := bug34LoadedCtx_eq ▸
    codeAtom_xfer LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

end BugInjection.Proofs.Computational.NatTail.Bug34Carve

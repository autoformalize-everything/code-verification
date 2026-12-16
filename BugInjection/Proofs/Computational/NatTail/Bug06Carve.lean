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
public import BugInjection.Proofs.Computational.NatTail.Bug06Initiate1
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms
import BugInjection.Proofs.Computational.NatTail.InitiateHelpers

/-!
# Static ELF64 Carving & Placement Projection for `Natural/Bug06` (`NatTail.Bug06Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` for
`natural-06-bundle-missing-kyber-sig-check` via `Common.CarveKit` and projects
all clean `Cli`/`Protocol` loaded contexts plus `Bug06InitCtx`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug06Carve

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
open BugInjection.Proofs.Computational.NatTail.Bug06Initiate1 (
  Bug06InitPlacement Bug06InitCtx
)

#guard CryptoVerification.BugInjection.mutant == "natural-06-bundle-missing-kyber-sig-check"

@[expose] def bug06AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_cli_handshake"
    [ (LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom.id,
       CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom.id),
      (LibsignalBinary.Generated.Cli.str1_1_off3d5Atom.id,
       CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom.id),
      (LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id,
       LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom.id),
      (LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_100Atom.id,
       LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_60Atom.id) ]
    id

declare_mutant_carve bug06 bug06AliasCanonId 0x241a80#64

/-- Concrete `Bug06InitPlacement` proof for `bug06Pl`. -/
theorem bug06InitPlacement : Bug06InitPlacement bug06Pl where
  runtime := bug06FullPlacement.runtime
  coins := bug06FullPlacement.cliAll.hrm.coins
  sym_memcpy := bug06FullPlacement.cliAll.hrm.sym_memcpy
  sym_initiate := by decide
  no_veneers := bug06FullPlacement.cliAll.hrm.no_veneers

private def bug06LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug06Pl bug06ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug06Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off3d5Atom bug06Pl

private instance instSepPersistentBug06LoadedCtxPlus :
    SepPersistent bug06LoadedCtxPlus := by
  unfold bug06LoadedCtxPlus; infer_instance

private theorem bug06LoadedCtx_to_plus :
    bug06ReboundLoadedCtx ⊢ bug06LoadedCtxPlus := by
  unfold bug06LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus)
    (dup_entails
      (codeAtom_xfer LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom)
      (roData_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom))

theorem bug06_nonProtocol_loaded_ok :
    bug06LoadedCtx ⊢
      CliNonProtocolLoaded bug06Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug06LoadedCtx_eq]
  refine Entails.trans bug06LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded bug06FullPlacement

theorem bug06_protocolFull_loaded_ok :
    bug06LoadedCtx ⊢ ProtocolFullLoadedCtx bug06Pl :=
  bug06LoadedCtx_eq ▸ Entails.trans bug06LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug06_edwardsTorsionFree_ok :
    bug06LoadedCtx ⊢ EdwardsTorsionFreeCtx bug06Pl :=
  bug06LoadedCtx_eq ▸ Entails.trans bug06LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug06_cliStoresDirPut_ok :
    bug06LoadedCtx ⊢ CliStoresDirPutCtx bug06Pl :=
  bug06LoadedCtx_eq ▸ Entails.trans bug06LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug06_ratchetPanicLoc_loaded_ok :
    bug06LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug06Pl :=
  bug06LoadedCtx_eq ▸ Entails.trans bug06LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug06_initCtx_ok : Bug06InitCtx bug06Pl bug06LoadedCtx where
  initiate := bug06LoadedCtx_eq ▸ (by extract_loaded_ctx)
  memcpy := bug06LoadedCtx_eq ▸ (by extract_loaded_ctx)
  coins := bug06LoadedCtx_eq ▸ (by extract_loaded_ctx)
  storesVt := bug06LoadedCtx_eq ▸ storesTraitVtablesLoaded_of_ctx
    (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
    (by extract_loaded_ctx) (by extract_loaded_ctx)
  cst8Off48 := bug06LoadedCtx_eq ▸ (by extract_loaded_ctx)
  dropSs := bug06LoadedCtx_eq ▸
    codeAtom_xfer LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  dropChain := bug06LoadedCtx_eq ▸
    codeAtom_xfer LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

end BugInjection.Proofs.Computational.NatTail.Bug06Carve

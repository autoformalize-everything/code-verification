/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantPlacement -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug02` (`Bug02.Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-unack-prekey-omitted`) via
`Common.CarveKit`, aliasing the 5 `Runtime → RustStd` and 7 `libsignal_cli_handshake → MutantAtoms`
atoms into `bug02Pl` and projecting `CliNonProtocolLoaded`, `ProtocolCoreSubCtxs`, and
`Bug02`-specific contexts.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.Bug02.Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCleanCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliHandshakeDataCtxPart1)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  aliasUnit codeAtom_xfer roData_xfer roData_reloc_xfer
)

abbrev bug02InitiateAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom

@[expose] def bug02AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_cli_handshake"
    (alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
      [ rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom,
        rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom,
        rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
        cst8_off48Atom, lanon_f338034f43cf1bed19add95adef97012_64Atom,
        str1_1_off3d5Atom, str1_1_off43eAtom ])
    id

declare_mutant_carve bug02 bug02AliasCanonId 0x241a20#64

private def bug02LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug02Pl bug02ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom bug02Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off48Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_64Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off3d5Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off43eAtom bug02Pl

private instance instSepPersistentBug02LoadedCtxPlus : SepPersistent bug02LoadedCtxPlus := by
  unfold bug02LoadedCtxPlus; infer_instance

private theorem bug02LoadedCtx_to_plus : bug02ReboundLoadedCtx ⊢ bug02LoadedCtxPlus := by
  unfold bug02LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom)
    (dup_entails (roData_reloc_xfer CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_64Atom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom)
      (roData_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off43eAtom))))))

theorem bug02_cliHrm_loaded_ok : bug02LoadedCtx ⊢ CliHrmLoadedCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_cliHandshakeData1_ok : bug02LoadedCtx ⊢ CliHandshakeDataCtxPart1 bug02Pl :=
  Entails.trans bug02_cliHrm_loaded_ok
    (by unfold CliHrmLoadedCtx LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHandshakeDataCtx; sep_cancel)

theorem bug02_nonProtocol_loaded_ok :
    bug02LoadedCtx ⊢ CliNonProtocolLoaded bug02Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug02LoadedCtx_eq]
  refine Entails.trans bug02LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded bug02FullPlacement

theorem bug02_protocolCodecs_ok : bug02LoadedCtx ⊢ ProtocolCodecsCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_protocolCodecsCore_ok : bug02LoadedCtx ⊢ ProtocolCodecsCoreCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_pqxdhCanon_ok : bug02LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_edwardsTorsionFree_ok : bug02LoadedCtx ⊢ EdwardsTorsionFreeCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_cliStoresDirPut_ok : bug02LoadedCtx ⊢ CliStoresDirPutCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_protocolRatchetPqxdh_ok : bug02LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_setSessionState_ok : bug02LoadedCtx ⊢ ProtocolSetSessionStateCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_sessionSerialize_ok : bug02LoadedCtx ⊢ ProtocolSessionSerializeCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_findRecvChain_ok : bug02LoadedCtx ⊢ ProtocolFindRecvChainCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : bug02LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug02Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem bug02_ratchetPanicLoc_ok : bug02LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug02_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug02Pl bug02LoadedCtx := by
  prove_protocol_core_sub_ctxs bug02LoadedCtx_eq bug02LoadedCtx_to_plus

theorem bug02_mutantInitiate_loaded_ok :
    bug02LoadedCtx ⊢ CodeAtomLoaded bug02InitiateAtom bug02Pl :=
  bug02LoadedCtx_eq ▸ (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.Bug02.Carve

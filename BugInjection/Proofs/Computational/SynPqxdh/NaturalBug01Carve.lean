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
# Static ELF64 Carving & Placement Projection for `Natural/Bug01` (`SynPqxdh.NaturalBug01Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`natural-01-pqxdh-pqr-chain-key-alias`)
via `Common.CarveKit`, aliasing the 5 `Runtime → RustStd` and 12 `Protocol → MutantAtoms` atoms
into `natBug01Pl` and projecting all clean `Cli`/`Protocol` contexts plus mutated
`HandshakeKeys::derive`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx ProtocolSessionCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolFindRecvChainCleanCtx
  ProtocolFindRecvChainCtx ProtocolMkgGenCtx ProtocolRootKeyCreateChainCtx
  ProtocolSessionSerializeCtx protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliHandshakeInitCodeCtx CliTryDecryptCodeCtx
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  aliasUnit codeAtom_xfer roData_xfer
)

abbrev natBug01DeriveAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom

@[expose] def natBug01AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_protocol"
    (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
      [ cst16_off470Atom, cst16_off480Atom, cst16_off490Atom, cst16_off4a0Atom, cst16_off4d0Atom,
        str1_1_off62aAtom, lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom,
        rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom,
        rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom,
        rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom,
        rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom ])
    id

declare_mutant_carve natBug01 natBug01AliasCanonId 0x241ad0#64

private def natBug01LoadedCtxPlus : SepProp :=
  MutantLoadedPlus natBug01Pl natBug01ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom natBug01Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4d0Atom natBug01Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom natBug01Pl

private instance instSepPersistentNatBug01LoadedCtxPlus :
    SepPersistent natBug01LoadedCtxPlus := by
  unfold natBug01LoadedCtxPlus; infer_instance

private theorem natBug01LoadedCtx_to_plus : natBug01ReboundLoadedCtx ⊢ natBug01LoadedCtxPlus := by
  unfold natBug01LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off4d0Atom)
      (roData_xfer CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)))

theorem natBug01_cliHrm_loaded_ok : natBug01LoadedCtx ⊢ CliHrmLoadedCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_cliHandshakeInit_loaded_ok :
    natBug01LoadedCtx ⊢ CliHandshakeInitCodeCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_cliTryDecrypt_loaded_ok : natBug01LoadedCtx ⊢ CliTryDecryptCodeCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_nonProtocol_loaded_ok :
    natBug01LoadedCtx ⊢ CliNonProtocolLoaded natBug01Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [natBug01LoadedCtx_eq]
  refine Entails.trans natBug01LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded natBug01FullPlacement

theorem natBug01_cliStoresDirPut_ok : natBug01LoadedCtx ⊢ CliStoresDirPutCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_protocolCodecsCore_ok : natBug01LoadedCtx ⊢ ProtocolCodecsCoreCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_protocolSession_ok : natBug01LoadedCtx ⊢ ProtocolSessionCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs natBug01Pl natBug01LoadedCtx := by
  prove_protocol_core_sub_ctxs natBug01LoadedCtx_eq natBug01LoadedCtx_to_plus

theorem natBug01_codecs_ok : natBug01LoadedCtx ⊢ ProtocolCodecsCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_rootKeyCreateChain_ok :
    natBug01LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_findRecvChain_ok : natBug01LoadedCtx ⊢ ProtocolFindRecvChainCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : natBug01LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx natBug01Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem natBug01_sessionSerialize_ok :
    natBug01LoadedCtx ⊢ ProtocolSessionSerializeCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_ckMsgKeys_ok : natBug01LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_mkgGen_ok : natBug01LoadedCtx ⊢ ProtocolMkgGenCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_ckNext_ok : natBug01LoadedCtx ⊢ ProtocolChainKeyNextCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug01_mutantDerive_loaded_ok :
    natBug01LoadedCtx ⊢ CodeAtomLoaded natBug01DeriveAtom natBug01Pl :=
  natBug01LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem natBug01_ro362_loaded_ok :
    natBug01LoadedCtx ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
        natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Carve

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
# Static ELF64 Carving & Placement Projection for `Natural/Bug16` (`SynPqxdh.NaturalBug16Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`natural-16-spqr-message-key-salt-omitted`)
via `Common.CarveKit`, aliasing the 5 `Runtime → RustStd` and 4 `Protocol → MutantAtoms` atoms
into `natBug16Pl` and projecting clean `Cli`/`Protocol` contexts plus mutated `generate_keys`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Carve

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
  ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx ProtocolRootKeyCreateChainCtx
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
open BugInjection.Proofs.Computational.Common.CarveKit (aliasUnit roData_xfer)

abbrev natBug16MkgGenAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom

@[expose] def natBug16AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_protocol"
    (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
      [ lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_373Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_374Atom,
        rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom ])
    id

declare_mutant_carve natBug16 natBug16AliasCanonId 0x241ad0#64

private def natBug16LoadedCtxPlus : SepProp :=
  MutantLoadedPlus natBug16Pl natBug16ReboundLoadedCtx ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom natBug16Pl

private instance instSepPersistentNatBug16LoadedCtxPlus :
    SepPersistent natBug16LoadedCtxPlus := by
  unfold natBug16LoadedCtxPlus; infer_instance

private theorem natBug16LoadedCtx_to_plus : natBug16ReboundLoadedCtx ⊢ natBug16LoadedCtxPlus := by
  unfold natBug16LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus)
    (roData_xfer CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom)

theorem natBug16_cliHrm_loaded_ok : natBug16LoadedCtx ⊢ CliHrmLoadedCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_cliHandshakeInit_loaded_ok :
    natBug16LoadedCtx ⊢ CliHandshakeInitCodeCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_cliTryDecrypt_loaded_ok : natBug16LoadedCtx ⊢ CliTryDecryptCodeCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_nonProtocol_loaded_ok :
    natBug16LoadedCtx ⊢ CliNonProtocolLoaded natBug16Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [natBug16LoadedCtx_eq]
  refine Entails.trans natBug16LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded natBug16FullPlacement

theorem natBug16_cliStoresDirPut_ok : natBug16LoadedCtx ⊢ CliStoresDirPutCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_protocolCodecsCore_ok : natBug16LoadedCtx ⊢ ProtocolCodecsCoreCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_protocolSession_ok : natBug16LoadedCtx ⊢ ProtocolSessionCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs natBug16Pl natBug16LoadedCtx := by
  prove_protocol_core_sub_ctxs natBug16LoadedCtx_eq natBug16LoadedCtx_to_plus

theorem natBug16_codecs_ok : natBug16LoadedCtx ⊢ ProtocolCodecsCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_derive_ok : natBug16LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_rootKeyCreateChain_ok :
    natBug16LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_findRecvChain_ok : natBug16LoadedCtx ⊢ ProtocolFindRecvChainCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : natBug16LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx natBug16Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem natBug16_sessionSerialize_ok :
    natBug16LoadedCtx ⊢ ProtocolSessionSerializeCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_ckMsgKeys_ok : natBug16LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_ckNext_ok : natBug16LoadedCtx ⊢ ProtocolChainKeyNextCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug16_mutantMkgGen_loaded_ok :
    natBug16LoadedCtx ⊢ CodeAtomLoaded natBug16MkgGenAtom natBug16Pl :=
  natBug16LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem natBug16_ro175_loaded_ok :
    natBug16LoadedCtx ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom
        natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Carve

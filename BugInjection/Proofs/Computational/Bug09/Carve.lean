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
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug09` (`Bug09.Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-zero-base-key-pqxdh`) via
`Common.CarveKit`, aliasing the 5 `Runtime → RustStd` code atoms, 2 GC'd `SHF_MERGE` `Crypto`
constants, and 7 recompiled `Protocol → MutantAtoms` atoms into `bug09Pl`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.Bug09.Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx ProtocolSessionCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolConsumeMkCtx
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolInitBobSessionCtx ProtocolMkgGenCtx ProtocolRootKeyCreateChainCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHandshakeInitCodeCtx CliHrmLoadedCtx CliTryDecryptCodeCtx
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  aliasByUnits codeAtom_xfer roData_xfer
)

abbrev bug09PqxdhAcceptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

@[expose] def bug09AliasCanonId (id : AtomId) : Option AtomId :=
  aliasByUnits
    [ ("curve25519_dalek",
        [ (LibsignalBinary.Generated.Crypto.cst16_off1d0Atom.id,
           LibsignalBinary.Generated.Crypto.cst16_off190Atom.id),
          (LibsignalBinary.Generated.Crypto.cst16_off1e0Atom.id,
           LibsignalBinary.Generated.Crypto.cst16_off140Atom.id) ]),
      ("libsignal_protocol",
        alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
          [ rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom,
            rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom,
            cst16_off470Atom, cst16_off480Atom, cst16_off490Atom,
            cst16_off4a0Atom, str1_1_off62aAtom ]) ]
    id

declare_mutant_carve bug09 bug09AliasCanonId 0x2418c0#64

private def bug09LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug09Pl bug09ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom bug09Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off470Atom bug09Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom bug09Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4a0Atom bug09Pl

private instance instSepPersistentBug09LoadedCtxPlus : SepPersistent bug09LoadedCtxPlus := by
  unfold bug09LoadedCtxPlus; infer_instance

private theorem bug09LoadedCtx_to_plus : bug09ReboundLoadedCtx ⊢ bug09LoadedCtxPlus := by
  unfold bug09LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom)
      (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom))))

theorem bug09_cliHrm_loaded_ok : bug09LoadedCtx ⊢ CliHrmLoadedCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_cliHandshakeInit_loaded_ok : bug09LoadedCtx ⊢ CliHandshakeInitCodeCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_cliTryDecrypt_loaded_ok : bug09LoadedCtx ⊢ CliTryDecryptCodeCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_cliStoresDirPut_ok : bug09LoadedCtx ⊢ CliStoresDirPutCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_nonProtocol_loaded_ok :
    bug09LoadedCtx ⊢ CliNonProtocolLoaded bug09Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug09LoadedCtx_eq]
  refine Entails.trans bug09LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded bug09FullPlacement

theorem bug09_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug09Pl bug09LoadedCtx := by
  prove_protocol_core_sub_ctxs bug09LoadedCtx_eq bug09LoadedCtx_to_plus

theorem bug09_protocolCodecsCore_loaded_ok : bug09LoadedCtx ⊢ ProtocolCodecsCoreCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_protocolCodecs_loaded_ok : bug09LoadedCtx ⊢ ProtocolCodecsCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_protocolSession_loaded_ok : bug09LoadedCtx ⊢ ProtocolSessionCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_setSessionState_ok : bug09LoadedCtx ⊢ ProtocolSetSessionStateCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_sessionSerialize_ok : bug09LoadedCtx ⊢ ProtocolSessionSerializeCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_handshakeKeysDerive_ok : bug09LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_pqxdhInfoRo_ok :
    bug09LoadedCtx ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
        bug09Pl :=
  bug09_handshakeKeysDerive_ok.trans (by unfold ProtocolHandshakeKeysDeriveCtx; sep_cancel)

theorem bug09_initBobSession_ok : bug09LoadedCtx ⊢ ProtocolInitBobSessionCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_rootKeyCreateChain_ok : bug09LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_mkgGen_ok : bug09LoadedCtx ⊢ ProtocolMkgGenCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_findRecvChain_ok : bug09LoadedCtx ⊢ ProtocolFindRecvChainCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : bug09LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug09Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem bug09_consumeMk_ok : bug09LoadedCtx ⊢ ProtocolConsumeMkCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_ckMsgKeys_ok : bug09LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_ckNext_ok : bug09LoadedCtx ⊢ ProtocolChainKeyNextCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_ratchetPanicLoc_ok : bug09LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug09_mutantAccept_loaded_ok :
    bug09LoadedCtx ⊢ CodeAtomLoaded bug09PqxdhAcceptAtom bug09Pl :=
  bug09LoadedCtx_eq ▸ (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.Bug09.Carve

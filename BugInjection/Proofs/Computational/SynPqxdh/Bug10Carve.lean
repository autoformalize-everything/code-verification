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
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug10` (`SynPqxdh.Bug10Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-pqxdh-kem-ss-omitted`) via
`Common.CarveKit`, aliasing the 5 `Runtime → RustStd`, 7 `Cli → MutantAtoms`, and 10
`Protocol → MutantAtoms` atoms into `bug10Pl`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.Bug10Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolConsumeMkCtx
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolInitBobSessionCtx ProtocolMkgGenCtx ProtocolRootKeyCreateChainCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliTryDecryptCodeCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  aliasByUnits codeAtom_xfer roData_xfer
)

abbrev bug10AcceptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

@[expose] def bug10AliasCanonId (id : AtomId) : Option AtomId :=
  aliasByUnits
    [ ("libsignal_cli_handshake",
        alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
          [ cst8_off48Atom, lanon_f338034f43cf1bed19add95adef97012_64Atom,
            str1_1_off3d5Atom, str1_1_off43eAtom,
            rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom,
            rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom,
            rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom ]),
      ("libsignal_protocol",
        alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
          [ cst16_off470Atom, cst16_off480Atom, cst16_off490Atom, cst16_off4a0Atom, cst16_off4d0Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom, str1_1_off62aAtom,
            rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom,
            rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom,
            rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom ]) ]
    id

declare_mutant_carve bug10 bug10AliasCanonId 0x241ad0#64

private def bug10LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug10Pl bug10ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off48Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off3d5Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off43eAtom bug10Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom bug10Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off470Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4a0Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4d0Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off62aAtom bug10Pl

private instance instSepPersistentBug10LoadedCtxPlus : SepPersistent bug10LoadedCtxPlus := by
  unfold bug10LoadedCtxPlus; infer_instance

private theorem bug10LoadedCtx_to_plus : bug10ReboundLoadedCtx ⊢ bug10LoadedCtxPlus := by
  unfold bug10LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off43eAtom)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off4d0Atom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom)
      (roData_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom))))))))))))

theorem bug10_cliHrm_loaded_ok : bug10LoadedCtx ⊢ CliHrmLoadedCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_cliTryDecrypt_loaded_ok : bug10LoadedCtx ⊢ CliTryDecryptCodeCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_nonProtocol_loaded_ok :
    bug10LoadedCtx ⊢ CliNonProtocolLoaded bug10Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug10LoadedCtx_eq]
  refine Entails.trans bug10LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded bug10FullPlacement

theorem bug10_cliStoresDirPut_ok : bug10LoadedCtx ⊢ CliStoresDirPutCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_protocolCodecsCore_ok : bug10LoadedCtx ⊢ ProtocolCodecsCoreCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_protocolSession_ok : bug10LoadedCtx ⊢ ProtocolSessionCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_pqxdhCanon_ok : bug10LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_edwardsTorsionFree_ok : bug10LoadedCtx ⊢ EdwardsTorsionFreeCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug10Pl bug10LoadedCtx := by
  prove_protocol_core_sub_ctxs bug10LoadedCtx_eq bug10LoadedCtx_to_plus

theorem bug10_codecs_ok : bug10LoadedCtx ⊢ ProtocolCodecsCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_derive_ok : bug10LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_initBobSession_ok : bug10LoadedCtx ⊢ ProtocolInitBobSessionCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_rootKeyCreateChain_ok : bug10LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_findRecvChain_ok : bug10LoadedCtx ⊢ ProtocolFindRecvChainCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : bug10LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug10Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem bug10_ratchetPanicLoc_ok : bug10LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug10_consumeMk_ok : bug10LoadedCtx ⊢ ProtocolConsumeMkCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_setSessionState_ok : bug10LoadedCtx ⊢ ProtocolSetSessionStateCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_sessionSerialize_ok : bug10LoadedCtx ⊢ ProtocolSessionSerializeCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_ckMsgKeys_ok : bug10LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_mkgGen_ok : bug10LoadedCtx ⊢ ProtocolMkgGenCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_ckNext_ok : bug10LoadedCtx ⊢ ProtocolChainKeyNextCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_mutantAccept_loaded_ok : bug10LoadedCtx ⊢ CodeAtomLoaded bug10AcceptAtom bug10Pl :=
  bug10LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug10_ro362_loaded_ok :
    bug10LoadedCtx ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
        bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug10_ro400_loaded_ok :
    bug10LoadedCtx ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
        bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.SynPqxdh.Bug10Carve

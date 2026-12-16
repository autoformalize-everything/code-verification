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
public import BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecrypt
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug08` (`SynSkipKey.Bug08Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-evicted-chain-skipped-key`)
via `Common.CarveKit`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug08Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolRatchetPqxdhCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolConsumeMkCtx ProtocolFindRecvChainCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  roDataAtomLoaded_to_findRecvChainCst8
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliRatchetDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (aliasByUnits)
open BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecrypt (bug08TryDecryptAtom)

@[expose] def bug08AliasCanonId (id : AtomId) : Option AtomId :=
  aliasByUnits
    [
      ("libsignal_cli_handshake",
        [
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off0Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off10Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off4dAtom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off2faAtom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off2c5Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off319Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off2e4Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off35Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off89Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off54Atom.id)
          ] ++
          alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
            cst8_off0Atom,
            rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
            rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
            rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom,
            rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
            rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
            rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom,
            rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom,
            rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom,
            rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
            rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
            rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
          ]),
      ("libsignal_cli_ratchet",
        [
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off70Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off0Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off80Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off10Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.cst8_off0Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off1fbAtom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off24fAtom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off54Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off5a8Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off2c5Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off682Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off2e4Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id),
            (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_35Atom.id),
            (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40Atom.id),
            (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id),
            (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_44Atom.id),
            (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_94Atom.id),
            (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id),
            (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_97Atom.id),
            (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id),
            (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125Atom.id)
          ] ++
          alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
            rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom,
            rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom,
            rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
            rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
          ]),
      ("libsignal_protocol",
        [
            (LibsignalBinary.Generated.Protocol.cst16_off150Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off1a0Atom.id),
            (LibsignalBinary.Generated.Protocol.cst16_off160Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160Atom.id),
            (LibsignalBinary.Generated.Protocol.cst16_off170Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off170Atom.id),
            (LibsignalBinary.Generated.Protocol.cst8_off20Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20Atom.id),
            (LibsignalBinary.Generated.Protocol.cst8_off28Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28Atom.id),
            (LibsignalBinary.Generated.Protocol.cst8_off30Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30Atom.id),
            (LibsignalBinary.Generated.Protocol.cst8_off38Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38Atom.id)
          ] ++
          alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
            cst16_off180Atom, cst16_off190Atom, cst16_off1a0Atom, cst16_off1b0Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_178Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_179Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_285Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_286Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_289Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_295Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_296Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_375Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_376Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_377Atom, str1_1_off4dAtom,
            str1_1_off5d4Atom, str1_1_off742Atom, str1_1_off778Atom,
            rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom,
            rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom,
            rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom
          ])
    ]
    id

declare_mutant_carve bug08 bug08AliasCanonId 0x241aa0#64

declare_xfer_bundle bug08Xfer bug08_xfer_ok bug08ReboundLoadedCtx bug08Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
    rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
    rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom
  ]
  code_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
     libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)
  ]
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (str1_1_off89Atom, str1_1_off54Atom),
    (str1_1_off2faAtom, str1_1_off2c5Atom),
    (libsignal_cli_handshake_str1_1_off0Atom, str1_1_off4dAtom)
  ]
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom,
    rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom,
    rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom
  ]
  ro_pairs LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    (cst16_off160Atom,
     libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160Atom)
  ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Protocol [
    (cst16_off170Atom, cst16_off1c0Atom)
  ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    cst16_off190Atom, cst16_off1b0Atom, lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom,
    lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom,
    lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom,
    lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom, str1_1_off4dAtom
  ]

private def bug08LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug08Pl bug08ReboundLoadedCtx ∗ bug08Xfer

private instance instSepPersistent_bug08LoadedCtxPlus :
    SepPersistent bug08LoadedCtxPlus := by
  unfold bug08LoadedCtxPlus; infer_instance

private theorem bug08LoadedCtx_to_plus :
    bug08ReboundLoadedCtx ⊢ bug08LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug08_xfer_ok

private theorem lift {P : SepProp} (h : bug08LoadedCtxPlus ⊢ P) :
    bug08LoadedCtx ⊢ P :=
  bug08LoadedCtx_eq ▸ Entails.trans bug08LoadedCtx_to_plus h

theorem bug08_cliRatchetDecrypt_loaded_ok : bug08LoadedCtx ⊢ CliRatchetDecryptLoadedCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_nonProtocol_loaded_ok :
    bug08LoadedCtx ⊢
      CliNonProtocolLoaded bug08Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  lift (by prove_cli_nonProtocol_loaded bug08FullPlacement)

theorem bug08_protocolRatchetPqxdh_ok : bug08LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_findRecvChain_ok : bug08LoadedCtx ⊢ ProtocolFindRecvChainCtx bug08Pl := by
  refine lift ?_
  unfold ProtocolFindRecvChainCtx
  exact dup_entails (by extract_loaded_ctx)
    (dup_entails (by extract_loaded_ctx)
      (dup_entails (by extract_loaded_ctx)
        (Entails.trans (by extract_loaded_ctx : bug08LoadedCtxPlus ⊢
          RODataAtomLoaded CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38Atom bug08Pl)
          (roDataAtomLoaded_to_findRecvChainCst8 (by decide) (by decide) (by decide) (by decide)))))

theorem bug08_protocolCodecs_ok : bug08LoadedCtx ⊢ ProtocolCodecsCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_consumeMk_ok : bug08LoadedCtx ⊢ ProtocolConsumeMkCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_setSessionState_ok : bug08LoadedCtx ⊢ ProtocolSetSessionStateCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_sessionSerialize_ok : bug08LoadedCtx ⊢ ProtocolSessionSerializeCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_protocolCodecsCore_ok : bug08LoadedCtx ⊢ ProtocolCodecsCoreCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_protocolSession_ok : bug08LoadedCtx ⊢ ProtocolSessionCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_pqxdhCanon_ok : bug08LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_edwardsTorsionFree_ok : bug08LoadedCtx ⊢ EdwardsTorsionFreeCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_cliStoresDirPut_ok : bug08LoadedCtx ⊢ CliStoresDirPutCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug08Pl bug08LoadedCtx := by
  prove_protocol_core_sub_ctxs bug08LoadedCtx_eq bug08LoadedCtx_to_plus

theorem bug08_tryDecrypt_loaded_ok : bug08LoadedCtx ⊢ CodeAtomLoaded bug08TryDecryptAtom bug08Pl :=
  bug08LoadedCtx_eq ▸ (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.SynSkipKey.Bug08Carve

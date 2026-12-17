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
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainClone
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug15` (`SynSkipKey.Bug15Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-skipped-key-replay`)
via `Common.CarveKit`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolFindRecvChainCleanCtx
  ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx ProtocolInitBobSessionCtx
  ProtocolMkgGenCtx ProtocolPqxdhAcceptCtx ProtocolRootKeyCreateChainCtx
  ProtocolSessionSerializeCoreCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliRatchetDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (aliasByUnits)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk (bug15ConsumeMkAtom)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt (bug15TryDecryptAtom)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFull (bug15MkCloneFullAtom)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainClone (bug15ChainCloneAtom)

@[expose] def bug15AliasCanonId (id : AtomId) : Option AtomId :=
  aliasByUnits
    [
      ("libsignal_cli_handshake",
        [
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off0Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off10Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom.id)
          ] ++
          alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
            cst8_off0Atom, str1_1_off2faAtom, str1_1_off319Atom, str1_1_off35Atom,
            str1_1_off89Atom,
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
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off35Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off24fAtom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off5a8Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off682Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off319Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id)
          ] ++
          alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
            rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom,
            rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom,
            rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom,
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
            (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_286Atom.id),
            (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id),
            (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_291Atom.id),
            (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.id),
            (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id),
            (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_607Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_606Atom.id),
            (LibsignalBinary.Generated.Protocol.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id)
          ] ++
          alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
            cst16_off180Atom, cst16_off190Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_42Atom,
            rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom,
            rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom,
            rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
            rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom
          ])
    ]
    id

declare_mutant_carve bug15 bug15AliasCanonId 0x241b10#64

declare_xfer_bundle bug15Xfer bug15_xfer_ok bug15ReboundLoadedCtx bug15Pl where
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
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    str1_1_off89Atom, str1_1_off2faAtom
  ]
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom,
    rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom,
    rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
  ]
  ro_reloc_pairs LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    (lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom,
     lanon_c518ed943afc4d1f65a73b0e5cb56628_286Atom),
    (lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom,
     lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom),
    (lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom,
     lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom),
    (lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom,
     lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom)
  ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Protocol [
    (cst16_off170Atom, cst16_off1c0Atom)
  ]
  ro_pairs LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    (str1_1_off4dAtom, str1_1_off0Atom)
  ]
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_handshake_str1_1_off0Atom, str1_1_off0Atom)
  ]

private def bug15LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug15Pl bug15ReboundLoadedCtx ∗ bug15Xfer

private instance instSepPersistent_bug15LoadedCtxPlus :
    SepPersistent bug15LoadedCtxPlus := by
  unfold bug15LoadedCtxPlus; infer_instance

private theorem bug15LoadedCtx_to_plus :
    bug15ReboundLoadedCtx ⊢ bug15LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug15_xfer_ok

private theorem lift {P : SepProp} (h : bug15LoadedCtxPlus ⊢ P) :
    bug15LoadedCtx ⊢ P :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus h

theorem bug15_cliRatchetDecrypt_loaded_ok : bug15LoadedCtx ⊢ CliRatchetDecryptLoadedCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_nonProtocol_loaded_ok :
    bug15LoadedCtx ⊢
      CliNonProtocolLoaded bug15Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  lift (by prove_cli_nonProtocol_loaded bug15FullPlacement)

theorem bug15_protocolCodecsCore_ok : bug15LoadedCtx ⊢ ProtocolCodecsCoreCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_protocolSession_ok : bug15LoadedCtx ⊢ ProtocolSessionCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_pqxdhCanon_ok : bug15LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_edwardsTorsionFree_ok : bug15LoadedCtx ⊢ EdwardsTorsionFreeCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_cliStoresDirPut_ok : bug15LoadedCtx ⊢ CliStoresDirPutCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug15Pl bug15LoadedCtx := by
  prove_protocol_core_sub_ctxs bug15LoadedCtx_eq bug15LoadedCtx_to_plus

theorem bug15_protocolCodecs_ok : bug15LoadedCtx ⊢ ProtocolCodecsCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_mkgGen_ok : bug15LoadedCtx ⊢ ProtocolMkgGenCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_handshakeKeysDerive_ok : bug15LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_rootKeyCreateChain_ok : bug15LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_pqxdhAccept_ok : bug15LoadedCtx ⊢ ProtocolPqxdhAcceptCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_initBobSession_ok : bug15LoadedCtx ⊢ ProtocolInitBobSessionCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_findRecvChain_ok : bug15LoadedCtx ⊢ ProtocolFindRecvChainCtx bug15Pl :=
  lift <| Entails.trans
    (by extract_loaded_ctx : bug15LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug15Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

theorem bug15_setSessionState_ok : bug15LoadedCtx ⊢ ProtocolSetSessionStateCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_ckMsgKeys_ok : bug15LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_ckNext_ok : bug15LoadedCtx ⊢ ProtocolChainKeyNextCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_sessionSerializeCore_ok :
    bug15LoadedCtx ⊢ ProtocolSessionSerializeCoreCtx bug15Pl :=
  lift (by extract_loaded_ctx)

theorem bug15_consumeMk_loaded_ok : bug15LoadedCtx ⊢ CodeAtomLoaded bug15ConsumeMkAtom bug15Pl :=
  bug15LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug15_tryDecrypt_loaded_ok : bug15LoadedCtx ⊢ CodeAtomLoaded bug15TryDecryptAtom bug15Pl :=
  bug15LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug15_chainClone_loaded_ok : bug15LoadedCtx ⊢ CodeAtomLoaded bug15ChainCloneAtom bug15Pl :=
  bug15LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug15_mkCloneFull_loaded_ok :
    bug15LoadedCtx ⊢ CodeAtomLoaded bug15MkCloneFullAtom bug15Pl :=
  bug15LoadedCtx_eq ▸ (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.SynSkipKey.Bug15Carve

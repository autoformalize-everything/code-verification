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
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit
import BugInjection.Proofs.Computational.Synthetic.CarveExtras
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug11` (`SynRatchet.Bug11Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-old-chain-eviction-skipped`)
via `Common.CarveKit`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug11Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolRatchetPqxdhCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCst8Ctx ProtocolFindRecvChainCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  roDataAtomLoaded_to_findRecvChainCst8
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (StoresTraitVtablesLoaded)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded nonProtocol_to_cliAll)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  chainCloneAtom decryptSignalAtom dropChainAtom dropSessionStructureAtom
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  aliasByUnits 
)
open BugInjection.Proofs.Computational.Synthetic.CarveExtras (storesTraitVtables_of_cliAll)

abbrev bug11TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

abbrev bug11Cst8Off38Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38Atom

@[expose] def bug11AliasCanonId (id : AtomId) : Option AtomId :=
  aliasByUnits
    [
      ("libsignal_cli_handshake",
        [
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0AtomId,
             LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10AtomId,
             LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0AtomId,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off0AtomId)
          ] ++
          alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
            rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
            rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
            rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId,
            rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
            rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
            rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId,
            rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId,
            rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtomId,
            rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId,
            rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
            rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId,
            lanon_f338034f43cf1bed19add95adef97012_2AtomId,
            lanon_f338034f43cf1bed19add95adef97012_4AtomId,
            lanon_f338034f43cf1bed19add95adef97012_5AtomId,
            lanon_f338034f43cf1bed19add95adef97012_8AtomId,
            lanon_f338034f43cf1bed19add95adef97012_9AtomId,
            lanon_f338034f43cf1bed19add95adef97012_10AtomId,
            lanon_f338034f43cf1bed19add95adef97012_14AtomId,
            lanon_f338034f43cf1bed19add95adef97012_19AtomId,
            lanon_f338034f43cf1bed19add95adef97012_22AtomId,
            lanon_f338034f43cf1bed19add95adef97012_23AtomId,
            lanon_f338034f43cf1bed19add95adef97012_54AtomId,
            lanon_f338034f43cf1bed19add95adef97012_55AtomId,
            lanon_f338034f43cf1bed19add95adef97012_56AtomId,
            lanon_f338034f43cf1bed19add95adef97012_57AtomId,
            lanon_f338034f43cf1bed19add95adef97012_82AtomId,
            lanon_f338034f43cf1bed19add95adef97012_85AtomId,
            lanon_f338034f43cf1bed19add95adef97012_87AtomId,
            lanon_f338034f43cf1bed19add95adef97012_91AtomId,
            lanon_f338034f43cf1bed19add95adef97012_93AtomId,
            lanon_f338034f43cf1bed19add95adef97012_94AtomId, cst8_off0AtomId,
            str1_1_off35AtomId, str1_1_off54AtomId, str1_1_off89AtomId,
            str1_1_off2faAtomId, str1_1_off319AtomId
          ]),
      ("libsignal_cli_ratchet",
        [
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off70AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off80AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId)
          ] ++
          alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
            rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId,
            rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId,
            rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId,
            rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId,
            rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId,
            rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127AtomId, str1_1_off1c6AtomId,
            str1_1_off1fbAtomId, str1_1_off24fAtomId, str1_1_off5a8AtomId,
            str1_1_off682AtomId
          ]),
      ("libsignal_protocol",
        [
            (LibsignalBinary.Generated.Protocol.cst8_off20AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20AtomId),
            (LibsignalBinary.Generated.Protocol.cst8_off28AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28AtomId),
            (LibsignalBinary.Generated.Protocol.cst8_off30AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30AtomId),
            (LibsignalBinary.Generated.Protocol.cst8_off38AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38AtomId),
            (LibsignalBinary.Generated.Protocol.cst16_off150AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId),
            (LibsignalBinary.Generated.Protocol.cst16_off160AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160AtomId),
            (LibsignalBinary.Generated.Protocol.cst16_off170AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off170AtomId)
          ] ++
          alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
            rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId,
            rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtomId,
            rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_179AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_289AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_295AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_296AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_297AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId, cst16_off180AtomId,
            cst16_off190AtomId, cst16_off1a0AtomId, cst16_off1b0AtomId,
            str1_1_off4dAtomId, str1_1_off5d4AtomId, str1_1_off742AtomId,
            str1_1_off778AtomId
          ])
    ]
    id

declare_mutant_carve bug11 bug11AliasCanonId 0x241ad0#64

declare_xfer_bundle bug11Xfer bug11_xfer_ok bug11ReboundLoadedCtx bug11Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
    rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  ]
  code_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
     libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)
  ]
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom,
    rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom,
    rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom
  ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Cli [
    (cst16_off150Atom, libsignal_cli_ratchet_cst16_off40Atom),
    (cst16_off180Atom, libsignal_cli_ratchet_cst16_off50Atom),
    (cst16_off1a0Atom, libsignal_cli_ratchet_cst16_off40Atom)
  ]
  ro_pairs LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    (cst16_off160Atom,
     libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160Atom),
    (cst8_off20Atom,
     libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20Atom),
    (cst8_off28Atom,
     libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28Atom),
    (cst8_off30Atom,
     libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30Atom),
    (str1_1_off4dAtom, str1_1_off0Atom)
  ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Protocol [
    (cst16_off170Atom, cst16_off1c0Atom)
  ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    cst16_off190Atom, cst16_off1b0Atom, lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom,
    lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom,
    lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom,
    lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom
  ]
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    str1_1_off89Atom, str1_1_off2faAtom
  ]
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_handshake_str1_1_off0Atom, str1_1_off0Atom)
  ]

private def bug11LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug11Pl bug11ReboundLoadedCtx ∗ bug11Xfer

private instance instSepPersistent_bug11LoadedCtxPlus :
    SepPersistent bug11LoadedCtxPlus := by
  unfold bug11LoadedCtxPlus; infer_instance

private theorem bug11LoadedCtx_to_plus :
    bug11ReboundLoadedCtx ⊢ bug11LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug11_xfer_ok

private theorem lift {P : SepProp} (h : bug11LoadedCtxPlus ⊢ P) :
    bug11LoadedCtx ⊢ P :=
  bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus h

theorem bug11_nonProtocol_loaded_ok :
    bug11LoadedCtx ⊢
      CliNonProtocolLoaded bug11Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  lift (by prove_cli_nonProtocol_loaded bug11FullPlacement)

theorem bug11_protocolCodecs_loaded_ok : bug11LoadedCtx ⊢ ProtocolCodecsCtx bug11Pl :=
  lift (by extract_loaded_ctx)

theorem bug11_protocolRatchetPqxdh_ok : bug11LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug11Pl :=
  lift (by extract_loaded_ctx)

theorem bug11_setSessionState_ok : bug11LoadedCtx ⊢ ProtocolSetSessionStateCtx bug11Pl :=
  lift (by extract_loaded_ctx)

theorem bug11_sessionSerialize_ok : bug11LoadedCtx ⊢ ProtocolSessionSerializeCtx bug11Pl :=
  lift (by extract_loaded_ctx)

theorem bug11_findRecvChain_ok : bug11LoadedCtx ⊢ ProtocolFindRecvChainCtx bug11Pl := by
  refine lift ?_
  have hcode : bug11LoadedCtxPlus ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom bug11Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom bug11Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off1b0Atom bug11Pl := by
    extract_loaded_ctx
  have hro : bug11LoadedCtxPlus ⊢ RODataAtomLoaded bug11Cst8Off38Atom bug11Pl := by
    extract_loaded_ctx
  have h38 : bug11LoadedCtxPlus ⊢ ProtocolFindRecvChainCst8Ctx bug11Pl :=
    Entails.trans hro (roDataAtomLoaded_to_findRecvChainCst8 (a := bug11Cst8Off38Atom)
      rfl rfl (by decide) (by decide))
  unfold ProtocolFindRecvChainCtx
  exact (dup_entails hcode h38).trans (by sep_perm)

theorem bug11_protocolCodecsCore_ok : bug11LoadedCtx ⊢ ProtocolCodecsCoreCtx bug11Pl :=
  lift (by extract_loaded_ctx)

theorem bug11_protocolSession_ok : bug11LoadedCtx ⊢ ProtocolSessionCtx bug11Pl :=
  lift (by extract_loaded_ctx)

theorem bug11_pqxdhCanon_ok : bug11LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug11Pl :=
  lift (by extract_loaded_ctx)

theorem bug11_edwardsTorsionFree_ok : bug11LoadedCtx ⊢ EdwardsTorsionFreeCtx bug11Pl :=
  lift (by extract_loaded_ctx)

theorem bug11_cliStoresDirPut_ok : bug11LoadedCtx ⊢ CliStoresDirPutCtx bug11Pl :=
  lift (by extract_loaded_ctx)

theorem bug11_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug11Pl bug11LoadedCtx := by
  prove_protocol_core_sub_ctxs bug11LoadedCtx_eq bug11LoadedCtx_to_plus

theorem bug11_ratchetNarrow_loaded_ok :
    bug11LoadedCtx ⊢
      CodeAtomLoaded decryptSignalAtom bug11Pl ∗
      CodeAtomLoaded chainCloneAtom bug11Pl ∗
      CodeAtomLoaded dropSessionStructureAtom bug11Pl ∗
      CodeAtomLoaded dropChainAtom bug11Pl ∗
      CoinsCodeCtx bug11Pl ∗
      CodeAtomLoaded bug11TryDecryptAtom bug11Pl :=
  lift (by dsimp only [CoinsCodeCtx]; extract_loaded_ctx)

theorem bug11_storesTraitVtables_ok : bug11LoadedCtx ⊢ StoresTraitVtablesLoaded bug11Pl :=
  storesTraitVtables_of_cliAll (nonProtocol_to_cliAll bug11_nonProtocol_loaded_ok)

end BugInjection.Proofs.Computational.SynRatchet.Bug11Carve

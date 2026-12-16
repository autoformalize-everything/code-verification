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
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug03` (`SynRatchet.Bug03Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-recv-chain-priv-retained`)
via `Common.CarveKit`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug03Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolRatchetPqxdhCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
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

abbrev bug03TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

@[expose] def bug03AliasCanonId (id : AtomId) : Option AtomId :=
  aliasByUnits
    [
      ("libsignal_cli_handshake",
        [
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0Atom.id,
             LibsignalBinary.Generated.Cli.cst16_off110Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10Atom.id,
             LibsignalBinary.Generated.Cli.cst16_offf0Atom.id)
          ] ++
          alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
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
            rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
            cst8_off0Atom, lanon_f338034f43cf1bed19add95adef97012_10Atom,
            lanon_f338034f43cf1bed19add95adef97012_14Atom,
            lanon_f338034f43cf1bed19add95adef97012_19Atom,
            lanon_f338034f43cf1bed19add95adef97012_22Atom,
            lanon_f338034f43cf1bed19add95adef97012_23Atom,
            lanon_f338034f43cf1bed19add95adef97012_2Atom,
            lanon_f338034f43cf1bed19add95adef97012_4Atom,
            lanon_f338034f43cf1bed19add95adef97012_54Atom,
            lanon_f338034f43cf1bed19add95adef97012_55Atom,
            lanon_f338034f43cf1bed19add95adef97012_56Atom,
            lanon_f338034f43cf1bed19add95adef97012_57Atom,
            lanon_f338034f43cf1bed19add95adef97012_5Atom,
            lanon_f338034f43cf1bed19add95adef97012_82Atom,
            lanon_f338034f43cf1bed19add95adef97012_85Atom,
            lanon_f338034f43cf1bed19add95adef97012_87Atom,
            lanon_f338034f43cf1bed19add95adef97012_8Atom,
            lanon_f338034f43cf1bed19add95adef97012_91Atom,
            lanon_f338034f43cf1bed19add95adef97012_93Atom,
            lanon_f338034f43cf1bed19add95adef97012_94Atom,
            lanon_f338034f43cf1bed19add95adef97012_9Atom, str1_1_off2faAtom,
            str1_1_off319Atom, str1_1_off35Atom, str1_1_off54Atom, str1_1_off89Atom
          ]),
      ("libsignal_cli_ratchet",
        [
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off70Atom.id,
             LibsignalBinary.Generated.Cli.cst16_off110Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off80Atom.id,
             LibsignalBinary.Generated.Cli.cst16_offf0Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.cst8_off0Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off1fbAtom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off35Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off24fAtom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off5a8Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom.id),
            (LibsignalBinary.Generated.Cli.str1_1_off682Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.str1_1_off319Atom.id)
          ] ++
          alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
            rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom,
            rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom,
            rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
            rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom
          ])
    ]
    id

declare_mutant_carve bug03 bug03AliasCanonId 0x241ad0#64

declare_xfer_bundle bug03Xfer bug03_xfer_ok bug03ReboundLoadedCtx bug03Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
    rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  ]
  code_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
     libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)
  ]
  ro_pairs LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    (str1_1_off4dAtom, str1_1_off0Atom)
  ]
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    str1_1_off89Atom, str1_1_off2faAtom
  ]
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_handshake_str1_1_off0Atom, str1_1_off0Atom)
  ]

private def bug03LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug03Pl bug03ReboundLoadedCtx ∗ bug03Xfer

private instance instSepPersistent_bug03LoadedCtxPlus :
    SepPersistent bug03LoadedCtxPlus := by
  unfold bug03LoadedCtxPlus; infer_instance

private theorem bug03LoadedCtx_to_plus :
    bug03ReboundLoadedCtx ⊢ bug03LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug03_xfer_ok

private theorem lift {P : SepProp} (h : bug03LoadedCtxPlus ⊢ P) :
    bug03LoadedCtx ⊢ P :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus h

theorem bug03_nonProtocol_loaded_ok :
    bug03LoadedCtx ⊢
      CliNonProtocolLoaded bug03Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  lift (by prove_cli_nonProtocol_loaded bug03FullPlacement)

theorem bug03_protocolCodecs_loaded_ok : bug03LoadedCtx ⊢ ProtocolCodecsCtx bug03Pl :=
  lift (by extract_loaded_ctx)

theorem bug03_protocolRatchetPqxdh_ok : bug03LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug03Pl :=
  lift (by extract_loaded_ctx)

theorem bug03_setSessionState_ok : bug03LoadedCtx ⊢ ProtocolSetSessionStateCtx bug03Pl :=
  lift (by extract_loaded_ctx)

theorem bug03_sessionSerialize_ok : bug03LoadedCtx ⊢ ProtocolSessionSerializeCtx bug03Pl :=
  lift (by extract_loaded_ctx)

theorem bug03_findRecvChain_ok : bug03LoadedCtx ⊢ ProtocolFindRecvChainCtx bug03Pl :=
  lift <| Entails.trans
    (by extract_loaded_ctx : bug03LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug03Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

theorem bug03_ratchetPanicLoc_ok : bug03LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug03Pl :=
  lift (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug03_protocolCodecsCore_ok : bug03LoadedCtx ⊢ ProtocolCodecsCoreCtx bug03Pl :=
  lift (by extract_loaded_ctx)

theorem bug03_protocolSession_ok : bug03LoadedCtx ⊢ ProtocolSessionCtx bug03Pl :=
  lift (by extract_loaded_ctx)

theorem bug03_pqxdhCanon_ok : bug03LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug03Pl :=
  lift (by extract_loaded_ctx)

theorem bug03_edwardsTorsionFree_ok : bug03LoadedCtx ⊢ EdwardsTorsionFreeCtx bug03Pl :=
  lift (by extract_loaded_ctx)

theorem bug03_cliStoresDirPut_ok : bug03LoadedCtx ⊢ CliStoresDirPutCtx bug03Pl :=
  lift (by extract_loaded_ctx)

theorem bug03_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug03Pl bug03LoadedCtx := by
  prove_protocol_core_sub_ctxs bug03LoadedCtx_eq bug03LoadedCtx_to_plus

theorem bug03_ratchetNarrow_loaded_ok :
    bug03LoadedCtx ⊢
      CodeAtomLoaded decryptSignalAtom bug03Pl ∗
      CodeAtomLoaded chainCloneAtom bug03Pl ∗
      CodeAtomLoaded dropSessionStructureAtom bug03Pl ∗
      CodeAtomLoaded dropChainAtom bug03Pl ∗
      CoinsCodeCtx bug03Pl ∗
      CodeAtomLoaded bug03TryDecryptAtom bug03Pl :=
  lift (by dsimp only [CoinsCodeCtx]; extract_loaded_ctx)

theorem bug03_storesTraitVtables_ok : bug03LoadedCtx ⊢ StoresTraitVtablesLoaded bug03Pl :=
  storesTraitVtables_of_cliAll (nonProtocol_to_cliAll bug03_nonProtocol_loaded_ok)

end BugInjection.Proofs.Computational.SynRatchet.Bug03Carve

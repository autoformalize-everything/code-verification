/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
import GeneratedLean.BugInjectionMutantAtoms
import GeneratedLean.BugInjectionMutantPlacement
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.Common.CarveKit
import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof Carrier for `Natural/Bug22` (`consume_message_key` Off-by-One)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug22` `libsignal-cli` AArch64 ELF.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Proofs.Computational.Natural.Bug22

open Arm64
open Arm64.Process (STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool RODataAtomLoaded)
open AtomSep.ObjLink (AtomId)
open VerifiedLibraries.MuslRust (blockAppSigsCodeCtx)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliCoreLoaded)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolExtRoCtx_of_siblings)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx roDataAtomLoaded_to_findRecvChainCst8
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasCanonId cliAllLoaded_of_parts cliExtraLoaded_of_primary
  cliParseLoaded_of_primary dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  codeAtom_xfer roData_xfer cliNonProtocolLoaded_of_parts spqrExtRoCtx_of_primary
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_cleanHrm_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom (
  cliExtProtocol_recv_bug22 recvBug22Ops
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2 (bug22_prekey_bridge)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0 bobSt0_inSpecDomain cleanMsg0 recvCoins0 refute_cleanMsg0_session_ne
)

section
open CryptoVerification.BugInjection.MutantAtoms

private def bug22HsAlias : Nat → Option AtomId
  | 2 => some rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | 3 => some rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | 10 => some rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId
  | 12 => some rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | 16 => some rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | 18 => some rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId
  | 20 => some rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId
  | 21 => some rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtomId
  | 28 => some rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
  | 32 => some rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | 34 => some rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId
  | 49 => some lanon_f338034f43cf1bed19add95adef97012_4AtomId
  | 51 => some lanon_f338034f43cf1bed19add95adef97012_8AtomId
  | 55 => some lanon_f338034f43cf1bed19add95adef97012_14AtomId
  | 58 => some lanon_f338034f43cf1bed19add95adef97012_19AtomId
  | 61 => some lanon_f338034f43cf1bed19add95adef97012_22AtomId
  | 62 => some lanon_f338034f43cf1bed19add95adef97012_23AtomId
  | 83 => some lanon_f338034f43cf1bed19add95adef97012_55AtomId
  | 84 => some lanon_f338034f43cf1bed19add95adef97012_56AtomId
  | 100 => some lanon_f338034f43cf1bed19add95adef97012_82AtomId
  | 103 => some lanon_f338034f43cf1bed19add95adef97012_85AtomId
  | 105 => some lanon_f338034f43cf1bed19add95adef97012_87AtomId
  | 108 => some lanon_f338034f43cf1bed19add95adef97012_91AtomId
  | 109 => some lanon_f338034f43cf1bed19add95adef97012_93AtomId
  | 110 => some lanon_f338034f43cf1bed19add95adef97012_94AtomId
  | 167 => some str1_1_off0AtomId
  | _ => none

private def bug22RatAlias : Nat → Option AtomId
  | 22 => some rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId
  | 24 => some rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  | 30 => some rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  | 40 => some rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId
  | 41 => some rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId
  | 48 => some libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
  | 56 => some rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  | 100 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21AtomId
  | 102 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId
  | 111 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId
  | 114 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42AtomId
  | 117 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45AtomId
  | 118 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46AtomId
  | 151 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96AtomId
  | 153 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98AtomId
  | 154 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId
  | 155 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100AtomId
  | 173 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127AtomId
  | _ => none

private def bug22ProtAlias : Nat → Option AtomId
  | 139 => some rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId
  | 140 => some rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtomId
  | 141 => some rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
  | 654 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId
  | 655 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_179AtomId
  | 748 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId
  | 749 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId
  | 750 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId
  | 751 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId
  | 752 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_289AtomId
  | 753 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId
  | 754 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId
  | 755 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId
  | 756 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_295AtomId
  | 757 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_296AtomId
  | 758 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_297AtomId
  | 824 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId
  | 825 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId
  | 826 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId
  | 1129 => some libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20AtomId
  | 1130 => some libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28AtomId
  | 1131 => some libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30AtomId
  | 1132 => some libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38AtomId
  | 1188 => some libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId
  | 1189 => some libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160AtomId
  | 1190 => some libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off170AtomId
  | 1191 => some cst16_off180AtomId
  | 1192 => some cst16_off190AtomId
  | 1193 => some cst16_off1a0AtomId
  | 1194 => some cst16_off1b0AtomId
  | 1284 => some str1_1_off4dAtomId
  | 1304 => some str1_1_off5d4AtomId
  | 1311 => some str1_1_off742AtomId
  | 1312 => some str1_1_off778AtomId
  | _ => none

private def bug22Alias (id : AtomId) : Option AtomId :=
  match aliasCanonId id with
  | some c => some c
  | none =>
    if id.unit == "libsignal_cli_handshake" then bug22HsAlias id.idx
    else if id.unit == "libsignal_cli_ratchet" then bug22RatAlias id.idx
    else if id.unit == "libsignal_protocol" then bug22ProtAlias id.idx
    else if id.unit == "tier1a_canon" then
      if id.idx == 22 then
        some rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId
      else none
    else if id.unit == "tier1a_ro" then
      match id.idx with
      | 2200 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId
      | 2201 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId
      | 2202 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId
      | 2203 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_289AtomId
      | 2204 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId
      | 2205 => some lanon_c518ed943afc4d1f65a73b0e5cb56628_295AtomId
      | _ => none
    else none

end

declare_mutant_carve private bug22 bug22Alias
  CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr

private theorem bug22_mdp_xfer :
    bug22ReboundLoadedCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded
      LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
      bug22Pl :=
  codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
    (hm := by decide +kernel)

private theorem bug22_decsig_xfer :
    bug22ReboundLoadedCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded
      LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom
      bug22Pl :=
  codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom

declare_xfer_bundle bug22HsXfers bug22HsXfers_ok bug22ReboundLoadedCtx bug22Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom,
      rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
      rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom,
      rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom ]

declare_xfer_bundle bug22RatXfers bug22RatXfers_ok bug22ReboundLoadedCtx bug22Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom,
      rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
      rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
      rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom ]
  code_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ (libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
       libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom) ]

declare_xfer_bundle bug22ProtRoXfers bug22ProtRoXfers_ok bug22ReboundLoadedCtx bug22Pl where
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom,
      rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom ]
  ro_reloc_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ lanon_f338034f43cf1bed19add95adef97012_19Atom,
      lanon_f338034f43cf1bed19add95adef97012_56Atom,
      lanon_f338034f43cf1bed19add95adef97012_91Atom,
      lanon_f338034f43cf1bed19add95adef97012_93Atom,
      lanon_f338034f43cf1bed19add95adef97012_8Atom,
      lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom,
      lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom,
      lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Protocol
    [ (cst16_off170Atom, cst16_off1c0Atom) ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ cst16_off1b0Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom ]

private def bug22LoadedPlus : SepProp :=
  MutantLoadedPlus bug22Pl bug22ReboundLoadedCtx ∗
    AtomSep.ObjLink.CodeAtomLoaded
      LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
      bug22Pl ∗
    AtomSep.ObjLink.CodeAtomLoaded
      LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom
      bug22Pl ∗
    bug22HsXfers ∗ bug22RatXfers ∗ bug22ProtRoXfers

private instance instSepPersistentBug22LoadedPlus : SepPersistent bug22LoadedPlus := by
  unfold bug22LoadedPlus; infer_instance

private theorem bug22Rebound_to_plus : bug22ReboundLoadedCtx ⊢ bug22LoadedPlus :=
  dup_entails (by prove_mutant_loaded_plus)
    (dup_entails bug22_mdp_xfer (dup_entails bug22_decsig_xfer
      (dup_entails bug22HsXfers_ok (dup_entails bug22RatXfers_ok bug22ProtRoXfers_ok))))

private theorem bug22FmtPlacement : CliRuntimeFmtPlacement bug22Pl := {}

private theorem bug22_nonProtocol_ok :
    bug22LoadedPlus ⊢ CliNonProtocolLoaded bug22Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  cliNonProtocolLoaded_of_parts
    (by dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
          CliLoadedCtx, CryptoLoadedCtx]; extract_loaded_ctx)
    (by extract_loaded_ctx) (by extract_loaded_ctx)
    (protocolExtRoCtx_of_siblings bug22FullPlacement.protocolFull.ext
      (by extract_loaded_ctx) (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx))
    (by extract_loaded_ctx) (spqrExtRoCtx_of_primary (by extract_loaded_ctx))
    (by extract_loaded_ctx)
    (cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx)
      (cliParseLoaded_of_primary (by extract_loaded_ctx)
        (roData_xfer LibsignalBinary.Generated.Cli.cst16_off20Atom))
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx))
    (cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom))

private theorem bug22_prot_ok : ProtocolCoreSubCtxs bug22Pl bug22LoadedPlus := by
  prove_protocol_core_sub_ctxs_direct

private theorem bug22_find_ok : bug22LoadedPlus ⊢ ProtocolFindRecvChainCtx bug22Pl := by
  unfold ProtocolFindRecvChainCtx
  exact dup_entails (by extract_loaded_ctx)
    (dup_entails (by extract_loaded_ctx)
      (dup_entails (by extract_loaded_ctx)
        (Entails.trans (by extract_loaded_ctx : bug22LoadedPlus ⊢ RODataAtomLoaded
            CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38Atom
            bug22Pl)
          (roDataAtomLoaded_to_findRecvChainCst8 (by decide) (by decide) (by decide) (by decide)))))

public section

/-- **Computational disproof for `Natural/Bug22`:** the real compiled
`libsignal-cli` mutant ELF (`consume_message_key` off-by-one chain update)
accepts `bobSt0 + cleanMsg0` while persisting an unadvanced receiver chain key
in Bob's session file, refuting `CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug22_parse_ok
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug22FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug22FullPlacement.wire
  obtain ⟨hpre, out, fs, heval, hne⟩ := bug22_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0
          (CryptoVerification.E2E.wirePrekey :: cleanMsg0.bytes) recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug22LoadedPlus ∗ bug22WritableInit) := fun s0 hload =>
    Entails.trans (bug22_carve_static hparse hload)
      (AtomSep.bupd_mono (AtomSep.sepConj_mono (bug22LoadedCtx_eq ▸ bug22Rebound_to_plus) Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_cleanHrm_runsTo bug22FullPlacement bug22FmtPlacement
      bug22FullPlacement.cliStoresSyms (by decide) bug22TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0 rfl bobSt0_inSpecDomain cleanMsg0.bytes
      recvCoins0 (by decide +kernel) recvBug22Ops (fun h => h) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl hpre hcarve bug22_nonProtocol_ok
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      bug22_prot_ok (by extract_loaded_ctx) (by extract_loaded_ctx) bug22_writable_ok
      (fun _ _ _ _ _ _ =>
        cliExtProtocol_recv_bug22 (tlsIdx := mutantCliBinTlsIdx)
          bug22FullPlacement bug22FmtPlacement hrt hwire
          bug22_nonProtocol_ok bug22_prot_ok (by extract_loaded_ctx) bug22_find_ok
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx)
          (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom)
          (by decide) (fun _ => rfl) (by extract_loaded_ctx) (by extract_loaded_ctx))
  rw [heval] at hrun
  exact refute_cleanMsg0_session_ne hparse hrun hne

end

end BugInjection.Proofs.Computational.Natural.Bug22

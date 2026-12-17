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
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.Bug12TryDecryptNarrow -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.Bug12DecryptSignal -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit
import BugInjection.Proofs.Computational.Synthetic.CarveExtras
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug12` (`SynRatchet.Bug12Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-decrypt-clone-not-persisted`)
via `Common.CarveKit`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug12Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolRatchetPqxdhCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx ProtocolSessionSerializeCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (StoresTraitVtablesLoaded)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded nonProtocol_to_cliAll)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.RatchetDefs (dropChainAtom dropSessionStructureAtom)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  aliasByUnits 
)
open BugInjection.Proofs.Computational.Synthetic.CarveExtras (storesTraitVtables_of_cliAll)
open BugInjection.Proofs.Computational.SynRatchet.Bug12TryDecryptNarrow (
  RatchetTryDecryptNarrowCtx
)
open BugInjection.Proofs.Computational.SynRatchet.Bug12DecryptSignal (
  bug12ChainCloneAtom bug12DecryptSignalAtom
)

@[expose] def bug12AliasCanonId (id : AtomId) : Option AtomId :=
  aliasByUnits
    [
      ("libsignal_cli_handshake",
        [
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20AtomId,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off20AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off30AtomId,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off30AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off40AtomId,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off40AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50AtomId,
             LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off60AtomId,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off60AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70AtomId,
             LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off80AtomId,
             CryptoVerification.BugInjection.MutantAtoms.cst16_off80AtomId)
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
            rNvXs1g_NtCs2kXltWtc1W_4core3fmtRReNtB6_5Debug3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
            rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
            rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId,
            rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtomId,
            lanon_f338034f43cf1bed19add95adef97012_4AtomId,
            lanon_f338034f43cf1bed19add95adef97012_8AtomId,
            lanon_f338034f43cf1bed19add95adef97012_12AtomId,
            lanon_f338034f43cf1bed19add95adef97012_14AtomId,
            lanon_f338034f43cf1bed19add95adef97012_17AtomId,
            lanon_f338034f43cf1bed19add95adef97012_19AtomId,
            lanon_f338034f43cf1bed19add95adef97012_20AtomId,
            lanon_f338034f43cf1bed19add95adef97012_21AtomId,
            lanon_f338034f43cf1bed19add95adef97012_22AtomId,
            lanon_f338034f43cf1bed19add95adef97012_23AtomId,
            lanon_f338034f43cf1bed19add95adef97012_41AtomId,
            lanon_f338034f43cf1bed19add95adef97012_42AtomId,
            lanon_f338034f43cf1bed19add95adef97012_44AtomId,
            lanon_f338034f43cf1bed19add95adef97012_45AtomId,
            lanon_f338034f43cf1bed19add95adef97012_51AtomId,
            lanon_f338034f43cf1bed19add95adef97012_52AtomId,
            lanon_f338034f43cf1bed19add95adef97012_55AtomId,
            lanon_f338034f43cf1bed19add95adef97012_56AtomId,
            lanon_f338034f43cf1bed19add95adef97012_67AtomId,
            lanon_f338034f43cf1bed19add95adef97012_68AtomId,
            lanon_f338034f43cf1bed19add95adef97012_71AtomId,
            lanon_f338034f43cf1bed19add95adef97012_72AtomId,
            lanon_f338034f43cf1bed19add95adef97012_73AtomId,
            lanon_f338034f43cf1bed19add95adef97012_74AtomId,
            lanon_f338034f43cf1bed19add95adef97012_75AtomId,
            lanon_f338034f43cf1bed19add95adef97012_76AtomId,
            lanon_f338034f43cf1bed19add95adef97012_77AtomId,
            lanon_f338034f43cf1bed19add95adef97012_78AtomId,
            lanon_f338034f43cf1bed19add95adef97012_81AtomId,
            lanon_f338034f43cf1bed19add95adef97012_82AtomId,
            lanon_f338034f43cf1bed19add95adef97012_83AtomId,
            lanon_f338034f43cf1bed19add95adef97012_84AtomId,
            lanon_f338034f43cf1bed19add95adef97012_85AtomId,
            lanon_f338034f43cf1bed19add95adef97012_86AtomId,
            lanon_f338034f43cf1bed19add95adef97012_87AtomId,
            lanon_f338034f43cf1bed19add95adef97012_88AtomId,
            lanon_f338034f43cf1bed19add95adef97012_89AtomId,
            lanon_f338034f43cf1bed19add95adef97012_91AtomId,
            lanon_f338034f43cf1bed19add95adef97012_93AtomId,
            lanon_f338034f43cf1bed19add95adef97012_94AtomId,
            lanon_f338034f43cf1bed19add95adef97012_113AtomId,
            lanon_f338034f43cf1bed19add95adef97012_114AtomId, cst16_offc0AtomId,
            cst16_offd0AtomId, cst16_offe0AtomId, cst8_off0AtomId, cst8_off8AtomId,
            cst8_off10AtomId, cst8_off18AtomId, cst8_off20AtomId, cst8_off28AtomId,
            cst8_off30AtomId, cst8_off38AtomId, cst8_off50AtomId, cst8_off60AtomId,
            cst8_off68AtomId, str1_1_offd8AtomId, str1_1_off11fAtomId,
            str1_1_off121AtomId, str1_1_off169AtomId, str1_1_off1c8AtomId,
            str1_1_off226AtomId, str1_1_off47bAtomId, str1_1_off49dAtomId
          ]),
      ("libsignal_cli_ratchet",
        [
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_offb0AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_offb0AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_offc0AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_offc0AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_offd0AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_offd0AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_offe0AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_offe0AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18AtomId,
             CryptoVerification.BugInjection.MutantAtoms.cst8_off0AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off28AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off28AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off30AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off30AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off38AtomId,
             CryptoVerification.BugInjection.MutantAtoms.cst8_off18AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off40AtomId,
             CryptoVerification.BugInjection.MutantAtoms.cst8_off20AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off48AtomId,
             CryptoVerification.BugInjection.MutantAtoms.cst8_off28AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off50AtomId,
             CryptoVerification.BugInjection.MutantAtoms.cst8_off30AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off58AtomId,
             CryptoVerification.BugInjection.MutantAtoms.cst8_off38AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off68AtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off68AtomId),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_str1_1_off33eAtomId,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_str1_1_off33eAtomId)
          ] ++
          alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
            rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId,
            rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId,
            rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId,
            rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId,
            rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId,
            rNvXs1g_NtCs2kXltWtc1W_4core3fmtRReNtB6_5Debug3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId,
            rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_35AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_44AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_68AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_69AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_71AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_72AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_78AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_79AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_95AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_97AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_107AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_108AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_111AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_112AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_113AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_114AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_115AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_116AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_117AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_118AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_126AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_160AtomId, cst16_offf0AtomId,
            cst16_off100AtomId, cst16_off140AtomId, cst16_off150AtomId,
            cst16_off160AtomId, cst8_off78AtomId, cst8_off80AtomId, str1_1_off2f7AtomId,
            str1_1_off340AtomId, str1_1_off388AtomId, str1_1_off3e7AtomId,
            str1_1_off445AtomId
          ])
    ]
    id

declare_mutant_carve bug12 bug12AliasCanonId 0x241aa0#64

declare_xfer_bundle bug12Xfer bug12_xfer_ok bug12ReboundLoadedCtx bug12Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  ]
  code_pairs LibsignalBinary.Proofs.Cli.RatchetDefs BugInjection.Proofs.Computational.SynRatchet.Bug12DecryptSignal [
    (tryDecryptWithStateAtom, bug12TryDecryptAtom)
  ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Cli [
    (str1_1_off4dAtom, libsignal_cli_handshake_str1_1_off0Atom)
  ]
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_handshake_cst16_off20Atom, cst16_off20Atom)
  ]
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    cst8_off10Atom, cst8_off68Atom
  ]

private def bug12LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug12Pl bug12ReboundLoadedCtx ∗ bug12Xfer

private instance instSepPersistent_bug12LoadedCtxPlus :
    SepPersistent bug12LoadedCtxPlus := by
  unfold bug12LoadedCtxPlus; infer_instance

private theorem bug12LoadedCtx_to_plus :
    bug12ReboundLoadedCtx ⊢ bug12LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug12_xfer_ok

private theorem lift {P : SepProp} (h : bug12LoadedCtxPlus ⊢ P) :
    bug12LoadedCtx ⊢ P :=
  bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus h

theorem bug12_nonProtocol_loaded_ok :
    bug12LoadedCtx ⊢
      CliNonProtocolLoaded bug12Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  lift (by prove_cli_nonProtocol_loaded bug12FullPlacement)

theorem bug12_protocolCodecs_loaded_ok : bug12LoadedCtx ⊢ ProtocolCodecsCtx bug12Pl :=
  lift (by extract_loaded_ctx)

theorem bug12_protocolRatchetPqxdh_ok : bug12LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug12Pl :=
  lift (by extract_loaded_ctx)

theorem bug12_sessionSerialize_ok : bug12LoadedCtx ⊢ ProtocolSessionSerializeCtx bug12Pl :=
  lift (by extract_loaded_ctx)

theorem bug12_findRecvChain_ok : bug12LoadedCtx ⊢ ProtocolFindRecvChainCtx bug12Pl :=
  lift <| Entails.trans
    (by extract_loaded_ctx : bug12LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug12Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

theorem bug12_ratchetPanicLoc_ok : bug12LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug12Pl :=
  lift (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug12_protocolCodecsCore_ok : bug12LoadedCtx ⊢ ProtocolCodecsCoreCtx bug12Pl :=
  lift (by extract_loaded_ctx)

theorem bug12_protocolSession_ok : bug12LoadedCtx ⊢ ProtocolSessionCtx bug12Pl :=
  lift (by extract_loaded_ctx)

theorem bug12_pqxdhCanon_ok : bug12LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug12Pl :=
  lift (by extract_loaded_ctx)

theorem bug12_edwardsTorsionFree_ok : bug12LoadedCtx ⊢ EdwardsTorsionFreeCtx bug12Pl :=
  lift (by extract_loaded_ctx)

theorem bug12_cliStoresDirPut_ok : bug12LoadedCtx ⊢ CliStoresDirPutCtx bug12Pl :=
  lift (by extract_loaded_ctx)

theorem bug12_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug12Pl bug12LoadedCtx := by
  prove_protocol_core_sub_ctxs bug12LoadedCtx_eq bug12LoadedCtx_to_plus

theorem bug12_ratchetNarrow_loaded_ok :
    bug12LoadedCtx ⊢
      CodeAtomLoaded bug12DecryptSignalAtom bug12Pl ∗
      CodeAtomLoaded bug12ChainCloneAtom bug12Pl ∗
      CodeAtomLoaded dropSessionStructureAtom bug12Pl ∗
      CodeAtomLoaded dropChainAtom bug12Pl ∗
      RatchetTryDecryptNarrowCtx bug12Pl :=
  lift (by dsimp only [RatchetTryDecryptNarrowCtx, CoinsCodeCtx]; extract_loaded_ctx)

theorem bug12_storesTraitVtables_ok : bug12LoadedCtx ⊢ StoresTraitVtablesLoaded bug12Pl :=
  storesTraitVtables_of_cliAll (nonProtocol_to_cliAll bug12_nonProtocol_loaded_ok)

end BugInjection.Proofs.Computational.SynRatchet.Bug12Carve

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
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecrypt
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Natural/Bug38` (`SynPqxdh.NaturalBug38Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes`
(`natural-38-triple-ratchet-decrypt-drops-spqr-state`) via `Common.CarveKit`, aliasing the 5
`Runtime → RustStd` and 71 pruned `Cli → MutantAtoms` atoms into `natBug38Pl`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId)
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
  ProtocolInitBobSessionCtx ProtocolMkgGenCtx ProtocolPqxdhAcceptCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliHandshakeInitCodeCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasCanonId dup_entails
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecrypt (
  NatBug38TryDecryptLoadedCtx
)

open CryptoVerification.BugInjection.MutantAtoms in
@[expose] def hsAliasIdx : Nat → Option AtomId
  | 2 => some rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
  | 3 => some rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
  | 10 => some rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id
  | 12 => some rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
  | 16 => some rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
  | 18 => some rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom.id
  | 20 => some rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom.id
  | 21 => some rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id
  | 28 => some rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id
  | 32 => some rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
  | 34 => some rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id
  | 47 => some lanon_f338034f43cf1bed19add95adef97012_2Atom.id
  | 49 => some lanon_f338034f43cf1bed19add95adef97012_4Atom.id
  | 50 => some lanon_f338034f43cf1bed19add95adef97012_5Atom.id
  | 51 => some lanon_f338034f43cf1bed19add95adef97012_8Atom.id
  | 52 => some lanon_f338034f43cf1bed19add95adef97012_9Atom.id
  | 53 => some lanon_f338034f43cf1bed19add95adef97012_10Atom.id
  | 55 => some lanon_f338034f43cf1bed19add95adef97012_14Atom.id
  | 58 => some lanon_f338034f43cf1bed19add95adef97012_19Atom.id
  | 61 => some lanon_f338034f43cf1bed19add95adef97012_22Atom.id
  | 62 => some lanon_f338034f43cf1bed19add95adef97012_23Atom.id
  | 82 => some lanon_f338034f43cf1bed19add95adef97012_54Atom.id
  | 83 => some lanon_f338034f43cf1bed19add95adef97012_55Atom.id
  | 84 => some lanon_f338034f43cf1bed19add95adef97012_56Atom.id
  | 85 => some lanon_f338034f43cf1bed19add95adef97012_57Atom.id
  | 100 => some lanon_f338034f43cf1bed19add95adef97012_82Atom.id
  | 103 => some lanon_f338034f43cf1bed19add95adef97012_85Atom.id
  | 105 => some lanon_f338034f43cf1bed19add95adef97012_87Atom.id
  | 108 => some lanon_f338034f43cf1bed19add95adef97012_91Atom.id
  | 109 => some lanon_f338034f43cf1bed19add95adef97012_93Atom.id
  | 110 => some lanon_f338034f43cf1bed19add95adef97012_94Atom.id
  | 138 => some cst16_off0Atom.id
  | 139 => some cst16_off10Atom.id
  | 153 => some cst8_off0Atom.id
  | 167 => some str1_1_off0Atom.id
  | 168 => some str1_1_off35Atom.id
  | 169 => some str1_1_off54Atom.id
  | 170 => some str1_1_off89Atom.id
  | 180 => some str1_1_off2faAtom.id
  | 181 => some str1_1_off319Atom.id
  | _ => none

open CryptoVerification.BugInjection.MutantAtoms in
@[expose] def rtAliasIdx : Nat → Option AtomId
  | 22 => some rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id
  | 24 => some rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
  | 30 => some rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
  | 40 => some rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom.id
  | 41 => some rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id
  | 48 => some libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id
  | 56 => some rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
  | 99 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom.id
  | 100 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom.id
  | 101 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom.id
  | 102 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom.id
  | 104 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom.id
  | 111 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom.id
  | 114 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom.id
  | 117 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom.id
  | 118 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom.id
  | 143 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom.id
  | 151 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id
  | 153 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id
  | 154 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom.id
  | 155 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom.id
  | 156 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom.id
  | 173 => some lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom.id
  | 248 => some libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70Atom.id
  | 249 => some libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80Atom.id
  | 268 => some libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18Atom.id
  | 288 => some str1_1_off1c6Atom.id
  | 289 => some str1_1_off1fbAtom.id
  | 291 => some str1_1_off24fAtom.id
  | 305 => some str1_1_off5a8Atom.id
  | 309 => some str1_1_off682Atom.id
  | _ => none

@[expose] def natBug38AliasCanonId (id : AtomId) : Option AtomId :=
  match aliasCanonId id with
  | some c => some c
  | none =>
  if id.unit == "libsignal_cli_handshake" then hsAliasIdx id.idx
  else if id.unit == "libsignal_cli_ratchet" then rtAliasIdx id.idx
  else none

declare_mutant_carve natBug38 natBug38AliasCanonId 0x241ad0#64

theorem natBug38_vt115_eq :
    natBug38Pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_115AtomId =
      natBug38Pl.atomAddr
        LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id := by
  decide

set_option maxHeartbeats 800000 in
declare_xfer_bundle natBug38Xfer natBug38_xfer_ok natBug38ReboundLoadedCtx natBug38Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
    rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
    rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom,
    rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom,
    rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom,
    rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
    rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom,
    rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
    rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
  ]
  code_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
     libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)
  ]
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    cst8_off0Atom,
    lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom,
    lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom,
    lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom,
    lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom,
    lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom,
    lanon_f338034f43cf1bed19add95adef97012_10Atom,
    lanon_f338034f43cf1bed19add95adef97012_2Atom,
    lanon_f338034f43cf1bed19add95adef97012_54Atom,
    lanon_f338034f43cf1bed19add95adef97012_57Atom,
    lanon_f338034f43cf1bed19add95adef97012_5Atom,
    lanon_f338034f43cf1bed19add95adef97012_9Atom,
    str1_1_off2faAtom, str1_1_off319Atom, str1_1_off35Atom, str1_1_off89Atom
  ]
  ro_reloc_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom,
    lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom,
    lanon_f338034f43cf1bed19add95adef97012_19Atom,
    lanon_f338034f43cf1bed19add95adef97012_56Atom,
    lanon_f338034f43cf1bed19add95adef97012_91Atom,
    lanon_f338034f43cf1bed19add95adef97012_93Atom
  ]
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_handshake_str1_1_off0Atom, str1_1_off0Atom),
    (libsignal_cli_ratchet_cst8_off18Atom, cst8_off0Atom),
    (str1_1_off1fbAtom, str1_1_off35Atom),
    (str1_1_off24fAtom, str1_1_off89Atom),
    (str1_1_off5a8Atom, str1_1_off2faAtom),
    (str1_1_off682Atom, str1_1_off319Atom)
  ]
  ro_pairs LibsignalBinary.Generated.Cli LibsignalBinary.Generated.Cli [
    (libsignal_cli_handshake_cst16_off0Atom, libsignal_cli_handshake_cst16_off50Atom),
    (libsignal_cli_handshake_cst16_off10Atom, libsignal_cli_handshake_cst16_off70Atom),
    (libsignal_cli_ratchet_cst16_off70Atom, libsignal_cli_handshake_cst16_off50Atom),
    (libsignal_cli_ratchet_cst16_off80Atom, libsignal_cli_handshake_cst16_off70Atom)
  ]

private def natBug38LoadedCtxPlus : SepProp :=
  MutantLoadedPlus natBug38Pl natBug38ReboundLoadedCtx ∗ natBug38Xfer

private instance instSepPersistentNatBug38LoadedCtxPlus :
    SepPersistent natBug38LoadedCtxPlus := by
  unfold natBug38LoadedCtxPlus; infer_instance

private theorem natBug38LoadedCtx_to_plus : natBug38ReboundLoadedCtx ⊢ natBug38LoadedCtxPlus := by
  unfold natBug38LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus) natBug38_xfer_ok

theorem natBug38_cliHrm_loaded_ok : natBug38LoadedCtx ⊢ CliHrmLoadedCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_nonProtocol_loaded_ok :
    natBug38LoadedCtx ⊢ CliNonProtocolLoaded natBug38Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [natBug38LoadedCtx_eq]
  refine Entails.trans natBug38LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded natBug38FullPlacement

theorem natBug38_cliStoresDirPut_ok : natBug38LoadedCtx ⊢ CliStoresDirPutCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_protocolCodecsCore_ok : natBug38LoadedCtx ⊢ ProtocolCodecsCoreCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_protocolSession_ok : natBug38LoadedCtx ⊢ ProtocolSessionCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_pqxdhCanon_ok : natBug38LoadedCtx ⊢ ProtocolPqxdhCanonCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_edwardsTorsionFree_ok : natBug38LoadedCtx ⊢ EdwardsTorsionFreeCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs natBug38Pl natBug38LoadedCtx := by
  prove_protocol_core_sub_ctxs natBug38LoadedCtx_eq natBug38LoadedCtx_to_plus

theorem natBug38_codecs_ok : natBug38LoadedCtx ⊢ ProtocolCodecsCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_derive_ok : natBug38LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_pqxdhAccept_ok : natBug38LoadedCtx ⊢ ProtocolPqxdhAcceptCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_initBob_ok : natBug38LoadedCtx ⊢ ProtocolInitBobSessionCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_rootKeyCreateChain_ok :
    natBug38LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_findRecvChain_ok : natBug38LoadedCtx ⊢ ProtocolFindRecvChainCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : natBug38LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx natBug38Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem natBug38_ratchetPanicLoc_ok : natBug38LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem natBug38_consumeMk_ok : natBug38LoadedCtx ⊢ ProtocolConsumeMkCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_setSessionState_ok : natBug38LoadedCtx ⊢ ProtocolSetSessionStateCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_sessionSerialize_ok :
    natBug38LoadedCtx ⊢ ProtocolSessionSerializeCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_ckMsgKeys_ok : natBug38LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_mkgGen_ok : natBug38LoadedCtx ⊢ ProtocolMkgGenCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_ckNext_ok : natBug38LoadedCtx ⊢ ProtocolChainKeyNextCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_cliHandshakeInit_loaded_ok :
    natBug38LoadedCtx ⊢ CliHandshakeInitCodeCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug38_tryDecrypt_loaded_ok :
    natBug38LoadedCtx ⊢ NatBug38TryDecryptLoadedCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus
    (by unfold NatBug38TryDecryptLoadedCtx; extract_loaded_ctx)

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Carve

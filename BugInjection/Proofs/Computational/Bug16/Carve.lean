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
public import BugInjection.Proofs.Computational.Bug16.StoreSession
public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey0
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug16` (`Bug16.Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-exit1-eager-session-commit`)
via `Common.CarveKit`, aliasing `Runtime → RustStd` and recompiled `libsignal_cli*` atoms.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.Bug16.Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullLoadedCtx ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs protocolCoreSubCtxs_of_full)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliCoreLoaded LibsignalCliExtraLoaded
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx)
open VerifiedLibraries.MuslRust (blockAppSigsCodeCtx)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasCanonId cliAllLoaded_of_parts cliExtraLoaded_of_primary
  cliParseLoaded_of_primary dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  cliNonProtocolLoaded_of_parts roData_xfer
)
open BugInjection.Proofs.Computational.Bug16.StoreSession (
  bug16DirPutStringAtom bug16StoreSessionPollAtom
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 (
  bug16MdpClosureAtom bug16DecryptPrekeyAtom
  b16Cst16Off20Atom b16Cst16Off30Atom b16Lanon89Atom b16Cst16Off40Atom b16Lanon20Atom
)

@[expose] def bug16AliasCanonId (id : AtomId) : Option AtomId :=
  match aliasCanonId id with
  | some c => some c
  | none =>
  if id.unit == "libsignal_cli" then
    if id.idx == 48 || id.idx == 49 || id.idx == 81 || id.idx == 136 || id.idx == 137 then none
    else some ⟨"libsignal_cli_cebd37ce25ee01b2_libsignal_cli_13ed03f358ba13f3_cgu_0_rcgu", id.idx⟩
  else if id.unit == "libsignal_cli_handshake" then
    let u :=
      "libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu"
    match id.idx with
    | 3 | 4 | 21 | 33 | 34 | 138 | 140 | 143 | 146 | 147 | 155 => some ⟨u, id.idx⟩
    | 170 | 171 | 180 => some ⟨u, id.idx - 1⟩
    | _ => none
  else if id.unit == "libsignal_cli_ratchet" then
    let u :=
      "libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu"
    match id.idx with
    | 41 | 57 | 248 | 250 | 253 | 255 | 257 => some ⟨u, id.idx⟩
    | 271 => some ⟨u, 269⟩
    | 291 | 305 => some ⟨u, id.idx - 3⟩
    | _ => none
  else none

set_option maxHeartbeats 800000 in
declare_mutant_carve bug16 bug16AliasCanonId 0x241ad0#64

set_option maxHeartbeats 800000 in
declare_xfer_bundle bug16Xfer bug16_xfer_ok bug16ReboundLoadedCtx bug16Pl where
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    cst16_off0Atom, cst16_off20Atom, cst16_off40Atom, cst16_off50Atom, cst16_off60Atom,
    cst16_off70Atom, cst16_off80Atom, cst16_off90Atom, cst16_offa0Atom, cst4_offcAtom,
    cst8Atom, cst8_off10Atom,
    lanon_003f00a79e91920624d59726495b7b90_13Atom,
    lanon_003f00a79e91920624d59726495b7b90_17Atom,
    lanon_003f00a79e91920624d59726495b7b90_29Atom,
    lanon_003f00a79e91920624d59726495b7b90_32Atom,
    lanon_003f00a79e91920624d59726495b7b90_46Atom,
    lanon_003f00a79e91920624d59726495b7b90_47Atom,
    lanon_003f00a79e91920624d59726495b7b90_48Atom,
    lanon_003f00a79e91920624d59726495b7b90_49Atom,
    lanon_003f00a79e91920624d59726495b7b90_50Atom,
    lanon_003f00a79e91920624d59726495b7b90_51Atom,
    lanon_003f00a79e91920624d59726495b7b90_53Atom,
    lanon_003f00a79e91920624d59726495b7b90_54Atom,
    lanon_003f00a79e91920624d59726495b7b90_61Atom,
    lanon_003f00a79e91920624d59726495b7b90_62Atom,
    lanon_003f00a79e91920624d59726495b7b90_64Atom,
    lanon_003f00a79e91920624d59726495b7b90_65Atom,
    lanon_003f00a79e91920624d59726495b7b90_67Atom,
    lanon_003f00a79e91920624d59726495b7b90_97Atom,
    str1_1_off2faAtom, str1_1_off89Atom
  ]
  ro_reloc_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    lanon_003f00a79e91920624d59726495b7b90_34Atom,
    lanon_003f00a79e91920624d59726495b7b90_35Atom,
    lanon_003f00a79e91920624d59726495b7b90_36Atom,
    lanon_003f00a79e91920624d59726495b7b90_37Atom,
    lanon_003f00a79e91920624d59726495b7b90_38Atom,
    lanon_003f00a79e91920624d59726495b7b90_80Atom,
    lanon_003f00a79e91920624d59726495b7b90_81Atom,
    lanon_003f00a79e91920624d59726495b7b90_82Atom,
    lanon_003f00a79e91920624d59726495b7b90_83Atom,
    lanon_003f00a79e91920624d59726495b7b90_84Atom,
    lanon_003f00a79e91920624d59726495b7b90_85Atom,
    lanon_003f00a79e91920624d59726495b7b90_86Atom,
    lanon_003f00a79e91920624d59726495b7b90_87Atom,
    lanon_003f00a79e91920624d59726495b7b90_89Atom,
    lanon_003f00a79e91920624d59726495b7b90_91Atom,
    lanon_003f00a79e91920624d59726495b7b90_92Atom,
    lanon_003f00a79e91920624d59726495b7b90_94Atom
  ]
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_handshake_cst16_off20Atom,
     libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom),
    (libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
     libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom),
    (libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom,
     libsignal_cli_cebd37ce25ee01b2_libsignal_cli_13ed03f358ba13f3_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom)
  ]
  ro_pairs LibsignalBinary.Generated.Spqr CryptoVerification.BugInjection.MutantAtoms [
    (cst16_offb0Atom,
     libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom),
    (cst8_off0Atom, cst8_off10Atom),
    (cst8_off48Atom, cst8_off68Atom),
    (cst16_off0Atom,
     libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom),
    (cst16_off10Atom,
     libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom),
    (cst16_off20Atom,
     libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom),
    (cst16_off30Atom,
     libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom),
    (cst16_off40Atom,
     libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom),
    (cst16_off50Atom,
     libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom),
    (cst16_off60Atom,
     libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom),
    (cst16_off70Atom,
     libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom)
  ]
  ro_pairs LibsignalBinary.Generated.Spqr LibsignalBinary.Generated.Cli [
    (cst32_off0Atom, cst32_off0Atom)
  ]
  ro_pairs LibsignalBinary.Generated.Spqr LibsignalBinary.Generated.Protocol [
    (cst32_off40Atom, cst32_off100Atom),
    (cst16_off100Atom, cst16_off170Atom)
  ]
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    mainAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtBI_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0EBKAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores12SessionFilesEBEAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores13IdentityFilesEBEAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores6StoresEBEAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol3kem7KeyPairECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol13SignalMessageECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey12PreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom,
    rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom,
    rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0B9Atom,
    rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identity0B9Atom,
    rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identity0B9Atom,
    rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pair0B9Atom,
    rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_id0B9Atom,
    rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session0B9Atom,
    rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session0B9Atom,
    rNCNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key0B9Atom,
    rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key0B9Atom,
    rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key0B9Atom,
    rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key0B9Atom,
    rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used0B9Atom,
    rNvCs1I412x8Eqqt_13libsignal_cli3runAtom,
    rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom,
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom,
    rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom,
    rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom,
    rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom,
    rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom,
    rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom,
    rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom,
    rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom,
    rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom,
    rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom,
    rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom,
    rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
    rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
    rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identityAtom,
    rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identityAtom,
    rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identityAtom,
    rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pairAtom,
    rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_idAtom,
    rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_sessionAtom,
    rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_sessionAtom,
    rNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_keyAtom,
    rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_keyAtom,
    rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_keyAtom,
    rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_keyAtom,
    rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_usedAtom
  ]

private def bug16LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug16Pl bug16ReboundLoadedCtx ∗ bug16Xfer

private instance instSepPersistentBug16LoadedCtxPlus : SepPersistent bug16LoadedCtxPlus := by
  unfold bug16LoadedCtxPlus; infer_instance

private theorem bug16LoadedCtx_to_plus : bug16ReboundLoadedCtx ⊢ bug16LoadedCtxPlus := by
  unfold bug16LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus) bug16_xfer_ok

theorem bug16_nonProtocol_loaded_ok :
    bug16LoadedCtx ⊢
      CliNonProtocolLoaded bug16Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug16LoadedCtx_eq]
  refine Entails.trans bug16LoadedCtx_to_plus ?_
  exact cliNonProtocolLoaded_of_parts
    (by dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
          CliLoadedCtx, CryptoLoadedCtx]
        extract_loaded_ctx)
    (by extract_loaded_ctx)
    (by extract_loaded_ctx)
    (protocolExtRoCtx_of_siblings bug16FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx))
    (by extract_loaded_ctx)
    (by unfold SpqrExtRoCtx; extract_loaded_ctx)
    (by extract_loaded_ctx)
    (cliAllLoaded_of_parts
      (by extract_loaded_ctx)
      (by extract_loaded_ctx)
      (cliParseLoaded_of_primary (by extract_loaded_ctx)
        (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom))
      (by extract_loaded_ctx)
      (by extract_loaded_ctx)
      (by extract_loaded_ctx)
      (by extract_loaded_ctx))
    (cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_xfer
        CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_str1_1_off0Atom))

theorem bug16_edwardsTorsionFree_ok : bug16LoadedCtx ⊢ EdwardsTorsionFreeCtx bug16Pl :=
  bug16LoadedCtx_eq ▸ by extract_loaded_ctx

theorem bug16_protocolFull_loaded_ok : bug16LoadedCtx ⊢ ProtocolFullLoadedCtx bug16Pl :=
  bug16LoadedCtx_eq ▸ by extract_loaded_ctx

theorem bug16_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug16Pl bug16LoadedCtx :=
  protocolCoreSubCtxs_of_full bug16_protocolFull_loaded_ok

theorem bug16_ratchetPanicLoc_ok : bug16LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug16Pl :=
  bug16LoadedCtx_eq ▸ by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx

open CryptoVerification.BugInjection.MutantAtoms in
theorem bug16_mutant_atoms_ok :
    bug16LoadedCtx ⊢
      CodeAtomLoaded bug16DirPutStringAtom bug16Pl ∗
      CodeAtomLoaded bug16StoreSessionPollAtom bug16Pl ∗
      CodeAtomLoaded bug16MdpClosureAtom bug16Pl ∗
      CodeAtomLoaded bug16DecryptPrekeyAtom bug16Pl ∗
      RODataAtomLoaded b16Cst16Off20Atom bug16Pl ∗
      RODataAtomLoaded b16Cst16Off30Atom bug16Pl ∗
      RODataAtomLoaded b16Lanon89Atom bug16Pl ∗
      RODataAtomLoaded b16Cst16Off40Atom bug16Pl ∗
      RODataAtomLoaded b16Lanon20Atom bug16Pl ∗
      CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl ∗
      CodeAtomLoaded rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom bug16Pl ∗
      CodeAtomLoaded rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug16Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl ∗
      CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl ∗
      RODataAtomLoaded libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl := by
  rw [bug16LoadedCtx_eq]
  extract_loaded_ctx

end BugInjection.Proofs.Computational.Bug16.Carve

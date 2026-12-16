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
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug13` (`Bug13.Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-signal-msg-canonical-mac`)
via `Common.CarveKit`, aliasing the 5 `Runtime → RustStd` and 49 `Protocol → MutantAtoms` atoms
into `bug13Pl` and discharging `CliNonProtocolLoaded`, `ProtocolCoreSubCtxs`, and `Bug13` atoms.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.Bug13.Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPqxdhCanonCtx ProtocolRatchetPqxdhCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCleanCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (serializeAddressesAtom)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (computeMacAtom)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (verifyMacAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliHandshakeInitCodeCtx CliTryDecryptCodeCtx
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  aliasUnit roData_xfer
)

abbrev bug13SignalMessageTryFromAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

abbrev bug13ProtoSignalMessageEncodeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto4wire13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message6encodeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEB9Atom

@[expose] def bug13AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_protocol"
    (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
      [ cst16_off4f0Atom, cst16_off500Atom, cst16_off510Atom, cst16_off520Atom,
        cst16_off560Atom, cst16_off570Atom, cst16_off580Atom, cst16_off590Atom,
        cst16_off5a0Atom, cst16_off670Atom, cst16_off680Atom,
        cst8_off148Atom, cst8_offa8Atom, cst8_offc8Atom, str1_1_off122eAtom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_59Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_60Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_61Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_64Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_65Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_79Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_119Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_120Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_121Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_250Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_326Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_327Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_328Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_350Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_371Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_372Atom,
        rNvMs1_NtCshlmZ2E5RoO1_5alloc5boxedINtB5_3BoxShE21try_clone_from_ref_inCsaH01afIOROt_18libsignal_protocolAtom,
        rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom,
        rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom,
        rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE16into_boxed_sliceCsaH01afIOROt_18libsignal_protocolAtom,
        rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom,
        rNvXs1g_NtCs2kXltWtc1W_4core3fmtRjNtB6_5Debug3fmtCsaH01afIOROt_18libsignal_protocolAtom,
        rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom,
        rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom,
        rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom,
        rNvXsr_NtCslxaXlBbp2xk_5prost5errorNtB5_11EncodeErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtom ] ++
      [ (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_510Atom.id,
         CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_511Atom.id),
        (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_559Atom.id,
         CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_560Atom.id),
        (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id,
         CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id),
        (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id,
         CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_574Atom.id),
        (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_649Atom.id,
         CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_650Atom.id),
        (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_715Atom.id,
         CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_716Atom.id),
        (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_716Atom.id,
         CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_717Atom.id),
        (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_718Atom.id,
         CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_719Atom.id) ])
    id

declare_mutant_carve bug13 bug13AliasCanonId 0x241b50#64

declare_xfer_bundle bug13Xfer bug13_xfer_ok bug13ReboundLoadedCtx bug13Pl where
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    rNvMs1_NtCshlmZ2E5RoO1_5alloc5boxedINtB5_3BoxShE21try_clone_from_ref_inCsaH01afIOROt_18libsignal_protocolAtom,
    rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom,
    rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE16into_boxed_sliceCsaH01afIOROt_18libsignal_protocolAtom,
    rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom,
    rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom,
    rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    cst16_off500Atom, cst16_off510Atom, cst16_off520Atom, cst16_off570Atom
  ]
  ro_pairs LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    (lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom,
     lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom),
    (lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom,
     lanon_c518ed943afc4d1f65a73b0e5cb56628_574Atom)
  ]

private def bug13LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug13Pl bug13ReboundLoadedCtx ∗ bug13Xfer

private instance instSepPersistentBug13LoadedCtxPlus : SepPersistent bug13LoadedCtxPlus := by
  unfold bug13LoadedCtxPlus; infer_instance

private theorem bug13LoadedCtx_to_plus : bug13ReboundLoadedCtx ⊢ bug13LoadedCtxPlus := by
  unfold bug13LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus) bug13_xfer_ok

theorem bug13_cliHrm_loaded_ok : bug13LoadedCtx ⊢ CliHrmLoadedCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_cliHandshakeInit_loaded_ok : bug13LoadedCtx ⊢ CliHandshakeInitCodeCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_cliTryDecrypt_loaded_ok : bug13LoadedCtx ⊢ CliTryDecryptCodeCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_nonProtocol_loaded_ok :
    bug13LoadedCtx ⊢ CliNonProtocolLoaded bug13Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug13LoadedCtx_eq]
  refine Entails.trans bug13LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded bug13FullPlacement

theorem bug13_protocolSession_ok : bug13LoadedCtx ⊢ ProtocolSessionCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_pqxdhCanon_ok : bug13LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_edwardsTorsionFree_ok : bug13LoadedCtx ⊢ EdwardsTorsionFreeCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_cliStoresDirPut_ok : bug13LoadedCtx ⊢ CliStoresDirPutCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_protocolRatchetPqxdh_ok : bug13LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_setSessionState_ok : bug13LoadedCtx ⊢ ProtocolSetSessionStateCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_sessionSerialize_ok : bug13LoadedCtx ⊢ ProtocolSessionSerializeCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_findRecvChain_ok : bug13LoadedCtx ⊢ ProtocolFindRecvChainCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : bug13LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug13Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem bug13_ratchetPanicLoc_ok : bug13LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug13_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug13Pl bug13LoadedCtx := by
  prove_protocol_core_sub_ctxs bug13LoadedCtx_eq bug13LoadedCtx_to_plus

theorem bug13_verifyMac_loaded_ok : bug13LoadedCtx ⊢ CodeAtomLoaded verifyMacAtom bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_computeMac_loaded_ok : bug13LoadedCtx ⊢ CodeAtomLoaded computeMacAtom bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_serializeAddrs_loaded_ok :
    bug13LoadedCtx ⊢ CodeAtomLoaded serializeAddressesAtom bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_mutantTryFrom_loaded_ok :
    bug13LoadedCtx ⊢ CodeAtomLoaded bug13SignalMessageTryFromAtom bug13Pl :=
  bug13LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug13_mutantSmEncode_loaded_ok :
    bug13LoadedCtx ⊢ CodeAtomLoaded bug13ProtoSignalMessageEncodeAtom bug13Pl :=
  bug13LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug13_cst8_offa8_loaded_ok :
    bug13LoadedCtx ⊢ RODataAtomLoaded CryptoVerification.BugInjection.MutantAtoms.cst8_offa8Atom bug13Pl :=
  bug13LoadedCtx_eq ▸ roData_xfer LibsignalBinary.Generated.Cli.cst8_off10Atom

end BugInjection.Proofs.Computational.Bug13.Carve

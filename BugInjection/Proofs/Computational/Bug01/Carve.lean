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
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug01` (`Bug01.Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-addr-key-leak`) via
`Common.CarveKit`, aliasing the 5 `Runtime → RustStd` and 27 `Protocol → MutantAtoms` overlapping
atoms into `bug01Pl`, transferring the 4 byte-identical recompiled `Protocol` code atoms plus 2
`.rodata` constants, and discharging all clean `Cli`/`Protocol` loaded contexts.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.Bug01.Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPqxdhCanonCtx ProtocolSessionCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCleanCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (computeMacAtom)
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
  aliasUnit codeAtom_xfer roData_xfer
)

abbrev bug01SignalMessageNewAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom

@[expose] def bug01AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_protocol"
    (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
      [ cst16_off3c0Atom, cst16_off3d0Atom, cst8_off90Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_250Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_326Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_327Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_328Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_350Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_363Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_364Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_366Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_368Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_369Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_371Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_372Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_559Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_649Atom,
        rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsaH01afIOROt_18libsignal_protocolAtom,
        rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom,
        rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom,
        rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtom,
        rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom,
        rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom,
        rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom,
        str1_1_off8b5Atom, str1_1_off962Atom, str1_1_off98cAtom ])
    id

declare_mutant_carve bug01 bug01AliasCanonId 0x241a70#64

private def bug01LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug01Pl bug01ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom bug01Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom bug01Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom bug01Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom bug01Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off3c0Atom bug01Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off3d0Atom bug01Pl

private instance instSepPersistentBug01LoadedCtxPlus : SepPersistent bug01LoadedCtxPlus := by
  unfold bug01LoadedCtxPlus; infer_instance

private theorem bug01LoadedCtx_to_plus : bug01ReboundLoadedCtx ⊢ bug01LoadedCtxPlus := by
  unfold bug01LoadedCtxPlus
  refine dup_entails (by prove_mutant_loaded_plus)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off3c0Atom)
      (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off3d0Atom))))))

theorem bug01_cliHrm_loaded_ok : bug01LoadedCtx ⊢ CliHrmLoadedCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_cliHandshakeInit_loaded_ok : bug01LoadedCtx ⊢ CliHandshakeInitCodeCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_cliTryDecrypt_loaded_ok : bug01LoadedCtx ⊢ CliTryDecryptCodeCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_nonProtocol_loaded_ok :
    bug01LoadedCtx ⊢ CliNonProtocolLoaded bug01Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug01LoadedCtx_eq]
  refine Entails.trans bug01LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded bug01FullPlacement

theorem bug01_protocolCodecsCore_ok : bug01LoadedCtx ⊢ ProtocolCodecsCoreCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_protocolSession_ok : bug01LoadedCtx ⊢ ProtocolSessionCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_pqxdhCanon_ok : bug01LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_edwardsTorsionFree_ok : bug01LoadedCtx ⊢ EdwardsTorsionFreeCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_cliStoresDirPut_ok : bug01LoadedCtx ⊢ CliStoresDirPutCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_protocolRatchetPqxdh_ok : bug01LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_setSessionState_ok : bug01LoadedCtx ⊢ ProtocolSetSessionStateCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_sessionSerialize_ok : bug01LoadedCtx ⊢ ProtocolSessionSerializeCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_findRecvChain_ok : bug01LoadedCtx ⊢ ProtocolFindRecvChainCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : bug01LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug01Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem bug01_ratchetPanicLoc_ok : bug01LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug01_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug01Pl bug01LoadedCtx := by
  prove_protocol_core_sub_ctxs bug01LoadedCtx_eq bug01LoadedCtx_to_plus

theorem bug01_computeMac_loaded_ok : bug01LoadedCtx ⊢ CodeAtomLoaded computeMacAtom bug01Pl :=
  bug01LoadedCtx_eq ▸ Entails.trans bug01LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug01_mutantSmNew_loaded_ok :
    bug01LoadedCtx ⊢ CodeAtomLoaded bug01SignalMessageNewAtom bug01Pl :=
  bug01LoadedCtx_eq ▸ (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.Bug01.Carve

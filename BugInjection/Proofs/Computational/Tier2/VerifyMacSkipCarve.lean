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
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPlacement -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Tier2.VerifyMacSkip` (`VerifyMacSkipCarve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` for the Bug05
(`verify_mac_with_addresses` skips constant-time equality check) mutant ELF via
`Common.CarveKit` and projects all clean `Cli`/`Protocol`/`Keygen` contexts.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipCarve

open Arm64
open AtomSep (SepProp SepPersistent Entails CodeAtomLoaded)
open AtomSep.ObjLink (AtomId LinkPlacement)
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
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (ProtocolKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (KeygenCryptoPrimaryCtx)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (CliKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliHandshakeInitCodeCtx CliTryDecryptCodeCtx
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (MutantCliStartupPlacement)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (aliasUnit)

@[expose] def aliasMutantId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_protocol"
    (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
      [ rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsaH01afIOROt_18libsignal_protocolAtom,
        rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom,
        rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom,
        rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom,
        rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtom,
        rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom,
        rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom,
        rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_250Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_326Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_327Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_328Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_363Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_364Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_366Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_368Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_369Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_559Atom,
        lanon_c518ed943afc4d1f65a73b0e5cb56628_649Atom,
        cst8_off90Atom, cst16_off3c0Atom, cst16_off3d0Atom,
        str1_1_off962Atom, str1_1_off98cAtom ])
    id

declare_mutant_carve mutantCliBin aliasMutantId 0x241ac0#64

@[expose] abbrev mutantPl : LinkPlacement := mutantCliBinPl

theorem mutantCliBinStartupPlacement : MutantCliStartupPlacement mutantPl 0x241ac0#64 :=
  { startup := mutantCliBinFullPlacement.startup
    mallocng := mutantCliBinFullPlacement.mallocng
    cliAll := mutantCliBinFullPlacement.cliAll
    entry_eq := mutantCliBinFullPlacement.entry_eq
    entry_ge_mmap_min := mutantCliBinFullPlacement.entry_ge_mmap_min
    reg_frame_zero := mutantCliBinFullPlacement.reg_frame_zero
    cxa_fin_zero := mutantCliBinFullPlacement.cxa_fin_zero
    dereg_frame_zero := mutantCliBinFullPlacement.dereg_frame_zero
    init_arr0 := mutantCliBinFullPlacement.init_arr0
    init_arr1 := mutantCliBinFullPlacement.init_arr1
    init_arr2 := mutantCliBinFullPlacement.init_arr2
    fini_arr0 := mutantCliBinFullPlacement.fini_arr0
    sym_errno := mutantCliBinFullPlacement.extra.sym_errno
    sym_getauxval := mutantCliBinFullPlacement.extra.sym_getauxval
    ven_getauxval_errno := mutantCliBinFullPlacement.extra.ven_getauxval_errno
    sym_memset := mutantCliBinFullPlacement.extra.sym_memset }

declare_xfer_bundle mutExtraXfers mutExtraXfers_ok mutantCliBinReboundLoadedCtx mutantPl where
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom,
      rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom,
      rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom,
      rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom,
      rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ cst16_off3c0Atom, cst16_off3d0Atom ]

private def mutLoadedCtxPlus : SepProp :=
  MutantLoadedPlus mutantPl mutantCliBinReboundLoadedCtx ∗ mutExtraXfers

private instance instSepPersistentMutLoadedCtxPlus : SepPersistent mutLoadedCtxPlus := by
  unfold mutLoadedCtxPlus; infer_instance

private theorem mutLoadedCtx_to_plus :
    mutantCliBinReboundLoadedCtx ⊢ mutLoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) mutExtraXfers_ok

theorem mutantCliBin_nonProtocol_loaded_ok :
    mutantCliBinLoadedCtx ⊢
      CliNonProtocolLoaded mutantPl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [mutantCliBinLoadedCtx_eq]
  refine Entails.trans mutLoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded mutantCliBinFullPlacement

theorem mutantCliBin_cliHrm_loaded_ok :
    mutantCliBinLoadedCtx ⊢ CliHrmLoadedCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_cliHandshakeInit_loaded_ok :
    mutantCliBinLoadedCtx ⊢ CliHandshakeInitCodeCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_cliTryDecrypt_loaded_ok :
    mutantCliBinLoadedCtx ⊢ CliTryDecryptCodeCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_protocolCodecsCore_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolCodecsCoreCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_protocolSession_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolSessionCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_pqxdhCanon_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolPqxdhCanonCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_edwardsTorsionFree_ok :
    mutantCliBinLoadedCtx ⊢ EdwardsTorsionFreeCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_protocolRatchetPqxdh_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolRatchetPqxdhCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_setSessionState_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolSetSessionStateCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_sessionSerialize_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolSessionSerializeCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_findRecvChain_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolFindRecvChainCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : mutLoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx mutantPl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem mutantCliBin_ratchetPanicLoc_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem mutantCliBin_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs mutantPl mutantCliBinLoadedCtx := by
  prove_protocol_core_sub_ctxs mutantCliBinLoadedCtx_eq mutLoadedCtx_to_plus

theorem mutantCliBin_keygenCryptoPrimary_loaded_ok :
    mutantCliBinLoadedCtx ⊢ KeygenCryptoPrimaryCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus
    (by dsimp only [KeygenCryptoPrimaryCtx]; extract_loaded_ctx)

theorem mutantCliBin_protocolKeygen_loaded_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolKeygenLoadedCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus
    (by dsimp only [ProtocolKeygenLoadedCtx]; extract_loaded_ctx)

theorem mutantCliBin_cliKeygen_loaded_ok :
    mutantCliBinLoadedCtx ⊢ CliKeygenLoadedCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus
    (by dsimp only [CliKeygenLoadedCtx]; extract_loaded_ctx)

theorem mutantCliBin_computeMac_loaded_ok :
    mutantCliBinLoadedCtx ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_serializeAddresses_loaded_ok :
    mutantCliBinLoadedCtx ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

theorem mutantCliBin_mutVerifyMac_loaded_ok :
    mutantCliBinLoadedCtx ⊢
      CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtom mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem mutantCliBin_cliStoresDirPut_ok :
    mutantCliBinLoadedCtx ⊢ CliStoresDirPutCtx mutantPl :=
  mutantCliBinLoadedCtx_eq ▸ Entails.trans mutLoadedCtx_to_plus (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipCarve

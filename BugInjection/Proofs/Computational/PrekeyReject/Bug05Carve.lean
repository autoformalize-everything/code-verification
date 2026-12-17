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
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Natural/Bug05` (`PrekeyReject.Bug05Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`natural-05-kem-ciphertext-prefix-slice`)
via `Common.CarveKit`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug05Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded)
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
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx
  ProtocolHandshakeKeysDeriveCtx ProtocolInitBobSessionCtx ProtocolMkgGenCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliTryDecryptCodeCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (aliasUnit)

abbrev bug05PqxdhAcceptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

@[expose] def bug05AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_protocol"
    (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
      rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom,
      rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom,
      rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom,
      rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom,
      cst16_off470Atom, cst16_off480Atom, cst16_off490Atom, cst16_off4a0Atom,
      cst16_off4d0Atom, str1_1_off62aAtom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_389Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
    ])
    id

declare_mutant_carve bug05 bug05AliasCanonId 0x241ad0#64

declare_xfer_bundle bug05Xfer bug05_xfer_ok bug05ReboundLoadedCtx bug05Pl where
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom,
    rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom,
    rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
  ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms [
    cst16_off470Atom, cst16_off490Atom, cst16_off4a0Atom, cst16_off4d0Atom,
    lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
  ]

private def bug05LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug05Pl bug05ReboundLoadedCtx ∗ bug05Xfer

private instance instSepPersistent_bug05LoadedCtxPlus :
    SepPersistent bug05LoadedCtxPlus := by
  unfold bug05LoadedCtxPlus; infer_instance

private theorem bug05LoadedCtx_to_plus :
    bug05ReboundLoadedCtx ⊢ bug05LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug05_xfer_ok

private theorem lift {P : SepProp} (h : bug05LoadedCtxPlus ⊢ P) :
    bug05LoadedCtx ⊢ P :=
  bug05LoadedCtx_eq ▸ Entails.trans bug05LoadedCtx_to_plus h

theorem bug05_cliHrm_loaded_ok : bug05LoadedCtx ⊢ CliHrmLoadedCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_cliTryDecryptCode_ok : bug05LoadedCtx ⊢ CliTryDecryptCodeCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_cliStoresDirPut_ok : bug05LoadedCtx ⊢ CliStoresDirPutCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_nonProtocol_loaded_ok :
    bug05LoadedCtx ⊢
      CliNonProtocolLoaded bug05Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  lift (by prove_cli_nonProtocol_loaded_with_hrm bug05FullPlacement (by extract_loaded_ctx))

theorem bug05_protocolCodecs_ok : bug05LoadedCtx ⊢ ProtocolCodecsCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_protocolInitBobSession_ok : bug05LoadedCtx ⊢ ProtocolInitBobSessionCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_setSessionState_ok : bug05LoadedCtx ⊢ ProtocolSetSessionStateCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_sessionSerialize_ok : bug05LoadedCtx ⊢ ProtocolSessionSerializeCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_findRecvChain_ok : bug05LoadedCtx ⊢ ProtocolFindRecvChainCtx bug05Pl :=
  lift <| Entails.trans
    (by extract_loaded_ctx : bug05LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug05Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

theorem bug05_ratchetPanicLoc_ok : bug05LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug05Pl :=
  lift (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug05_handshakeKeysDerive_ok : bug05LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_rootKeyCreateChain_ok : bug05LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_mkgGen_ok : bug05LoadedCtx ⊢ ProtocolMkgGenCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_consumeMk_ok : bug05LoadedCtx ⊢ ProtocolConsumeMkCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_ckMsgKeys_ok : bug05LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_ckNext_ok : bug05LoadedCtx ⊢ ProtocolChainKeyNextCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_protocolCodecsCore_ok : bug05LoadedCtx ⊢ ProtocolCodecsCoreCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_protocolSession_ok : bug05LoadedCtx ⊢ ProtocolSessionCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_pqxdhCanon_ok : bug05LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_edwardsTorsionFree_ok : bug05LoadedCtx ⊢ EdwardsTorsionFreeCtx bug05Pl :=
  lift (by extract_loaded_ctx)

theorem bug05_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug05Pl bug05LoadedCtx := by
  prove_protocol_core_sub_ctxs bug05LoadedCtx_eq bug05LoadedCtx_to_plus

theorem bug05_mutantPqxdhAccept_loaded_ok :
    bug05LoadedCtx ⊢ CodeAtomLoaded bug05PqxdhAcceptAtom bug05Pl :=
  bug05LoadedCtx_eq ▸ (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.PrekeyReject.Bug05Carve

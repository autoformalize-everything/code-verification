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
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Bug06Atoms
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `SynOpk.Bug06Carve` (`synthetic-keep-kpk`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` via `Common.CarveKit`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug06Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded )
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
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeDropGlueChainAtom)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (aliasUnit)
open BugInjection.Proofs.Computational.SynOpk.Bug06Atoms (
  bug06MdpAtom bug06OuterAtom
)

abbrev bug06ChainCloneAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev cleanHsDropSsAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

@[expose] def bug06AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_cli_handshake"
    ([
      (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom.id,
       CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom.id),
      (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off40Atom.id,
       CryptoVerification.BugInjection.MutantAtoms.cst16_off40Atom.id),
      (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50Atom.id,
       CryptoVerification.BugInjection.MutantAtoms.cst16_off50Atom.id),
      (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off60Atom.id,
       CryptoVerification.BugInjection.MutantAtoms.cst16_off60Atom.id),
      (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70Atom.id,
       CryptoVerification.BugInjection.MutantAtoms.cst16_off70Atom.id),
      (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off80Atom.id,
       CryptoVerification.BugInjection.MutantAtoms.cst16_off80Atom.id),
      (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off90Atom.id,
       CryptoVerification.BugInjection.MutantAtoms.cst16_off90Atom.id),
      (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_offa0Atom.id,
       CryptoVerification.BugInjection.MutantAtoms.cst16_offa0Atom.id)
    ] ++
    alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom,
      rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom,
      rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom,
      rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
      cst16_offc0Atom, cst16_offd0Atom, cst16_offe0Atom, cst8_off8Atom, cst8_off10Atom,
      cst8_off18Atom, cst8_off20Atom, cst8_off28Atom, cst8_off30Atom, cst8_off38Atom,
      cst8_off50Atom, cst8_off60Atom, cst8_off68Atom, str1_1_off226Atom
    ])
    id

declare_mutant_carve bug06 bug06AliasCanonId 0x241ad0#64

declare_xfer_bundle bug06Xfer bug06_xfer_ok bug06ReboundLoadedCtx bug06Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
    rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom
  ]
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_handshake_cst16_off20Atom, cst16_off20Atom),
    (libsignal_cli_handshake_cst16_off40Atom, cst16_off40Atom)
  ]
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    cst8_off10Atom, cst8_off68Atom
  ]

private def bug06LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug06Pl bug06ReboundLoadedCtx ∗ bug06Xfer

private instance instSepPersistent_bug06LoadedCtxPlus :
    SepPersistent bug06LoadedCtxPlus := by
  unfold bug06LoadedCtxPlus; infer_instance

private theorem bug06LoadedCtx_to_plus :
    bug06ReboundLoadedCtx ⊢ bug06LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug06_xfer_ok

private theorem lift {P : SepProp} (h : bug06LoadedCtxPlus ⊢ P) :
    bug06LoadedCtx ⊢ P :=
  bug06LoadedCtx_eq ▸ Entails.trans bug06LoadedCtx_to_plus h

theorem bug06_nonProtocol_loaded_ok :
    bug06LoadedCtx ⊢
      CliNonProtocolLoaded bug06Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  lift (by prove_cli_nonProtocol_loaded bug06FullPlacement)

theorem bug06_protocolCodecsCore_ok : bug06LoadedCtx ⊢ ProtocolCodecsCoreCtx bug06Pl :=
  lift (by extract_loaded_ctx)

theorem bug06_protocolSession_ok : bug06LoadedCtx ⊢ ProtocolSessionCtx bug06Pl :=
  lift (by extract_loaded_ctx)

theorem bug06_pqxdhCanon_ok : bug06LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug06Pl :=
  lift (by extract_loaded_ctx)

theorem bug06_edwardsTorsionFree_ok : bug06LoadedCtx ⊢ EdwardsTorsionFreeCtx bug06Pl :=
  lift (by extract_loaded_ctx)

theorem bug06_cliStoresDirPut_ok : bug06LoadedCtx ⊢ CliStoresDirPutCtx bug06Pl :=
  lift (by extract_loaded_ctx)

theorem bug06_protocolCodecs_ok : bug06LoadedCtx ⊢ ProtocolCodecsCtx bug06Pl :=
  lift (by extract_loaded_ctx)

theorem bug06_protocolRatchetPqxdh_ok : bug06LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug06Pl :=
  lift (by extract_loaded_ctx)

theorem bug06_setSessionState_ok : bug06LoadedCtx ⊢ ProtocolSetSessionStateCtx bug06Pl :=
  lift (by extract_loaded_ctx)

theorem bug06_sessionSerialize_ok : bug06LoadedCtx ⊢ ProtocolSessionSerializeCtx bug06Pl :=
  lift (by extract_loaded_ctx)

theorem bug06_findRecvChain_ok : bug06LoadedCtx ⊢ ProtocolFindRecvChainCtx bug06Pl :=
  lift <| Entails.trans
    (by extract_loaded_ctx : bug06LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug06Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

theorem bug06_ratchetPanicLoc_ok : bug06LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug06Pl :=
  lift (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug06_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug06Pl bug06LoadedCtx := by
  prove_protocol_core_sub_ctxs bug06LoadedCtx_eq bug06LoadedCtx_to_plus

theorem bug06_tryDecrypt_loaded_ok : bug06LoadedCtx ⊢ TryDecryptLoadedCtx bug06Pl :=
  lift (by extract_loaded_ctx)

theorem bug06_outerAtom_loaded_ok : bug06LoadedCtx ⊢ CodeAtomLoaded bug06OuterAtom bug06Pl :=
  bug06LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug06_mdpAtom_loaded_ok : bug06LoadedCtx ⊢ CodeAtomLoaded bug06MdpAtom bug06Pl :=
  bug06LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug06_chainClone_loaded_ok : bug06LoadedCtx ⊢ CodeAtomLoaded bug06ChainCloneAtom bug06Pl :=
  bug06LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug06_dropSs_loaded_ok : bug06LoadedCtx ⊢ CodeAtomLoaded cleanHsDropSsAtom bug06Pl :=
  bug06LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug06_dropChain_loaded_ok :
    bug06LoadedCtx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom bug06Pl :=
  bug06LoadedCtx_eq ▸ (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.SynOpk.Bug06Carve

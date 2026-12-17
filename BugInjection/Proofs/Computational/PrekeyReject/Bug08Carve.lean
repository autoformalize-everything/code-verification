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
public import BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `PrekeyReject.Bug08Carve` (`natural-08-prekey-missing-opk-id-check`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` via `Common.CarveKit`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug08Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded RODataAtomLoaded )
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
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueChainAtom handshakeDropGlueSpeJtAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (aliasUnit roData_xfer)
open BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms (
  bug08Cst16Off20Atom bug08Cst16Off30Atom bug08DropPpiAtom bug08DropSpeAtom
  bug08DropSpeJtAtom bug08Lanon89Atom bug08MdpAtom bug08OuterAtom
)

abbrev bug08ChainCloneAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev cleanHsDropSsAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

@[expose] def bug08AliasCanonId (id : AtomId) : Option AtomId :=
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
       CryptoVerification.BugInjection.MutantAtoms.cst16_off80Atom.id)
    ] ++
    alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom,
      rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom,
      rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
      cst16_offc0Atom, cst16_offd0Atom, cst16_offe0Atom, cst8_off8Atom, cst8_off10Atom,
      cst8_off18Atom, cst8_off20Atom, cst8_off28Atom, cst8_off30Atom, cst8_off38Atom,
      cst8_off50Atom, cst8_off60Atom, cst8_off68Atom, str1_1_off226Atom
    ])
    id

declare_mutant_carve bug08 bug08AliasCanonId 0x241ad0#64

declare_xfer_bundle bug08Xfer bug08_xfer_ok bug08ReboundLoadedCtx bug08Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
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

private def bug08LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug08Pl bug08ReboundLoadedCtx ∗ bug08Xfer

private instance instSepPersistent_bug08LoadedCtxPlus :
    SepPersistent bug08LoadedCtxPlus := by
  unfold bug08LoadedCtxPlus; infer_instance

private theorem bug08LoadedCtx_to_plus :
    bug08ReboundLoadedCtx ⊢ bug08LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug08_xfer_ok

private theorem lift {P : SepProp} (h : bug08LoadedCtxPlus ⊢ P) :
    bug08LoadedCtx ⊢ P :=
  bug08LoadedCtx_eq ▸ Entails.trans bug08LoadedCtx_to_plus h

theorem bug08_nonProtocol_loaded_ok :
    bug08LoadedCtx ⊢
      CliNonProtocolLoaded bug08Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  lift (by prove_cli_nonProtocol_loaded bug08FullPlacement)

theorem bug08_protocolCodecsCore_ok : bug08LoadedCtx ⊢ ProtocolCodecsCoreCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_protocolSession_ok : bug08LoadedCtx ⊢ ProtocolSessionCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_pqxdhCanon_ok : bug08LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_edwardsTorsionFree_ok : bug08LoadedCtx ⊢ EdwardsTorsionFreeCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_cliStoresDirPut_ok : bug08LoadedCtx ⊢ CliStoresDirPutCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_protocolCodecs_ok : bug08LoadedCtx ⊢ ProtocolCodecsCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_protocolRatchetPqxdh_ok : bug08LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_setSessionState_ok : bug08LoadedCtx ⊢ ProtocolSetSessionStateCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_sessionSerialize_ok : bug08LoadedCtx ⊢ ProtocolSessionSerializeCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_findRecvChain_ok : bug08LoadedCtx ⊢ ProtocolFindRecvChainCtx bug08Pl :=
  lift <| Entails.trans
    (by extract_loaded_ctx : bug08LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug08Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

theorem bug08_ratchetPanicLoc_ok : bug08LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug08Pl :=
  lift (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug08_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug08Pl bug08LoadedCtx := by
  prove_protocol_core_sub_ctxs bug08LoadedCtx_eq bug08LoadedCtx_to_plus

theorem bug08_tryDecrypt_loaded_ok : bug08LoadedCtx ⊢ TryDecryptLoadedCtx bug08Pl :=
  lift (by extract_loaded_ctx)

theorem bug08_outerAtom_loaded_ok : bug08LoadedCtx ⊢ CodeAtomLoaded bug08OuterAtom bug08Pl :=
  bug08LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug08_mdpAtom_loaded_ok : bug08LoadedCtx ⊢ CodeAtomLoaded bug08MdpAtom bug08Pl :=
  bug08LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug08_dropPpiAtom_loaded_ok : bug08LoadedCtx ⊢ CodeAtomLoaded bug08DropPpiAtom bug08Pl :=
  bug08LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug08_dropSpeAtom_loaded_ok : bug08LoadedCtx ⊢ CodeAtomLoaded bug08DropSpeAtom bug08Pl :=
  bug08LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug08_dropSpeJtAtom_loaded_ok :
    bug08LoadedCtx ⊢ RODataAtomLoaded bug08DropSpeJtAtom bug08Pl :=
  bug08LoadedCtx_eq ▸ roData_xfer handshakeDropGlueSpeJtAtom

theorem bug08_cst16Off20Atom_loaded_ok :
    bug08LoadedCtx ⊢ RODataAtomLoaded bug08Cst16Off20Atom bug08Pl :=
  bug08LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug08_cst16Off30Atom_loaded_ok :
    bug08LoadedCtx ⊢ RODataAtomLoaded bug08Cst16Off30Atom bug08Pl :=
  bug08LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug08_lanon89Atom_loaded_ok :
    bug08LoadedCtx ⊢ RODataAtomLoaded bug08Lanon89Atom bug08Pl :=
  bug08LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug08_chainClone_loaded_ok : bug08LoadedCtx ⊢ CodeAtomLoaded bug08ChainCloneAtom bug08Pl :=
  bug08LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug08_dropSs_loaded_ok : bug08LoadedCtx ⊢ CodeAtomLoaded cleanHsDropSsAtom bug08Pl :=
  bug08LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug08_dropChain_loaded_ok :
    bug08LoadedCtx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom bug08Pl :=
  bug08LoadedCtx_eq ▸ (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.PrekeyReject.Bug08Carve

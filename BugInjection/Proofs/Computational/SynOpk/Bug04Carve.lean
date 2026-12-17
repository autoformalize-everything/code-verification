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
public import BugInjection.Proofs.Computational.SynOpk.Bug04Atoms
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `SynOpk.Bug04Carve` (`synthetic-keep-opk`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` via `Common.CarveKit`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug04Carve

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
open BugInjection.Proofs.Computational.SynOpk.Bug04Atoms (
  bug04Cst16Off20Atom bug04Cst16Off30Atom bug04DropPpiAtom bug04DropSpeAtom
  bug04DropSpeJtAtom bug04Lanon89Atom bug04MdpAtom bug04OuterAtom
)

abbrev bug04ChainCloneAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev cleanHsDropSsAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

@[expose] def bug04AliasCanonId (id : AtomId) : Option AtomId :=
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

declare_mutant_carve bug04 bug04AliasCanonId 0x241ab0#64

declare_xfer_bundle bug04Xfer bug04_xfer_ok bug04ReboundLoadedCtx bug04Pl where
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

private def bug04LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug04Pl bug04ReboundLoadedCtx ∗ bug04Xfer

private instance instSepPersistent_bug04LoadedCtxPlus :
    SepPersistent bug04LoadedCtxPlus := by
  unfold bug04LoadedCtxPlus; infer_instance

private theorem bug04LoadedCtx_to_plus :
    bug04ReboundLoadedCtx ⊢ bug04LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug04_xfer_ok

private theorem lift {P : SepProp} (h : bug04LoadedCtxPlus ⊢ P) :
    bug04LoadedCtx ⊢ P :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus h

theorem bug04_nonProtocol_loaded_ok :
    bug04LoadedCtx ⊢
      CliNonProtocolLoaded bug04Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  lift (by prove_cli_nonProtocol_loaded bug04FullPlacement)

theorem bug04_protocolCodecsCore_ok : bug04LoadedCtx ⊢ ProtocolCodecsCoreCtx bug04Pl :=
  lift (by extract_loaded_ctx)

theorem bug04_protocolSession_ok : bug04LoadedCtx ⊢ ProtocolSessionCtx bug04Pl :=
  lift (by extract_loaded_ctx)

theorem bug04_pqxdhCanon_ok : bug04LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug04Pl :=
  lift (by extract_loaded_ctx)

theorem bug04_edwardsTorsionFree_ok : bug04LoadedCtx ⊢ EdwardsTorsionFreeCtx bug04Pl :=
  lift (by extract_loaded_ctx)

theorem bug04_cliStoresDirPut_ok : bug04LoadedCtx ⊢ CliStoresDirPutCtx bug04Pl :=
  lift (by extract_loaded_ctx)

theorem bug04_protocolCodecs_ok : bug04LoadedCtx ⊢ ProtocolCodecsCtx bug04Pl :=
  lift (by extract_loaded_ctx)

theorem bug04_protocolRatchetPqxdh_ok : bug04LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug04Pl :=
  lift (by extract_loaded_ctx)

theorem bug04_setSessionState_ok : bug04LoadedCtx ⊢ ProtocolSetSessionStateCtx bug04Pl :=
  lift (by extract_loaded_ctx)

theorem bug04_sessionSerialize_ok : bug04LoadedCtx ⊢ ProtocolSessionSerializeCtx bug04Pl :=
  lift (by extract_loaded_ctx)

theorem bug04_findRecvChain_ok : bug04LoadedCtx ⊢ ProtocolFindRecvChainCtx bug04Pl :=
  lift <| Entails.trans
    (by extract_loaded_ctx : bug04LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug04Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

theorem bug04_ratchetPanicLoc_ok : bug04LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug04Pl :=
  lift (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug04_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug04Pl bug04LoadedCtx := by
  prove_protocol_core_sub_ctxs bug04LoadedCtx_eq bug04LoadedCtx_to_plus

theorem bug04_tryDecrypt_loaded_ok : bug04LoadedCtx ⊢ TryDecryptLoadedCtx bug04Pl :=
  lift (by extract_loaded_ctx)

theorem bug04_outerAtom_loaded_ok : bug04LoadedCtx ⊢ CodeAtomLoaded bug04OuterAtom bug04Pl :=
  bug04LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug04_mdpAtom_loaded_ok : bug04LoadedCtx ⊢ CodeAtomLoaded bug04MdpAtom bug04Pl :=
  bug04LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug04_dropPpiAtom_loaded_ok : bug04LoadedCtx ⊢ CodeAtomLoaded bug04DropPpiAtom bug04Pl :=
  bug04LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug04_dropSpeAtom_loaded_ok : bug04LoadedCtx ⊢ CodeAtomLoaded bug04DropSpeAtom bug04Pl :=
  bug04LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug04_dropSpeJtAtom_loaded_ok :
    bug04LoadedCtx ⊢ RODataAtomLoaded bug04DropSpeJtAtom bug04Pl :=
  bug04LoadedCtx_eq ▸ roData_xfer handshakeDropGlueSpeJtAtom

theorem bug04_cst16Off20Atom_loaded_ok :
    bug04LoadedCtx ⊢ RODataAtomLoaded bug04Cst16Off20Atom bug04Pl :=
  bug04LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug04_cst16Off30Atom_loaded_ok :
    bug04LoadedCtx ⊢ RODataAtomLoaded bug04Cst16Off30Atom bug04Pl :=
  bug04LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug04_lanon89Atom_loaded_ok :
    bug04LoadedCtx ⊢ RODataAtomLoaded bug04Lanon89Atom bug04Pl :=
  bug04LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug04_chainClone_loaded_ok : bug04LoadedCtx ⊢ CodeAtomLoaded bug04ChainCloneAtom bug04Pl :=
  bug04LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug04_dropSs_loaded_ok : bug04LoadedCtx ⊢ CodeAtomLoaded cleanHsDropSsAtom bug04Pl :=
  bug04LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug04_dropChain_loaded_ok :
    bug04LoadedCtx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom bug04Pl :=
  bug04LoadedCtx_eq ▸ (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.SynOpk.Bug04Carve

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
public import BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `PrekeyReject.Bug14Carve` (`synthetic-kyber-pk-id-mismatch`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` via `Common.CarveKit`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug14Carve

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
open BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms (
  bug14Cst16Off20Atom bug14Cst16Off30Atom bug14DropPpiAtom bug14DropSpeAtom
  bug14DropSpeJtAtom bug14Lanon88Atom bug14MdpAtom bug14OuterAtom
)

abbrev bug14ChainCloneAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev cleanHsDropSsAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

@[expose] def bug14AliasCanonId (id : AtomId) : Option AtomId :=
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
      rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom,
      rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
      cst16_offc0Atom, cst16_offd0Atom, cst16_offe0Atom, cst8_off8Atom, cst8_off10Atom,
      cst8_off18Atom, cst8_off20Atom, cst8_off28Atom, cst8_off30Atom, cst8_off38Atom,
      cst8_off50Atom, cst8_off60Atom, cst8_off68Atom, str1_1_off226Atom
    ])
    id

declare_mutant_carve bug14 bug14AliasCanonId 0x241ac0#64

declare_xfer_bundle bug14Xfer bug14_xfer_ok bug14ReboundLoadedCtx bug14Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
    rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom,
    rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  ]
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_handshake_cst16_off20Atom, cst16_off20Atom),
    (libsignal_cli_handshake_cst16_off40Atom, cst16_off40Atom)
  ]
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    cst8_off10Atom, cst8_off68Atom
  ]

private def bug14LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug14Pl bug14ReboundLoadedCtx ∗ bug14Xfer

private instance instSepPersistent_bug14LoadedCtxPlus :
    SepPersistent bug14LoadedCtxPlus := by
  unfold bug14LoadedCtxPlus; infer_instance

private theorem bug14LoadedCtx_to_plus :
    bug14ReboundLoadedCtx ⊢ bug14LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug14_xfer_ok

private theorem lift {P : SepProp} (h : bug14LoadedCtxPlus ⊢ P) :
    bug14LoadedCtx ⊢ P :=
  bug14LoadedCtx_eq ▸ Entails.trans bug14LoadedCtx_to_plus h

theorem bug14_nonProtocol_loaded_ok :
    bug14LoadedCtx ⊢
      CliNonProtocolLoaded bug14Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  lift (by prove_cli_nonProtocol_loaded bug14FullPlacement)

theorem bug14_protocolCodecsCore_ok : bug14LoadedCtx ⊢ ProtocolCodecsCoreCtx bug14Pl :=
  lift (by extract_loaded_ctx)

theorem bug14_protocolSession_ok : bug14LoadedCtx ⊢ ProtocolSessionCtx bug14Pl :=
  lift (by extract_loaded_ctx)

theorem bug14_pqxdhCanon_ok : bug14LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug14Pl :=
  lift (by extract_loaded_ctx)

theorem bug14_edwardsTorsionFree_ok : bug14LoadedCtx ⊢ EdwardsTorsionFreeCtx bug14Pl :=
  lift (by extract_loaded_ctx)

theorem bug14_cliStoresDirPut_ok : bug14LoadedCtx ⊢ CliStoresDirPutCtx bug14Pl :=
  lift (by extract_loaded_ctx)

theorem bug14_protocolCodecs_ok : bug14LoadedCtx ⊢ ProtocolCodecsCtx bug14Pl :=
  lift (by extract_loaded_ctx)

theorem bug14_protocolRatchetPqxdh_ok : bug14LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug14Pl :=
  lift (by extract_loaded_ctx)

theorem bug14_setSessionState_ok : bug14LoadedCtx ⊢ ProtocolSetSessionStateCtx bug14Pl :=
  lift (by extract_loaded_ctx)

theorem bug14_sessionSerialize_ok : bug14LoadedCtx ⊢ ProtocolSessionSerializeCtx bug14Pl :=
  lift (by extract_loaded_ctx)

theorem bug14_findRecvChain_ok : bug14LoadedCtx ⊢ ProtocolFindRecvChainCtx bug14Pl :=
  lift <| Entails.trans
    (by extract_loaded_ctx : bug14LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug14Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

theorem bug14_ratchetPanicLoc_ok : bug14LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug14Pl :=
  lift (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug14_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug14Pl bug14LoadedCtx := by
  prove_protocol_core_sub_ctxs bug14LoadedCtx_eq bug14LoadedCtx_to_plus

theorem bug14_tryDecrypt_loaded_ok : bug14LoadedCtx ⊢ TryDecryptLoadedCtx bug14Pl :=
  lift (by extract_loaded_ctx)

theorem bug14_outerAtom_loaded_ok : bug14LoadedCtx ⊢ CodeAtomLoaded bug14OuterAtom bug14Pl :=
  bug14LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug14_mdpAtom_loaded_ok : bug14LoadedCtx ⊢ CodeAtomLoaded bug14MdpAtom bug14Pl :=
  bug14LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug14_dropPpiAtom_loaded_ok : bug14LoadedCtx ⊢ CodeAtomLoaded bug14DropPpiAtom bug14Pl :=
  bug14LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug14_dropSpeAtom_loaded_ok : bug14LoadedCtx ⊢ CodeAtomLoaded bug14DropSpeAtom bug14Pl :=
  bug14LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug14_dropSpeJtAtom_loaded_ok :
    bug14LoadedCtx ⊢ RODataAtomLoaded bug14DropSpeJtAtom bug14Pl :=
  bug14LoadedCtx_eq ▸ roData_xfer handshakeDropGlueSpeJtAtom

theorem bug14_cst16Off20Atom_loaded_ok :
    bug14LoadedCtx ⊢ RODataAtomLoaded bug14Cst16Off20Atom bug14Pl :=
  bug14LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug14_cst16Off30Atom_loaded_ok :
    bug14LoadedCtx ⊢ RODataAtomLoaded bug14Cst16Off30Atom bug14Pl :=
  bug14LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug14_lanon88Atom_loaded_ok :
    bug14LoadedCtx ⊢ RODataAtomLoaded bug14Lanon88Atom bug14Pl :=
  bug14LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug14_chainClone_loaded_ok : bug14LoadedCtx ⊢ CodeAtomLoaded bug14ChainCloneAtom bug14Pl :=
  bug14LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug14_dropSs_loaded_ok : bug14LoadedCtx ⊢ CodeAtomLoaded cleanHsDropSsAtom bug14Pl :=
  bug14LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug14_dropChain_loaded_ok :
    bug14LoadedCtx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom bug14Pl :=
  bug14LoadedCtx_eq ▸ (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.PrekeyReject.Bug14Carve

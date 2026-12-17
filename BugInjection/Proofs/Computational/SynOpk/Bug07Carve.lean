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
public import BugInjection.Proofs.Computational.SynOpk.Bug07Atoms
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `SynOpk.Bug07Carve` (`synthetic-skip-opk-kpk-removal`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` via `Common.CarveKit`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug07Carve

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
open BugInjection.Proofs.Computational.Common.CarveKit (aliasByUnits roData_xfer)
open BugInjection.Proofs.Computational.SynOpk.Bug07Atoms (
  bug07Cst16Off40Atom bug07DropPpiAtom bug07DropSpeAtom bug07DropSpeJtAtom
  bug07Lanon20Atom bug07MdpAtom bug07OuterAtom bug07TryDecRecAtom
)

abbrev bug07ChainCloneAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev cleanHsDropSsAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

@[expose] def bug07AliasCanonId (id : AtomId) : Option AtomId :=
  aliasByUnits
    [
      ("libsignal_cli_handshake",
        [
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
            rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
            cst16_offc0Atom, cst16_offd0Atom, cst16_offe0Atom, cst8_off0Atom,
            cst8_off8Atom, cst8_off10Atom, cst8_off18Atom, cst8_off20Atom,
            cst8_off28Atom, cst8_off30Atom, cst8_off38Atom, cst8_off40Atom,
            cst8_off50Atom, cst8_off60Atom, cst8_off68Atom, str1_1_off226Atom,
            rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
            rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
            lanon_f338034f43cf1bed19add95adef97012_4Atom,
            lanon_f338034f43cf1bed19add95adef97012_8Atom
          ]),
      ("libsignal_cli_ratchet",
        [
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off20Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off20Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off28Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off28Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off38Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off38Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off40Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off40Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off48Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off50Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off50Atom.id),
            (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off58Atom.id,
             CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off58Atom.id)
          ] ++
          alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
            rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
            rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
          ])
    ]
    id

declare_mutant_carve bug07 bug07AliasCanonId 0x241ad0#64

declare_xfer_bundle bug07Xfer bug07_xfer_ok bug07ReboundLoadedCtx bug07Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
    rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom,
    rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
    rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  ]
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    (libsignal_cli_handshake_cst16_off20Atom, cst16_off20Atom),
    (libsignal_cli_handshake_cst16_off40Atom, cst16_off40Atom)
  ]
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    cst8_off10Atom, cst8_off68Atom
  ]

private def bug07LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug07Pl bug07ReboundLoadedCtx ∗ bug07Xfer

private instance instSepPersistent_bug07LoadedCtxPlus :
    SepPersistent bug07LoadedCtxPlus := by
  unfold bug07LoadedCtxPlus; infer_instance

private theorem bug07LoadedCtx_to_plus :
    bug07ReboundLoadedCtx ⊢ bug07LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug07_xfer_ok

private theorem lift {P : SepProp} (h : bug07LoadedCtxPlus ⊢ P) :
    bug07LoadedCtx ⊢ P :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus h

theorem bug07_nonProtocol_loaded_ok :
    bug07LoadedCtx ⊢
      CliNonProtocolLoaded bug07Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  lift (by prove_cli_nonProtocol_loaded bug07FullPlacement)

theorem bug07_protocolCodecsCore_ok : bug07LoadedCtx ⊢ ProtocolCodecsCoreCtx bug07Pl :=
  lift (by extract_loaded_ctx)

theorem bug07_protocolSession_ok : bug07LoadedCtx ⊢ ProtocolSessionCtx bug07Pl :=
  lift (by extract_loaded_ctx)

theorem bug07_pqxdhCanon_ok : bug07LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug07Pl :=
  lift (by extract_loaded_ctx)

theorem bug07_edwardsTorsionFree_ok : bug07LoadedCtx ⊢ EdwardsTorsionFreeCtx bug07Pl :=
  lift (by extract_loaded_ctx)

theorem bug07_cliStoresDirPut_ok : bug07LoadedCtx ⊢ CliStoresDirPutCtx bug07Pl :=
  lift (by extract_loaded_ctx)

theorem bug07_protocolCodecs_ok : bug07LoadedCtx ⊢ ProtocolCodecsCtx bug07Pl :=
  lift (by extract_loaded_ctx)

theorem bug07_protocolRatchetPqxdh_ok : bug07LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug07Pl :=
  lift (by extract_loaded_ctx)

theorem bug07_setSessionState_ok : bug07LoadedCtx ⊢ ProtocolSetSessionStateCtx bug07Pl :=
  lift (by extract_loaded_ctx)

theorem bug07_sessionSerialize_ok : bug07LoadedCtx ⊢ ProtocolSessionSerializeCtx bug07Pl :=
  lift (by extract_loaded_ctx)

theorem bug07_findRecvChain_ok : bug07LoadedCtx ⊢ ProtocolFindRecvChainCtx bug07Pl :=
  lift <| Entails.trans
    (by extract_loaded_ctx : bug07LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug07Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

theorem bug07_ratchetPanicLoc_ok : bug07LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug07Pl :=
  lift (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug07_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug07Pl bug07LoadedCtx := by
  prove_protocol_core_sub_ctxs bug07LoadedCtx_eq bug07LoadedCtx_to_plus

theorem bug07_tryDecrypt_loaded_ok : bug07LoadedCtx ⊢ TryDecryptLoadedCtx bug07Pl :=
  lift (by extract_loaded_ctx)

theorem bug07_outerAtom_loaded_ok : bug07LoadedCtx ⊢ CodeAtomLoaded bug07OuterAtom bug07Pl :=
  bug07LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug07_mdpAtom_loaded_ok : bug07LoadedCtx ⊢ CodeAtomLoaded bug07MdpAtom bug07Pl :=
  bug07LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug07_dropPpiAtom_loaded_ok : bug07LoadedCtx ⊢ CodeAtomLoaded bug07DropPpiAtom bug07Pl :=
  bug07LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug07_tryDecRecAtom_loaded_ok :
    bug07LoadedCtx ⊢ CodeAtomLoaded bug07TryDecRecAtom bug07Pl :=
  bug07LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug07_dropSpeAtom_loaded_ok : bug07LoadedCtx ⊢ CodeAtomLoaded bug07DropSpeAtom bug07Pl :=
  bug07LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug07_dropSpeJtAtom_loaded_ok :
    bug07LoadedCtx ⊢ RODataAtomLoaded bug07DropSpeJtAtom bug07Pl :=
  bug07LoadedCtx_eq ▸ roData_xfer handshakeDropGlueSpeJtAtom

theorem bug07_lanon20Atom_loaded_ok :
    bug07LoadedCtx ⊢ RODataAtomLoaded bug07Lanon20Atom bug07Pl :=
  bug07LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug07_cst16Off40Atom_loaded_ok :
    bug07LoadedCtx ⊢ RODataAtomLoaded bug07Cst16Off40Atom bug07Pl :=
  bug07LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug07_chainClone_loaded_ok : bug07LoadedCtx ⊢ CodeAtomLoaded bug07ChainCloneAtom bug07Pl :=
  bug07LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug07_dropSs_loaded_ok : bug07LoadedCtx ⊢ CodeAtomLoaded cleanHsDropSsAtom bug07Pl :=
  bug07LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug07_dropChain_loaded_ok :
    bug07LoadedCtx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom bug07Pl :=
  bug07LoadedCtx_eq ▸ (by extract_loaded_ctx)

end BugInjection.Proofs.Computational.SynOpk.Bug07Carve

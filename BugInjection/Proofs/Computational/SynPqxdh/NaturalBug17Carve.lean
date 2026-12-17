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
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Natural/Bug17` (`SynPqxdh.NaturalBug17Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`natural-17-spqr-initial-min-version-v0-downgrade`)
via `Common.CarveKit`, aliasing the 5 `Runtime → RustStd`, 7 `Cli → MutantAtoms`, and 6
`Protocol → MutantAtoms` atoms into `natBug17Pl`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails ptsTo)
open AtomSep.ObjLink (AtomId CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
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
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolMkgGenCtx ProtocolPqxdhAcceptCtx ProtocolRootKeyCreateChainCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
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
open BugInjection.Proofs.Computational.Common.CarveKit (
  aliasByUnits codeAtom_xfer roData_xfer
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob (natBug17Cst470Bytes)

@[expose] def natBug17AliasCanonId (id : AtomId) : Option AtomId :=
  aliasByUnits
    [ ("libsignal_cli_handshake",
        alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
          [ cst8_off48Atom, lanon_f338034f43cf1bed19add95adef97012_64Atom,
            str1_1_off3d5Atom, str1_1_off43eAtom,
            rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom,
            rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom,
            rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom ]),
      ("libsignal_protocol",
        alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
          [ cst16_off470Atom, cst16_off480Atom, cst16_off490Atom, cst16_off4a0Atom,
            str1_1_off62aAtom,
            rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom ]) ]
    id

declare_mutant_carve natBug17 natBug17AliasCanonId 0x241ad0#64

private def natBug17LoadedCtxPlus : SepProp :=
  MutantLoadedPlus natBug17Pl natBug17ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off48Atom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off3d5Atom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off43eAtom natBug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4a0Atom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off62aAtom natBug17Pl

private instance instSepPersistentNatBug17LoadedCtxPlus :
    SepPersistent natBug17LoadedCtxPlus := by
  unfold natBug17LoadedCtxPlus; infer_instance

private theorem natBug17LoadedCtx_to_plus : natBug17ReboundLoadedCtx ⊢ natBug17LoadedCtxPlus := by
  unfold natBug17LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off43eAtom)
    (dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom)
    (dup_entails (roData_xfer CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom)
      (roData_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom))))))))

theorem natBug17_cliHrm_loaded_ok : natBug17LoadedCtx ⊢ CliHrmLoadedCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_cliTryDecrypt_loaded_ok : natBug17LoadedCtx ⊢ CliTryDecryptCodeCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_nonProtocol_loaded_ok :
    natBug17LoadedCtx ⊢ CliNonProtocolLoaded natBug17Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [natBug17LoadedCtx_eq]
  refine Entails.trans natBug17LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded natBug17FullPlacement

theorem natBug17_cliStoresDirPut_ok : natBug17LoadedCtx ⊢ CliStoresDirPutCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_protocolCodecsCore_ok : natBug17LoadedCtx ⊢ ProtocolCodecsCoreCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_protocolSession_ok : natBug17LoadedCtx ⊢ ProtocolSessionCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_pqxdhCanon_ok : natBug17LoadedCtx ⊢ ProtocolPqxdhCanonCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_edwardsTorsionFree_ok : natBug17LoadedCtx ⊢ EdwardsTorsionFreeCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs natBug17Pl natBug17LoadedCtx := by
  prove_protocol_core_sub_ctxs natBug17LoadedCtx_eq natBug17LoadedCtx_to_plus

theorem natBug17_codecs_ok : natBug17LoadedCtx ⊢ ProtocolCodecsCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_derive_ok : natBug17LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_pqxdhAccept_ok : natBug17LoadedCtx ⊢ ProtocolPqxdhAcceptCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_rootKeyCreateChain_ok :
    natBug17LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_findRecvChain_ok : natBug17LoadedCtx ⊢ ProtocolFindRecvChainCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : natBug17LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx natBug17Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem natBug17_ratchetPanicLoc_ok : natBug17LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem natBug17_consumeMk_ok : natBug17LoadedCtx ⊢ ProtocolConsumeMkCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_setSessionState_ok : natBug17LoadedCtx ⊢ ProtocolSetSessionStateCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_sessionSerialize_ok :
    natBug17LoadedCtx ⊢ ProtocolSessionSerializeCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_ckMsgKeys_ok : natBug17LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_mkgGen_ok : natBug17LoadedCtx ⊢ ProtocolMkgGenCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_ckNext_ok : natBug17LoadedCtx ⊢ ProtocolChainKeyNextCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_initBobCode_loaded_ok :
    natBug17LoadedCtx ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
        natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem natBug17_ro470_loaded_ok :
    natBug17LoadedCtx ⊢
      ptsTo (natBug17Pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off470AtomId)
        .discarded natBug17Cst470Bytes := by
  rw [natBug17LoadedCtx_eq]
  have hro : natBug17ReboundLoadedCtx ⊢
      RODataAtomLoaded CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom natBug17Pl := by
    extract_loaded_ctx
  have hpts := Entails.trans hro
    (roDataAtomLoaded_noRelocs (atom := CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom)
      (by decide) (by decide))
  have haddr : natBug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom.id =
      natBug17Pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off470AtomId := by decide
  have hbs : CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom.bytes =
      natBug17Cst470Bytes := by decide
  rwa [haddr, hbs] at hpts

theorem natBug17_ro490_loaded_ok :
    natBug17LoadedCtx ⊢
      ptsTo (natBug17Pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off490AtomId)
        .discarded LibsignalBinary.Generated.Protocol.cst16_off490Atom.bytes := by
  rw [natBug17LoadedCtx_eq]
  refine Entails.trans natBug17LoadedCtx_to_plus ?_
  have hro : natBug17LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom natBug17Pl := by
    extract_loaded_ctx
  exact Entails.trans hro
    (roDataAtomLoaded_noRelocs (atom := LibsignalBinary.Generated.Protocol.cst16_off490Atom)
      (by decide) (by decide))

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17Carve

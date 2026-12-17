/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant -- proof-setup: allow-public-import
public meta import GeneratedLean.BugInjectionMutant -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit
public import BugInjection.Proofs.Computational.NatTail.Bug21TryDecryptSubAtoms
public import BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt1
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement

/-!
# Static ELF64 Carving & Placement Projection for `Natural/Bug21` (`NatTail.Bug21Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` for
`natural-21-receiver-chain-eviction-pop-newest` via `Common.CarveKit` and projects
all clean `Cli`/`Protocol` loaded contexts plus `Bug21TryDecryptCtx`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug21Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullLoadedCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx CliRatchetDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.RatchetDefs (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliCoreLoaded)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx)
open VerifiedLibraries.MuslRust (blockAppSigsCodeCtx)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails cliAllLoaded_of_parts cliParseLoaded_of_primary
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  aliasByUnits codeAtom_xfer roData_xfer cliNonProtocolLoaded_of_parts spqrExtRoCtx_of_primary
)
open BugInjection.Proofs.Computational.NatTail.Bug21TryDecryptSubAtoms (bug21TryDecryptAtom)
open BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt1 (
  Bug21TryDecryptPlacement Bug21TryDecryptCtx
)

#guard CryptoVerification.BugInjection.mutant == "natural-21-receiver-chain-eviction-pop-newest"

@[expose] def bug21AliasCanonId (id : AtomId) : Option AtomId :=
  aliasByUnits
    [ ("libsignal_cli_handshake",
        (alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
          [ rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom,
            rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
            rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom ]) ++
        [ (LibsignalBinary.Generated.Cli.str1_1_off89Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.str1_1_off54Atom.id),
          (LibsignalBinary.Generated.Cli.str1_1_off2faAtom.id,
           CryptoVerification.BugInjection.MutantAtoms.str1_1_off2c5Atom.id),
          (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0Atom.id,
           LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50Atom.id),
          (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10Atom.id,
           LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70Atom.id) ]),
      ("libsignal_cli_ratchet",
        (alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
          [ rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
            rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom,
            rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom ]) ++
        [ (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id,
           CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id),
          (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_35Atom.id),
          (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40Atom.id),
          (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id),
          (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_44Atom.id),
          (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_94Atom.id),
          (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id),
          (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_97Atom.id),
          (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id),
          (LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125Atom.id),
          (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off70Atom.id,
           LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50Atom.id),
          (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off80Atom.id,
           LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70Atom.id),
          (LibsignalBinary.Generated.Cli.str1_1_off24fAtom.id,
           CryptoVerification.BugInjection.MutantAtoms.str1_1_off54Atom.id),
          (LibsignalBinary.Generated.Cli.str1_1_off5a8Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.str1_1_off2c5Atom.id) ]) ]
    id

declare_mutant_carve bug21 bug21AliasCanonId 0x241aa0#64

/-- Concrete `Bug21TryDecryptPlacement` proof for `bug21Pl`. -/
theorem bug21TdPlacement : Bug21TryDecryptPlacement bug21Pl where
  hrm := bug21FullPlacement.cliAll.hrm
  drop_chain_eq := by decide
  fmt_write_vt_eq := by decide

/-- Placement equality binding `tryDecryptWithStateAtom` to `bug21TryDecryptAtom`. -/
theorem bug21_td_atom_eq :
    bug21Pl.atomAddr tryDecryptWithStateAtom.id = bug21Pl.atomAddr bug21TryDecryptAtom.id := by
  decide

declare_xfer_bundle bug21ExtraXfers bug21ExtraXfers_ok bug21ReboundLoadedCtx bug21Pl where
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ (str1_1_off89Atom, str1_1_off54Atom), (str1_1_off2faAtom, str1_1_off2c5Atom) ]
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
      rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
      rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom ]
  code_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ (libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
       libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom) ]

private def bug21LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug21Pl bug21ReboundLoadedCtx ∗ bug21ExtraXfers

private instance instSepPersistentBug21LoadedCtxPlus :
    SepPersistent bug21LoadedCtxPlus := by
  unfold bug21LoadedCtxPlus; infer_instance

private theorem bug21LoadedCtx_to_plus :
    bug21ReboundLoadedCtx ⊢ bug21LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug21ExtraXfers_ok

theorem bug21_nonProtocol_loaded_ok :
    bug21LoadedCtx ⊢
      CliNonProtocolLoaded bug21Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug21LoadedCtx_eq]
  refine Entails.trans bug21LoadedCtx_to_plus ?_
  exact cliNonProtocolLoaded_of_parts
    (by dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
          CliLoadedCtx, CryptoLoadedCtx]
        extract_loaded_ctx)
    (by extract_loaded_ctx) (by extract_loaded_ctx)
    (protocolExtRoCtx_of_siblings bug21FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx))
    (by extract_loaded_ctx) (spqrExtRoCtx_of_primary (by extract_loaded_ctx))
    (by extract_loaded_ctx)
    (cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx)
      (cliParseLoaded_of_primary (by extract_loaded_ctx)
        (roData_xfer LibsignalBinary.Generated.Cli.cst16_off20Atom))
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx))
    (by extract_loaded_ctx)

theorem bug21_protocolFull_loaded_ok :
    bug21LoadedCtx ⊢ ProtocolFullLoadedCtx bug21Pl :=
  bug21LoadedCtx_eq ▸ Entails.trans bug21LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug21_edwardsTorsionFree_ok :
    bug21LoadedCtx ⊢ EdwardsTorsionFreeCtx bug21Pl :=
  bug21LoadedCtx_eq ▸ Entails.trans bug21LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug21_cliStoresDirPut_ok :
    bug21LoadedCtx ⊢ CliStoresDirPutCtx bug21Pl :=
  bug21LoadedCtx_eq ▸ Entails.trans bug21LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug21_ratchetPanicLoc_loaded_ok :
    bug21LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug21Pl :=
  bug21LoadedCtx_eq ▸ Entails.trans bug21LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

theorem bug21_td_ctx_ok : bug21LoadedCtx ⊢ Bug21TryDecryptCtx bug21Pl :=
  bug21LoadedCtx_eq ▸ Entails.trans bug21LoadedCtx_to_plus
    (by dsimp only [Bug21TryDecryptCtx, CliRatchetDecryptLoadedCtx, CliMainCoreLoadedCtx]
        extract_loaded_ctx)

end BugInjection.Proofs.Computational.NatTail.Bug21Carve

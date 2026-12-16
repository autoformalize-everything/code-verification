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
public import BugInjection.Proofs.Computational.Common.CarveKit
public import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms
import BugInjection.Proofs.Computational.NatTail.InitiateHelpers

/-!
# Static ELF64 Carving & Placement Projection for `Natural/Bug35` (`NatTail.Bug35Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` for
`natural-35-prekey-existing-session-skips-trust-check` via `Common.CarveKit`
and projects all clean `Cli`/`Protocol` loaded contexts plus `Bug35DecPrekeyCtx`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug35Carve

open Arm64
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (AtomId CodeAtomLoaded)
open CryptoVerification.BugInjection (
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (ProtocolFullLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (aliasUnit)
open BugInjection.Proofs.Computational.NatTail.InitiateHelpers (
  storesTraitVtablesLoaded_of_ctx
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1 (
  Bug35DecPrekeyPlacement Bug35DecPrekeyCtx
)

#guard CryptoVerification.BugInjection.mutant == "natural-35-prekey-existing-session-skips-trust-check"

@[expose] def bug35AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_cli_handshake"
    ((alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
      [ rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom,
        cst16_offc0Atom, cst16_offd0Atom, cst16_offe0Atom,
        cst8_off8Atom, cst8_off10Atom, cst8_off18Atom, cst8_off20Atom, cst8_off28Atom,
        cst8_off30Atom, cst8_off38Atom, cst8_off50Atom, cst8_off60Atom, cst8_off68Atom,
        str1_1_off226Atom,
        rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
        rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
        rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom,
        rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom ]) ++
     [ (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom.id,
        CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom.id),
       (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off40Atom.id,
        CryptoVerification.BugInjection.MutantAtoms.cst16_off40Atom.id),
       (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50Atom.id,
        LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0Atom.id),
       (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off60Atom.id,
        CryptoVerification.BugInjection.MutantAtoms.cst16_off60Atom.id),
       (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70Atom.id,
        LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10Atom.id),
       (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off80Atom.id,
        CryptoVerification.BugInjection.MutantAtoms.cst16_off80Atom.id) ])
    id

declare_mutant_carve bug35 bug35AliasCanonId 0x241ad0#64

/-- Concrete `Bug35DecPrekeyPlacement` proof for `bug35Pl`. -/
theorem bug35DecPrekeyPlacement : Bug35DecPrekeyPlacement bug35Pl where
  hrm := bug35FullPlacement.cliAll.hrm
  sym_decrypt_prekey := by decide
  atom_try_decrypt := by decide
  atom_chain_clone := by decide
  atom_drop_ss := by decide
  atom_waker_vt := by decide

declare_xfer_bundle bug35ExtraXfers bug35ExtraXfers_ok bug35ReboundLoadedCtx bug35Pl where
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ (libsignal_cli_handshake_cst16_off20Atom, cst16_off20Atom) ]
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ cst8_off10Atom, cst8_off68Atom ]
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
      rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom,
      rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom ]

private def bug35LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug35Pl bug35ReboundLoadedCtx ∗ bug35ExtraXfers

private instance instSepPersistentBug35LoadedCtxPlus :
    SepPersistent bug35LoadedCtxPlus := by
  unfold bug35LoadedCtxPlus; infer_instance

private theorem bug35LoadedCtx_to_plus :
    bug35ReboundLoadedCtx ⊢ bug35LoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug35ExtraXfers_ok

theorem bug35_nonProtocol_loaded_ok :
    bug35LoadedCtx ⊢
      CliNonProtocolLoaded bug35Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug35LoadedCtx_eq]
  refine Entails.trans bug35LoadedCtx_to_plus ?_
  prove_cli_nonProtocol_loaded bug35FullPlacement

theorem bug35_protocolFull_loaded_ok :
    bug35LoadedCtx ⊢ ProtocolFullLoadedCtx bug35Pl :=
  bug35LoadedCtx_eq ▸ Entails.trans bug35LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug35_edwardsTorsionFree_ok :
    bug35LoadedCtx ⊢ EdwardsTorsionFreeCtx bug35Pl :=
  bug35LoadedCtx_eq ▸ Entails.trans bug35LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug35_cliStoresDirPut_ok :
    bug35LoadedCtx ⊢ CliStoresDirPutCtx bug35Pl :=
  bug35LoadedCtx_eq ▸ Entails.trans bug35LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug35_ratchetPanicLoc_loaded_ok :
    bug35LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug35Pl :=
  bug35LoadedCtx_eq ▸ Entails.trans bug35LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

private theorem bug35_decPrekeyCtx_plus_ok :
    bug35LoadedCtxPlus ⊢ Bug35DecPrekeyCtx bug35Pl := by
  have hstores : bug35LoadedCtxPlus ⊢
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded bug35Pl :=
    storesTraitVtablesLoaded_of_ctx (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
  have hcode : bug35LoadedCtxPlus ⊢
      (CodeAtomLoaded Bug35DecryptPrekeySubAtoms.bug35DecryptPrekeyAtom bug35Pl ∗
       CodeAtomLoaded Bug35DecryptPrekeySubAtoms.bug35MdpClosureAtom bug35Pl ∗
       CodeAtomLoaded Bug35DecryptPrekeySubAtoms.bug35DropProcessPrekeyAtom bug35Pl ∗
       LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1.TryDecryptLoadedCtx bug35Pl ∗
       CodeAtomLoaded LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeChainCloneAtom bug35Pl ∗
       CodeAtomLoaded LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueSessionStructureAtom bug35Pl) := by
    extract_loaded_ctx
  refine Entails.trans (dup_entails hcode hstores) ?_
  unfold Bug35DecPrekeyCtx; sep_perm

theorem bug35_decPrekeyCtx_ok : bug35LoadedCtx ⊢ Bug35DecPrekeyCtx bug35Pl :=
  bug35LoadedCtx_eq ▸ Entails.trans bug35LoadedCtx_to_plus bug35_decPrekeyCtx_plus_ok

end BugInjection.Proofs.Computational.NatTail.Bug35Carve

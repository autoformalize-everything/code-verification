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
public import LibsignalBinary.Proofs.Wire.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Natural/Bug39` (`NatTail.Bug39Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` for
`natural-39-wire-version-checks-low-nibble` via `Common.CarveKit` /
`MutantCarveHelpers` and projects startup, `Wire`, `ProtocolCore`, and mutant
`SignalMessage::try_from` contexts.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug39Carve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout blockAppSigsCodeCtx)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinEmptyConfig mutantCliBinCarveConfig mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WirePlacement WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx decodeVarintSlowSym
)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (signalMessageTryFromSym)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  cliHrmLoadedCtx_to_mainCore cliHrmLoadedCtx_to_fmtHelpers
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliCoreLoaded LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (MutantCliStartupPlacement)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus rebindPlWith cliParseLoaded_of_primary cliAllLoaded_of_parts
)
open BugInjection.Proofs.Computational.Common.CarveKit (aliasUnit roData_xfer)

abbrev bug39SmTryFromAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

abbrev bug39Cst510Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off510Atom

set_option linter.style.nameCheck false in
elab_static_carve bug39Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug39Hdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug39Hdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug39Hdr_slice_tree_0_ok

theorem bug39_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧ img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧ img.phent = 56 ∧ img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug39Hdr_parse_ok

@[expose] def bug39LoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

instance instSepPersistentBug39LoadedCtx : SepPersistent bug39LoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

@[expose] def bug39WritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

theorem bug39_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug39LoadedCtx ∗ bug39WritableInit) :=
  __static_carve_proof% bug39Hdr mutantCliBinCarveConfig
    mutantCliElfBytes bug39Hdr_hdr_eq img inputs s0 (s0.mem) hparse hload

@[expose] def bug39AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_protocol"
    (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
      [ rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom,
        rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom,
        cst16_off4f0Atom, cst16_off500Atom, cst16_off510Atom, cst16_off520Atom,
        cst16_off560Atom, cst16_off580Atom, cst16_off590Atom, cst16_off5a0Atom,
        cst8_offa8Atom, cst8_offc8Atom ])
    id

@[expose] def bug39Pl : LinkPlacement :=
  rebindPlWith bug39AliasCanonId mutantCliBinPl

private def bug39ReboundLoadedCtx : SepProp :=
  rebind_sep_prop% bug39AliasCanonId bug39Pl bug39LoadedCtx

private theorem bug39LoadedCtx_eq : bug39LoadedCtx = bug39ReboundLoadedCtx :=
  rebind_sep_eq% bug39AliasCanonId bug39Pl bug39LoadedCtx

private instance instSepPersistentBug39ReboundLoadedCtx :
    SepPersistent bug39ReboundLoadedCtx :=
  bug39LoadedCtx_eq ▸ instSepPersistentBug39LoadedCtx

private def bug39ReboundWritableInit : SepProp :=
  rebind_sep_prop% bug39AliasCanonId bug39Pl bug39WritableInit

private theorem bug39WritableInit_eq : bug39WritableInit = bug39ReboundWritableInit :=
  rebind_sep_eq% bug39AliasCanonId bug39Pl bug39WritableInit

private theorem bug39_pl_mallocng : VerifiedLibraries.Mallocng.MallocngPlacement bug39Pl := by
  constructor <;> decide

private theorem bug39_pl_cliAll : LibsignalBinary.Proofs.LinkBase.CliAllPlacement bug39Pl := {}

theorem bug39StartupPlacement : MutantCliStartupPlacement bug39Pl 0x241ad0#64 :=
  { mallocng := bug39_pl_mallocng, cliAll := bug39_pl_cliAll }

theorem bug39RuntimePlacement : RuntimePlacement bug39Pl := {}

theorem bug39WirePlacement : WirePlacement bug39Pl := {}

theorem bug39ProtocolCorePlacement : ProtocolPlacementCore bug39Pl := {}

theorem bug39TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

theorem bug39_sym_smTryFrom :
    bug39Pl.symAddr signalMessageTryFromSym = bug39Pl.atomAddr bug39SmTryFromAtom.id := by
  decide

theorem bug39_sym_varintSlow :
    bug39Pl.symAddr decodeVarintSlowSym = bug39Pl.atomAddr decodeVarintSlowAtom.id := by
  decide

theorem bug39_ven_varintSlow : bug39Pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by
  decide

private theorem bug39LoadedCtx_to_plus :
    bug39ReboundLoadedCtx ⊢ MutantLoadedPlus bug39Pl bug39ReboundLoadedCtx := by
  prove_mutant_loaded_plus

theorem bug39_core_loaded_ok :
    bug39LoadedCtx ⊢
      LibsignalCliCoreLoaded bug39Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  bug39LoadedCtx_eq ▸ Entails.trans bug39LoadedCtx_to_plus
    (by dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
          CliLoadedCtx, CryptoLoadedCtx]
        extract_loaded_ctx)

theorem bug39_cliAll_loaded_ok : bug39LoadedCtx ⊢ CliAllLoadedCtx bug39Pl := by
  rw [bug39LoadedCtx_eq]; refine Entails.trans bug39LoadedCtx_to_plus ?_
  have hhrm : MutantLoadedPlus bug39Pl bug39ReboundLoadedCtx ⊢
      LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx bug39Pl := by
    extract_loaded_ctx
  exact cliAllLoaded_of_parts
    (cliHrmLoadedCtx_to_mainCore hhrm) (cliHrmLoadedCtx_to_fmtHelpers hhrm)
    (cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_xfer LibsignalBinary.Generated.Cli.cst16_off20Atom))
    (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
    (by extract_loaded_ctx)

theorem bug39_wire_loaded_ok : bug39LoadedCtx ⊢ WireLoadedCtx bug39Pl :=
  bug39LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug39_protocolCore_loaded_ok : bug39LoadedCtx ⊢ ProtocolCoreCtx bug39Pl :=
  bug39LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug39_varintSlow_loaded_ok :
    bug39LoadedCtx ⊢ CodeAtomLoaded decodeVarintSlowAtom bug39Pl :=
  bug39LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug39_mutantSmTryFrom_loaded_ok :
    bug39LoadedCtx ⊢ CodeAtomLoaded bug39SmTryFromAtom bug39Pl :=
  bug39LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug39_cst16_off510_loaded_ok :
    bug39LoadedCtx ⊢ RODataAtomLoaded bug39Cst510Atom bug39Pl :=
  bug39LoadedCtx_eq ▸ (by extract_loaded_ctx)

theorem bug39_writable_ok : bug39WritableInit ⊢ LibsignalCliStaticWritable bug39Pl := by
  rw [bug39WritableInit_eq]; prove_cli_writable

end BugInjection.Proofs.Computational.NatTail.Bug39Carve

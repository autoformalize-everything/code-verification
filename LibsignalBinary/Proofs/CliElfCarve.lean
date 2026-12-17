/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPlacement -- proof-setup: allow-public-import
public import ProofLib.Process.StaticCarve
public import GeneratedLean.LibsignalCliBinPlacement -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Concrete `cliElfBytes` Static ELF64 Carving & Context Projection (`LibsignalBinary.Proofs.CliElfCarve`)

Carves the `StaticAtomEntry` slices of `CryptoVerification.SignalSession.cliElfBytes`
(`libsignalCliBinPl`, `phdrAddr = 0x200040#64`, `entryAddr = 0x241ad0#64`,
`tdataVaddr = 0x342138#64`, `phnum = 9`, `tlsIdx = 5`) and discharges
`LibsignalCliFullPlacement`, `MuslRustTlsPhdrLayout`, `libsignalCliBin_loaded_ok`, and
`libsignalCliBin_writable_ok` in an isolated `CliElfLib` leaf module (`< 16 GiB` RSS, parallel with
`CliElfSymtab`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace LibsignalBinary.Proofs.CliElfCarve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (
  SepProp SepPersistent Entails memPool pers_dup sepConj_mono ptsTo codeAt
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement ObjDataAtom StaticElfConfig
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  dataAtomRealizesBytes dataAtomRealizesSlice
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  relocSiteAt relocSiteAt_some
  relaxableAdrpAddAt relaxableAdrpAddAt_some
  relaxableGotPairAt relaxableGotPairAt_some
  relaxableTlsIePairAt relaxableTlsIePairAt_some
)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memsetAtom)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom init_cpu_features_constructor_isra_0Atom
)
open CryptoVerification.SignalSession (cliElfBytes)
open LibsignalBinary.Generated (
  libsignalCliBinPl libsignalCliBinPhdrBytes libsignalCliBinPtTlsInitBytes
  libsignalCliBinStaticConfig
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookWritableInit)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreePlacement EdwardsTorsionFreeCtx
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPqxdhCanonPlacement)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullLoadedCtx ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliHandshakeInitCodeCtx CliTryDecryptCodeCtx
  cliHrmLoadedCtx_to_mainCore cliHrmLoadedCtx_to_fmtHelpers
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (ProtocolKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (KeygenCryptoPrimaryCtx)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (CliKeygenLoadedCtx)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  LibsignalCliStaticLoaded MuslRustWritableInit LibsignalCliRustStdWritable
  LibsignalCliStaticWritable
)

/-- Header-only config synthesizing `FastElfDesc`, `libsignalCliBinHdr_parse_ok`, and
`libsignalCliBinHdr_hdr_eq` without `StaticCarve.lean`'s dead `maxRecDepth 100000` interval check. -/
@[expose] def libsignalCliBinEmptyConfig : StaticElfConfig :=
  { libsignalCliBinStaticConfig with
    elfRelPath := some ".GeneratedLean/GeneratedLean/LibsignalCliBinPlacement.bin"
    entries := #[] }

/-- Full `2,330`-entry static carve configuration for `cliElfBytes`. -/
@[expose] def libsignalCliBinCarveConfig : StaticElfConfig :=
  { libsignalCliBinStaticConfig with
    elfRelPath := some ".GeneratedLean/GeneratedLean/LibsignalCliBinPlacement.bin" }

set_option linter.style.nameCheck false in
elab_static_carve libsignalCliBinHdr from CryptoVerification.SignalSession.cliElfBytes using libsignalCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __libsignalCliBinHdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.SignalSession.cliElfBytes
      (__static_carve_slice_tree% 0 libsignalCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __libsignalCliBinHdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.SignalSession.cliElfBytes
      (__static_carve_slice_tree% 0 libsignalCliBinCarveConfig) :=
  checkSliceTree_sound __libsignalCliBinHdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `cliElfBytes` (`0-sorry`). -/
theorem libsignalCliBin_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse cliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  libsignalCliBinHdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `cliElfBytes`. -/
@[expose] def libsignalCliBinLoadedCtx : SepProp :=
  __static_carve_prop% 0 libsignalCliBinCarveConfig

instance instSepPersistentLibsignalCliBinLoadedCtx : SepPersistent libsignalCliBinLoadedCtx :=
  __static_carve_prop% 1 libsignalCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `cliElfBytes`. -/
@[expose] def libsignalCliBinWritableInit : SepProp :=
  __static_carve_prop% 2 libsignalCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `cliElfBytes` (`0-sorry`). -/
theorem libsignalCliBin_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse CryptoVerification.SignalSession.cliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (libsignalCliBinLoadedCtx ∗ libsignalCliBinWritableInit) :=
  __static_carve_proof% libsignalCliBinHdr libsignalCliBinCarveConfig
    CryptoVerification.SignalSession.cliElfBytes libsignalCliBinHdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting overlapping `Runtime` code atoms also claimed by
`VerifiedLibraries.{MuslRust,RustStd}` (whose `Runtime` atom IDs are absent from `libsignalCliBinPl`)
to their byte-identical canonical atoms in `libsignalCliBinPl`. -/
@[expose] def aliasCanonId (id : AtomId) : Option AtomId :=
  if id.unit == "core_cli" then
    if id.idx == LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id.idx then
      some VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.id
    else none
  else if id.unit == "musl_close" then
    if id.idx == LibsignalBinary.Generated.Runtime.closeAtom.id.idx then
      some VerifiedLibraries.MuslRust.closeAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.aio_closeAtom.id.idx then
      some VerifiedLibraries.MuslRust.aio_closeAtom.id
    else none
  else if id.unit == "musl_getenv" then
    if id.idx == LibsignalBinary.Generated.PanicHook.getenvAtom.id.idx then
      some VerifiedLibraries.MuslRust.getenvAtom.id
    else none
  else if id.unit == "core_ph" then
    if id.idx == LibsignalBinary.Generated.PanicHook.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom.id
    else none
  else if id.unit == "std_ph" then
    if id.idx == LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id.idx then
      some VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id
    else none
  else if id.unit == "musl_bcmp" then
    if id.idx == LibsignalBinary.Generated.Runtime.bcmpAtom.id.idx then
      some VerifiedLibraries.MuslRust.bcmpAtom.id
    else none
  else if id.unit == "musl_memcmp" then
    if id.idx == LibsignalBinary.Generated.Runtime.memcmpAtom.id.idx then
      some VerifiedLibraries.MuslRust.memcmpAtom.id
    else none
  else if id.unit == "rt_cb_lse_cas8_acq_rel" then
    if id.idx == LibsignalBinary.Generated.Runtime.aarch64_cas8_acq_relAtom.id.idx then
      some VerifiedLibraries.RustStd.aarch64_cas8_acq_relAtom.id
    else none
  else if id.unit == "rt_cb_lse_ldadd8_rel" then
    if id.idx == LibsignalBinary.Generated.Runtime.aarch64_ldadd8_relAtom.id.idx then
      some VerifiedLibraries.RustStd.aarch64_ldadd8_relAtom.id
    else none
  else if id.unit == "rt_cb_lse_ldadd8_relax" then
    if id.idx == LibsignalBinary.Generated.Runtime.aarch64_ldadd8_relaxAtom.id.idx then
      some VerifiedLibraries.RustStd.aarch64_ldadd8_relaxAtom.id
    else none
  else if id.unit == "ph_cb_lse_ldadd4_rel" then
    if id.idx == LibsignalBinary.Generated.PanicHook.aarch64_ldadd4_relAtom.id.idx then
      some VerifiedLibraries.RustStd.aarch64_ldadd4_relAtom.id
    else none
  else if id.unit == "alloc_cli" then
    if id.idx == LibsignalBinary.Generated.Runtime.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringEBEAtom.id.idx then
      some VerifiedLibraries.RustStd.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringEBEAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id.idx then
      some VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom.id.idx then
      some VerifiedLibraries.RustStd.rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB6Atom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_6Atom.id.idx then
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_6Atom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id.idx then
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_35Atom.id.idx then
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_35Atom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_37Atom.id.idx then
      some VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_37Atom.id
    else none
  else none

/-- Rebind the overlapping `Runtime` code atom IDs in `pl` to their `MuslRust`/`RustStd` canonical
addresses while keeping `symAddr`, `undefWeak`, `gotSlot`, `veneerAt`, and all other `atomAddr`s identical. -/
@[expose] def rebindCliPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match aliasCanonId id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

/-- Concrete `LinkPlacement` for `cliElfBytes` unifying the 5 overlapping `Runtime`/`RustStd` atoms. -/
@[expose] def cliBinPl : LinkPlacement :=
  rebindCliPl libsignalCliBinPl

private def noAliasedTarget : TargetRef → Bool
  | .atom id _ => (aliasCanonId id).isNone
  | .sym _ _ => true

private def noAliasedRelocs (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget r.target

private theorem rebindCliPl_atomAddr_of_isNone (pl : LinkPlacement) (id : AtomId)
    (h : (aliasCanonId id).isNone = true) :
    (rebindCliPl pl).atomAddr id = pl.atomAddr id := by
  unfold rebindCliPl
  cases hc : aliasCanonId id with
  | none => simp [hc]
  | some _ => simp [hc] at h

private theorem rebindCliPl_targetBase_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (h : noAliasedTarget t = true) :
    (rebindCliPl pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindCliPl_atomAddr_of_isNone pl id h]

private theorem rebindCliPl_resolveTarget_of_noAlias (pl : LinkPlacement) (t : TargetRef) (a : Int)
    (h : noAliasedTarget t = true) :
    (rebindCliPl pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindCliPl_targetBase_of_noAlias pl t h]

private theorem rebindCliPl_isUndefWeakTarget (pl : LinkPlacement) (t : TargetRef) :
    (rebindCliPl pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindCliPl {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget r.target = true) :
    singleRelocRealizesWord atomId (rebindCliPl pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindCliPl_resolveTarget_of_noAlias pl r.target r.addend hno,
      rebindCliPl_isUndefWeakTarget]
  rfl

private theorem codeAtomRealizesWords_rebindCliPl (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindCliPl pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindCliPl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindCliPl_resolveTarget_of_noAlias pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindCliPl atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindCliPl_targetBase_of_noAlias pl r1.target hno1,
          codeAtomRealizesWords_rebindCliPl atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindCliPl_targetBase_of_noAlias pl r1.target hno1,
            codeAtomRealizesWords_rebindCliPl atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindCliPl pl)
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id pl
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
            cases hrel : relocSiteAt atom.relocs off with
            | none => rfl
            | some r =>
              obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
              exact singleRelocRealizesWord_rebindCliPl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindCliPl atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindCliPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindCliPl pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindCliPl atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindCliPl_resolveTarget_of_noAlias pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindCliPl atom pl base hno fuel]

private theorem codeAtomLoaded_rebindCliPl (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindCliPl pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindCliPl pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself,
      codeAtomRealizesWords_rebindCliPl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem roDataAtomLoaded_rebindCliPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindCliPl pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindCliPl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindCliPl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem rwDataAtomInit_rebindCliPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindCliPl pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindCliPl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindCliPl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem bssDataAtomInit_rebindCliPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindCliPl pl) := by
  unfold BssDataAtomInit
  simp only [rebindCliPl_atomAddr_of_isNone pl atom.id hself]

private theorem gotSlotFrozen_rebindCliPl (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindCliPl pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindCliPl_targetBase_of_noAlias pl tgt hno]
  rfl

private theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

private meta partial def rebindSepTree (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let pl' := Lean.mkConst ``cliBinPl
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (a', ha) ← rebindSepTree a
    let (b', hb) ← rebindSepTree b
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) a' b',
      Lean.mkAppN (Lean.mkConst ``congr_sepConj) #[a, a', b, b', ha, hb])
  else if e.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``codeAtomLoaded_rebindCliPl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``roDataAtomLoaded_rebindCliPl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkApp3 (Lean.mkConst ``gotSlotFrozen_rebindCliPl) plE tgtE eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``rwDataAtomInit_rebindCliPl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkApp3 (Lean.mkConst ``bssDataAtomInit_rebindCliPl) atomE plE eqTrue)
  else
    return (e, ← Lean.Meta.mkEqRefl e)

local elab "__rebind_sep_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTree body
  return prop

local elab "__rebind_sep_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTree body
  return eqPrf

private def cliBinLoadedCtx : SepProp :=
  __rebind_sep_prop% libsignalCliBinLoadedCtx

private theorem libsignalCliBinLoadedCtx_eq :
    libsignalCliBinLoadedCtx = cliBinLoadedCtx :=
  __rebind_sep_eq% libsignalCliBinLoadedCtx

private instance instSepPersistentCliBinLoadedCtx : SepPersistent cliBinLoadedCtx :=
  libsignalCliBinLoadedCtx_eq ▸ instSepPersistentLibsignalCliBinLoadedCtx

private def cliBinWritableInit : SepProp :=
  __rebind_sep_prop% libsignalCliBinWritableInit

private theorem libsignalCliBinWritableInit_eq :
    libsignalCliBinWritableInit = cliBinWritableInit :=
  __rebind_sep_eq% libsignalCliBinWritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `cliBinPl` (`0-sorry`). -/
theorem libsignalCliBinFullPlacement :
    LibsignalCliFullPlacement cliBinPl 0x241ad0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `libsignalCliBinPhdrBytes` and
`libsignalCliBinPtTlsInitBytes` (`0-sorry`). -/
theorem libsignalCliBinTlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 0x342138#64 5
      libsignalCliBinPhdrBytes libsignalCliBinPtTlsInitBytes :=
  {}

private theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

private def relocPairEquiv (pl : LinkPlacement) (r1 r2 : RelocSite) : Bool :=
  r2.offset == r1.offset &&
  r2.kind == r1.kind &&
  r2.addend == r1.addend &&
  pl.targetBase r2.target == pl.targetBase r1.target &&
  pl.gotSlot r2.target == pl.gotSlot r1.target &&
  pl.isUndefWeakTarget r2.target == pl.isUndefWeakTarget r1.target

private def relocListEquiv (pl : LinkPlacement) : List RelocSite → List RelocSite → Bool
  | [], [] => true
  | r1 :: t1, r2 :: t2 => relocPairEquiv pl r1 r2 && relocListEquiv pl t1 t2
  | _, _ => false

private def relocsTargetEqCompat (rs1 rs2 : List RelocSite) : Bool :=
  let ps := rs1.zip rs2
  ps.all fun p => ps.all fun q => (p.1.target == q.1.target) == (p.2.target == q.2.target)

private theorem relocSiteAt_of_equiv_none (pl : LinkPlacement) :
    ∀ {rs1 rs2 : List RelocSite} {off : Nat},
      relocListEquiv pl rs1 rs2 = true →
      relocSiteAt rs1 off = none →
      relocSiteAt rs2 off = none
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, heq, _ => by simp [relocListEquiv] at heq
  | _ :: _, [], _, heq, _ => by simp [relocListEquiv] at heq
  | r1 :: t1, r2 :: t2, off, heq, hnone => by
    simp only [relocListEquiv, Bool.and_eq_true] at heq
    have hoff : r2.offset = r1.offset := by
      simp only [relocPairEquiv, Bool.and_eq_true, beq_iff_eq] at heq
      exact heq.1.1.1.1.1.1
    simp only [relocSiteAt, List.find?_cons] at hnone ⊢
    rw [hoff]
    cases hc : (r1.offset == off) with
    | true => simp [hc] at hnone
    | false =>
      simp only [hc] at hnone ⊢
      exact relocSiteAt_of_equiv_none pl heq.2 hnone

private theorem relocSiteAt_of_equiv_some (pl : LinkPlacement) :
    ∀ {rs1 rs2 : List RelocSite} {off : Nat} {r1 : RelocSite},
      relocListEquiv pl rs1 rs2 = true →
      relocSiteAt rs1 off = some r1 →
      ∃ r2, relocSiteAt rs2 off = some r2 ∧
        (r1, r2) ∈ rs1.zip rs2 ∧ relocPairEquiv pl r1 r2 = true
  | [], [], _, _, _, hsome => by simp [relocSiteAt] at hsome
  | [], _ :: _, _, _, heq, _ => by simp [relocListEquiv] at heq
  | _ :: _, [], _, _, heq, _ => by simp [relocListEquiv] at heq
  | r1h :: t1, r2h :: t2, off, r1, heq, hsome => by
    simp only [relocListEquiv, Bool.and_eq_true] at heq
    have hoff : r2h.offset = r1h.offset := by
      simp only [relocPairEquiv, Bool.and_eq_true, beq_iff_eq] at heq
      exact heq.1.1.1.1.1.1
    simp only [relocSiteAt, List.find?_cons] at hsome ⊢
    rw [hoff]
    cases hc : (r1h.offset == off) with
    | true =>
      simp only [hc, Option.some.injEq] at hsome ⊢
      subst hsome
      exact ⟨r2h, rfl, List.mem_cons_self, heq.1⟩
    | false =>
      simp only [hc] at hsome ⊢
      obtain ⟨r2, h2, hmem, hp⟩ := relocSiteAt_of_equiv_some pl heq.2 hsome
      exact ⟨r2, h2, List.mem_cons_of_mem _ hmem, hp⟩

private theorem relocPairEquiv_resolve (pl : LinkPlacement) {r1 r2 : RelocSite}
    (hp : relocPairEquiv pl r1 r2 = true) :
    r2.offset = r1.offset ∧ r2.kind = r1.kind ∧ r2.addend = r1.addend ∧
      pl.targetBase r2.target = pl.targetBase r1.target ∧
      pl.gotSlot r2.target = pl.gotSlot r1.target ∧
      pl.isUndefWeakTarget r2.target = pl.isUndefWeakTarget r1.target ∧
      pl.resolveTarget r2.target r2.addend = pl.resolveTarget r1.target r1.addend := by
  simp only [relocPairEquiv, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨hoff, hkind⟩, hadd⟩, htb⟩, hgot⟩, huw⟩
  refine ⟨hoff, hkind, hadd, htb, hgot, huw, ?_⟩
  simp [LinkPlacement.resolveTarget, htb, hadd]

private theorem singleRelocRealizesWord_of_pairEquiv (a1 a2 : CodeAtom) (pl : LinkPlacement)
    (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) {r1 r2 : RelocSite}
    (hven : pl.veneerAt a2.id off = pl.veneerAt a1.id off)
    (hp : relocPairEquiv pl r1 r2 = true) :
    singleRelocRealizesWord a2.id pl pc off w0 wElf r2 =
      singleRelocRealizesWord a1.id pl pc off w0 wElf r1 := by
  obtain ⟨_, hkind, _, _, hgot, huw, hres⟩ := relocPairEquiv_resolve pl hp
  unfold singleRelocRealizesWord
  rw [hres, hkind, huw, hven, hgot]

private theorem codeAtomRealizesWords_congr (a1 a2 : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hbytes : a2.bytes = a1.bytes)
    (hven : ∀ off, pl.veneerAt a2.id off = pl.veneerAt a1.id off)
    (hrel : relocListEquiv pl a1.relocs a2.relocs = true)
    (hcompat : relocsTargetEqCompat a1.relocs a2.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a2 pl base n off atomRest sliceRest =
        codeAtomRealizesWords a1 pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases h1 : relocSiteAt a1.relocs off with
    | none =>
      rw [relocSiteAt_of_equiv_none pl hrel h1]
    | some r1 =>
      obtain ⟨r2, h2, _, hp⟩ := relocSiteAt_of_equiv_some pl hrel h1
      rw [h2]
      exact singleRelocRealizesWord_of_pairEquiv a1 a2 pl _ off _ _ (hven off) hp
  | k' + 2, off, atomRest, sliceRest => by
    have htargetEq : ∀ {r1a r2a r1b r2b},
        (r1a, r2a) ∈ a1.relocs.zip a2.relocs →
        (r1b, r2b) ∈ a1.relocs.zip a2.relocs →
        (r2a.target == r2b.target) = (r1a.target == r1b.target) := by
      intro r1a r2a r1b r2b ha hb
      have h1 := List.all_eq_true.mp hcompat (r1a, r2a) ha
      have h2 := List.all_eq_true.mp h1 (r1b, r2b) hb
      exact (beq_iff_eq.mp h2).symm
    have hadrp_eq :
        (match relaxableAdrpAddAt a1 off with
          | none => relaxableAdrpAddAt a2 off = none
          | some (rd, r1) =>
            ∃ r2, relaxableAdrpAddAt a2 off = some (rd, r2) ∧ relocPairEquiv pl r1 r2 = true) := by
      unfold relaxableAdrpAddAt
      rw [hbytes]
      cases h1 : relocSiteAt a1.relocs off with
      | none =>
        rw [relocSiteAt_of_equiv_none pl hrel h1]
      | some r1a =>
        obtain ⟨r2a, h2a, hma, hpa⟩ := relocSiteAt_of_equiv_some pl hrel h1
        obtain ⟨_, hka, hadda, _, _, _, _⟩ := relocPairEquiv_resolve pl hpa
        rw [h2a]; dsimp only; rw [hka]
        cases hc1 : (r1a.kind != .adrpHi21) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h1b : relocSiteAt a1.relocs (off + 4) with
          | none =>
            rw [relocSiteAt_of_equiv_none pl hrel h1b]
          | some r1b =>
            obtain ⟨r2b, h2b, hmb, hpb⟩ := relocSiteAt_of_equiv_some pl hrel h1b
            obtain ⟨_, hkb, haddb, _, _, _, _⟩ := relocPairEquiv_resolve pl hpb
            rw [h2b]; dsimp only; rw [hkb, hadda, haddb, htargetEq hma hmb]
            by_cases hc2 :
              (r1b.kind == .addLo12 && r1a.target == r1b.target && r1a.addend == r1b.addend &&
                AtomSep.ObjLink.isAdrpWord (Arm64.word32OfBytesLE a1.bytes off) &&
                AtomSep.ObjLink.isAdrpWord (0x90000000#32 ||| (Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32)) &&
                AtomSep.ObjLink.isAddImm64Word (Arm64.word32OfBytesLE a1.bytes (off + 4)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE a1.bytes (off + 4) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE a1.bytes (off + 4) >>> 5) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) != 0x1f#32)) = true
            · simp only [hc2, ↓reduceIte]; exact ⟨r2a, rfl, hpa⟩
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
    have hgot_eq :
        (match relaxableGotPairAt a1 off with
          | none => relaxableGotPairAt a2 off = none
          | some (rd, r1) =>
            ∃ r2, relaxableGotPairAt a2 off = some (rd, r2) ∧ relocPairEquiv pl r1 r2 = true) := by
      unfold relaxableGotPairAt
      rw [hbytes]
      cases h1 : relocSiteAt a1.relocs off with
      | none =>
        rw [relocSiteAt_of_equiv_none pl hrel h1]
      | some r1a =>
        obtain ⟨r2a, h2a, hma, hpa⟩ := relocSiteAt_of_equiv_some pl hrel h1
        obtain ⟨_, hka, hadda, _, _, _, _⟩ := relocPairEquiv_resolve pl hpa
        rw [h2a]; dsimp only; rw [hka, hadda]
        cases hc1 : (r1a.kind != .adrGotPage || r1a.addend != 0) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h1b : relocSiteAt a1.relocs (off + 4) with
          | none =>
            rw [relocSiteAt_of_equiv_none pl hrel h1b]
          | some r1b =>
            obtain ⟨r2b, h2b, hmb, hpb⟩ := relocSiteAt_of_equiv_some pl hrel h1b
            obtain ⟨_, hkb, haddb, _, _, _, _⟩ := relocPairEquiv_resolve pl hpb
            rw [h2b]; dsimp only; rw [hkb, haddb, htargetEq hma hmb]
            by_cases hc2 :
              (r1b.kind == .ld64GotLo12Nc && r1a.target == r1b.target && r1b.addend == 0 &&
                AtomSep.ObjLink.isAdrpWord (Arm64.word32OfBytesLE a1.bytes off) &&
                Arm64.Obj.isLdr64UnsignedWord (Arm64.word32OfBytesLE a1.bytes (off + 4)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE a1.bytes (off + 4) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE a1.bytes (off + 4) >>> 5) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) != 0x1f#32)) = true
            · simp only [hc2, ↓reduceIte]; exact ⟨r2a, rfl, hpa⟩
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
    have htls_eq :
        (match relaxableTlsIePairAt a1 off with
          | none => relaxableTlsIePairAt a2 off = none
          | some (rd, r1) =>
            ∃ r2, relaxableTlsIePairAt a2 off = some (rd, r2) ∧ relocPairEquiv pl r1 r2 = true) := by
      unfold relaxableTlsIePairAt
      rw [hbytes]
      cases h1 : relocSiteAt a1.relocs off with
      | none =>
        rw [relocSiteAt_of_equiv_none pl hrel h1]
      | some r1a =>
        obtain ⟨r2a, h2a, hma, hpa⟩ := relocSiteAt_of_equiv_some pl hrel h1
        obtain ⟨_, hka, hadda, _, _, _, _⟩ := relocPairEquiv_resolve pl hpa
        rw [h2a]; dsimp only; rw [hka, hadda]
        cases hc1 : (r1a.kind != .tlsieAdrGottprelPage21 || r1a.addend != 0) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h1b : relocSiteAt a1.relocs (off + 4) with
          | none =>
            rw [relocSiteAt_of_equiv_none pl hrel h1b]
          | some r1b =>
            obtain ⟨r2b, h2b, hmb, hpb⟩ := relocSiteAt_of_equiv_some pl hrel h1b
            obtain ⟨_, hkb, haddb, _, _, _, _⟩ := relocPairEquiv_resolve pl hpb
            rw [h2b]; dsimp only; rw [hkb, haddb, htargetEq hma hmb]
            by_cases hc2 :
              (r1b.kind == .tlsieLd64GottprelLo12Nc && r1a.target == r1b.target && r1b.addend == 0 &&
                AtomSep.ObjLink.isAdrpWord (Arm64.word32OfBytesLE a1.bytes off) &&
                Arm64.Obj.isLdr64UnsignedWord (Arm64.word32OfBytesLE a1.bytes (off + 4)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE a1.bytes (off + 4) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE a1.bytes (off + 4) >>> 5) &&& 0x1f#32)) &&
                ((Arm64.word32OfBytesLE a1.bytes off &&& 0x1f#32) != 0x1f#32)) = true
            · simp only [hc2, ↓reduceIte]; exact ⟨r2a, rfl, hpa⟩
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
    simp only [codeAtomRealizesWords]
    cases hadrp1 : relaxableAdrpAddAt a1 off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      rw [hadrp1] at hadrp_eq
      obtain ⟨r2, hadrp2, hp⟩ := hadrp_eq
      obtain ⟨_, _, _, _, _, _, hres⟩ := relocPairEquiv_resolve pl hp
      rw [hadrp2]
      simp only [hres,
        codeAtomRealizesWords_congr a1 a2 pl base hbytes hven hrel hcompat k' (off + 8)]
    | none =>
      rw [hadrp1] at hadrp_eq
      rw [hadrp_eq]
      cases hgot1 : relaxableGotPairAt a1 off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        rw [hgot1] at hgot_eq
        obtain ⟨r2, hgot2, hp⟩ := hgot_eq
        obtain ⟨_, _, _, htb, hgot, _, _⟩ := relocPairEquiv_resolve pl hp
        rw [hgot2]
        simp only [htb, hgot,
          codeAtomRealizesWords_congr a1 a2 pl base hbytes hven hrel hcompat k' (off + 8)]
      | none =>
        rw [hgot1] at hgot_eq
        rw [hgot_eq]
        cases htls1 : relaxableTlsIePairAt a1 off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          rw [htls1] at htls_eq
          obtain ⟨r2, htls2, hp⟩ := htls_eq
          obtain ⟨_, _, _, htb, hgot, _, _⟩ := relocPairEquiv_resolve pl hp
          rw [htls2]
          simp only [htb, hgot,
            codeAtomRealizesWords_congr a1 a2 pl base hbytes hven hrel hcompat k' (off + 8)]
        | none =>
          rw [htls1] at htls_eq
          rw [htls_eq]
          dsimp only
          have hword :
              (match relocSiteAt a2.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord a2.id pl (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt a1.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord a1.id pl (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
            cases h1 : relocSiteAt a1.relocs off with
            | none => rw [relocSiteAt_of_equiv_none pl hrel h1]
            | some r1 =>
              obtain ⟨r2, h2, _, hp⟩ := relocSiteAt_of_equiv_some pl hrel h1
              rw [h2]
              exact singleRelocRealizesWord_of_pairEquiv a1 a2 pl _ off _ _ (hven off) hp
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_congr a1 a2 pl base hbytes hven hrel hcompat (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem codeAtom_of_merged (primary : CodeAtom) {secondary : CodeAtom}
    (hprim : cliBinLoadedCtx ⊢ CodeAtomLoaded primary cliBinPl := by extract_loaded_ctx)
    (haddr : cliBinPl.atomAddr secondary.id = cliBinPl.atomAddr primary.id := by decide)
    (hbytes : secondary.bytes = primary.bytes := by decide)
    (halign : secondary.align = primary.align := by decide)
    (hven : ∀ off, cliBinPl.veneerAt secondary.id off = cliBinPl.veneerAt primary.id off := by
      intro _; rfl)
    (hrel : relocListEquiv cliBinPl primary.relocs secondary.relocs = true := by decide)
    (hcompat : relocsTargetEqCompat primary.relocs secondary.relocs = true := by decide)
    (hrelOffs : secondary.relocs.all
        (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ secondary.bytes.length)) = true := by
      decide) :
    cliBinLoadedCtx ⊢ CodeAtomLoaded secondary cliBinPl := by
  refine Entails.trans hprim ?_
  unfold CodeAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : codeAtomRealizesSlice secondary cliBinPl slice = true := by
    unfold codeAtomRealizesSlice at hreal ⊢
    rw [haddr, hbytes, halign]
    dsimp only at hreal ⊢
    rw [codeAtomRealizesWords_congr primary secondary cliBinPl (cliBinPl.atomAddr primary.id)
      hbytes hven hrel hcompat]
    rw [hbytes] at hrelOffs
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨⟨⟨hreal.1.1.1.1.1, hreal.1.1.1.1.2⟩, hreal.1.1.1.2⟩, hreal.1.1.2⟩,
      by simpa using hrelOffs⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜codeAtomRealizesSlice secondary cliBinPl s = true⌝ ∗
      codeAt (cliBinPl.atomAddr secondary.id) s) slice)

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size)
    (hrel : relocListEquiv pl a1.relocs a2.relocs = true) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz]
    split
    · rfl
    · cases h1 : relocSiteAt a1.relocs off with
      | none =>
        rw [relocSiteAt_of_equiv_none pl hrel h1]
        simp only [dataAtomRealizesBytes_congr pl base hsz hrel fuel]
      | some r1 =>
        obtain ⟨r2, h2, _, hp⟩ := relocSiteAt_of_equiv_some pl hrel h1
        obtain ⟨_, hkind, _, _, _, _, hres⟩ := relocPairEquiv_resolve pl hp
        rw [h2]; dsimp only
        rw [hkind, hres]
        cases r1.kind <;> simp only [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

private theorem roData_of_merged {ctx : SepProp} [SepPersistent ctx]
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary cliBinPl := by
      extract_loaded_ctx)
    (haddr : cliBinPl.atomAddr secondary.id =
      cliBinPl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hrel : relocListEquiv cliBinPl primary.relocs secondary.relocs = true := by decide)
    (hal : (cliBinPl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by
      decide) :
    ctx ⊢ RODataAtomLoaded secondary cliBinPl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary cliBinPl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr cliBinPl (cliBinPl.atomAddr primary.id) hsz hrel]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary cliBinPl s = true⌝ ∗
      ptsTo (cliBinPl.atomAddr secondary.id) .discarded s) slice)

private def cliBinLoadedCtxPlus : SepProp :=
  cliBinLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom cliBinPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.bcmpAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.memcmpAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.aarch64_cas8_acq_relAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.aarch64_ldadd8_relAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.aarch64_ldadd8_relaxAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.aarch64_ldadd4_relAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom cliBinPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.closeAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.aio_closeAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.getenvAtom cliBinPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom cliBinPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom cliBinPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom cliBinPl

private instance instSepPersistentCliBinLoadedCtxPlus : SepPersistent cliBinLoadedCtxPlus := by
  unfold cliBinLoadedCtxPlus
  infer_instance

private theorem cliBinLoadedCtx_to_plus :
    cliBinLoadedCtx ⊢ cliBinLoadedCtxPlus := by
  unfold cliBinLoadedCtxPlus
  exact dup_entails Entails.rfl
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom)
    (dup_entails
      (roData_of_merged VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.MuslRust.bcmpAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.MuslRust.memcmpAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.aarch64_cas8_acq_relAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.aarch64_ldadd8_relAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.aarch64_ldadd8_relaxAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.aarch64_ldadd4_relAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom)
    (dup_entails
      (roData_of_merged VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.MuslRust.closeAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.MuslRust.aio_closeAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.MuslRust.getenvAtom)
    (dup_entails
      (codeAtom_of_merged VerifiedLibraries.RustStd.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom)
    (dup_entails
      (roData_of_merged VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom)
      (roData_of_merged VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom))))))))))))))))))))))))

private theorem libsignalCliBin_core_loaded_ok :
    cliBinLoadedCtxPlus ⊢
      LibsignalCliCoreLoaded cliBinPl 0x200040#64 0x342138#64
        libsignalCliBinPhdrBytes libsignalCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem libsignalCliBin_panicHook_loaded_ok :
    cliBinLoadedCtxPlus ⊢ PanicHookLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cryptoFull_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CryptoFullLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_edwardsTorsionFree_loaded_ok :
    cliBinLoadedCtxPlus ⊢ EdwardsTorsionFreeCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_pqxdhCanonPl_ok :
    cliBinLoadedCtxPlus ⊢
      ⌜EdwardsTorsionFreePlacement cliBinPl ∧ ProtocolPqxdhCanonPlacement cliBinPl⌝ :=
  AtomSep.pure_intro ⟨{}, {}⟩

private theorem libsignalCliBin_protocolFull_loaded_ok :
    cliBinLoadedCtxPlus ⊢ ProtocolFullLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_protocolExtRo_loaded_ok :
    cliBinLoadedCtxPlus ⊢ ProtocolExtRoCtx cliBinPl :=
  protocolExtRoCtx_of_siblings libsignalCliBinFullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem libsignalCliBin_spqrFull_loaded_ok :
    cliBinLoadedCtxPlus ⊢ SpqrFullLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_spqrExtRo_loaded_ok :
    cliBinLoadedCtxPlus ⊢ SpqrExtRoCtx cliBinPl := by
  unfold SpqrExtRoCtx
  exact dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst32_off0Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst32_off100Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst16_off170Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst8_off10Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst8_off68Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
      (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)))))))))))))

private theorem libsignalCliBin_wire_loaded_ok :
    cliBinLoadedCtxPlus ⊢ WireLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliHrm_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliHrmLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliHandshakeInit_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliHandshakeInitCodeCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliTryDecrypt_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliTryDecryptCodeCtx cliBinPl := by
  extract_loaded_ctx

private def CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_64Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_65Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_67Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off0Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off20Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst4_offcAtom pl

private theorem libsignalCliBin_cliParsePrimary_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliParsePrimaryCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliParse_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliParseLoadedCtx cliBinPl := by
  refine Entails.trans (dup_entails libsignalCliBin_cliParsePrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom))) ?_
  unfold CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem libsignalCliBin_cliStoresDrop_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliStoresDropLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliStores_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliStoresLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliStoresDirPut_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliStoresDirPutCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliSpqrSend_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliSpqrSendLoadedCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliMisc_loaded_ok :
    cliBinLoadedCtxPlus ⊢
      MuslAllocDepsCtx cliBinPl ∗
      CodeAtomLoaded memsetAtom cliBinPl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom cliBinPl ∗
      MallocngExtCodeCtx cliBinPl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom cliBinPl ∗
      CodeAtomLoaded init_cpu_featuresAtom cliBinPl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_cliAll_loaded_ok :
    cliBinLoadedCtxPlus ⊢ CliAllLoadedCtx cliBinPl := by
  unfold CliAllLoadedCtx
  exact dup_entails (cliHrmLoadedCtx_to_mainCore libsignalCliBin_cliHrm_loaded_ok)
    (dup_entails (cliHrmLoadedCtx_to_fmtHelpers libsignalCliBin_cliHrm_loaded_ok)
    (dup_entails libsignalCliBin_cliParse_loaded_ok
    (dup_entails libsignalCliBin_cliStoresDrop_loaded_ok
    (dup_entails libsignalCliBin_cliStores_loaded_ok
    (dup_entails libsignalCliBin_cliSpqrSend_loaded_ok
      libsignalCliBin_cliMisc_loaded_ok)))))

private def LibsignalCliExtraPrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.str1_1_off271Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.cst16_off90Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off761Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off811Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off5a1Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl

private theorem libsignalCliBin_extraPrimary_loaded_ok :
    cliBinLoadedCtxPlus ⊢ LibsignalCliExtraPrimaryCtx cliBinPl := by
  extract_loaded_ctx

private theorem libsignalCliBin_extra_loaded_ok :
    cliBinLoadedCtxPlus ⊢ LibsignalCliExtraLoaded cliBinPl := by
  refine Entails.trans (dup_entails libsignalCliBin_extraPrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
      (secondary := LibsignalBinary.Generated.Protocol.str1_1_off4dAtom))) ?_
  unfold LibsignalCliExtraPrimaryCtx LibsignalCliExtraLoaded
  sep_perm

private theorem libsignalCliBin_ratchetPanicLoc_loaded_ok :
    cliBinLoadedCtxPlus ⊢ LibsignalBinary.Proofs.LinkBase.LibsignalCliRatchetPanicLocLoaded cliBinPl := by
  dsimp only [LibsignalBinary.Proofs.LinkBase.LibsignalCliRatchetPanicLocLoaded]
  extract_loaded_ctx

private theorem libsignalCliBin_keygenCryptoPrimary_loaded_plus_ok :
    cliBinLoadedCtxPlus ⊢ KeygenCryptoPrimaryCtx cliBinPl := by
  dsimp only [KeygenCryptoPrimaryCtx]
  extract_loaded_ctx

private theorem libsignalCliBin_protocolKeygen_loaded_plus_ok :
    cliBinLoadedCtxPlus ⊢ ProtocolKeygenLoadedCtx cliBinPl := by
  dsimp only [ProtocolKeygenLoadedCtx]
  extract_loaded_ctx

private theorem libsignalCliBin_cliKeygen_loaded_plus_ok :
    cliBinLoadedCtxPlus ⊢ CliKeygenLoadedCtx cliBinPl := by
  dsimp only [CliKeygenLoadedCtx]
  extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticLoaded` from `libsignalCliBinLoadedCtx` (`0-sorry`). -/
theorem libsignalCliBin_loaded_ok :
    libsignalCliBinLoadedCtx ⊢
      LibsignalCliStaticLoaded cliBinPl 0x200040#64 0x342138#64
        libsignalCliBinPhdrBytes libsignalCliBinPtTlsInitBytes := by
  rw [libsignalCliBinLoadedCtx_eq]
  refine Entails.trans cliBinLoadedCtx_to_plus ?_
  unfold LibsignalCliStaticLoaded
  exact dup_entails libsignalCliBin_core_loaded_ok
    (dup_entails libsignalCliBin_panicHook_loaded_ok
      (dup_entails libsignalCliBin_cryptoFull_loaded_ok
        (dup_entails libsignalCliBin_edwardsTorsionFree_loaded_ok
          (dup_entails libsignalCliBin_pqxdhCanonPl_ok
            (dup_entails libsignalCliBin_protocolFull_loaded_ok
              (dup_entails libsignalCliBin_protocolExtRo_loaded_ok
                (dup_entails libsignalCliBin_spqrFull_loaded_ok
                  (dup_entails libsignalCliBin_spqrExtRo_loaded_ok
                    (dup_entails libsignalCliBin_wire_loaded_ok
                      (dup_entails libsignalCliBin_cliAll_loaded_ok
                        (dup_entails libsignalCliBin_cliStoresDirPut_loaded_ok
                          (dup_entails libsignalCliBin_cliHrm_loaded_ok
                            (dup_entails libsignalCliBin_cliHandshakeInit_loaded_ok
                              (dup_entails libsignalCliBin_cliTryDecrypt_loaded_ok
                                (dup_entails libsignalCliBin_extra_loaded_ok
                                  (dup_entails libsignalCliBin_ratchetPanicLoc_loaded_ok
                                    (dup_entails libsignalCliBin_keygenCryptoPrimary_loaded_plus_ok
                                      (dup_entails libsignalCliBin_protocolKeygen_loaded_plus_ok
                                        libsignalCliBin_cliKeygen_loaded_plus_ok))))))))))))))))))

/-- Spatial projection of `KeygenCryptoPrimaryCtx` (`3` CLI crypto code atoms + `SHA512_H0`
`.rodata`) from `libsignalCliBinLoadedCtx` (`0-sorry`). -/
theorem libsignalCliBin_keygenCryptoPrimary_loaded_ok :
    libsignalCliBinLoadedCtx ⊢ KeygenCryptoPrimaryCtx cliBinPl :=
  libsignalCliBinLoadedCtx_eq ▸
    Entails.trans cliBinLoadedCtx_to_plus libsignalCliBin_keygenCryptoPrimary_loaded_plus_ok

/-- Spatial projection of `ProtocolKeygenLoadedCtx` (`7` `ProtocolAtoms`) from
`libsignalCliBinLoadedCtx` (`0-sorry`). -/
theorem libsignalCliBin_protocolKeygen_loaded_ok :
    libsignalCliBinLoadedCtx ⊢ ProtocolKeygenLoadedCtx cliBinPl :=
  libsignalCliBinLoadedCtx_eq ▸
    Entails.trans cliBinLoadedCtx_to_plus libsignalCliBin_protocolKeygen_loaded_plus_ok

/-- Spatial projection of `CliKeygenLoadedCtx` (`8` `CliAtoms`) from
`libsignalCliBinLoadedCtx` (`0-sorry`). -/
theorem libsignalCliBin_cliKeygen_loaded_ok :
    libsignalCliBinLoadedCtx ⊢ CliKeygenLoadedCtx cliBinPl :=
  libsignalCliBinLoadedCtx_eq ▸
    Entails.trans cliBinLoadedCtx_to_plus libsignalCliBin_cliKeygen_loaded_plus_ok

private theorem bssData_eq_of_merged (primary secondary : ObjDataAtom)
    (haddr : cliBinPl.atomAddr secondary.id = cliBinPl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide) :
    BssDataAtomInit secondary cliBinPl = BssDataAtomInit primary cliBinPl := by
  unfold BssDataAtomInit
  rw [haddr, hsz]

/-- Spatial projection of `LibsignalCliStaticWritable` from `libsignalCliBinWritableInit` (`0-sorry`). -/
theorem libsignalCliBin_writable_ok :
    libsignalCliBinWritableInit ⊢ LibsignalCliStaticWritable cliBinPl := by
  rw [libsignalCliBinWritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  rw [bssData_eq_of_merged
    VerifiedLibraries.RustStd.std_fs_env_io_rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom
    LibsignalBinary.Generated.PanicHook.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom]
  extract_writable_init

end LibsignalBinary.Proofs.CliElfCarve

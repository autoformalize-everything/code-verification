/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Process.StaticCarve
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
public meta import Lean
public meta import ProofLib.Logic
public meta import ProofLib.Object.StaticTypes

/-!
# Shared Mutant-ELF Carving, Aliasing & Context Projection Kit (`Common.CarveKit`)

Image-free (zero `GeneratedLean.BugInjectionMutant*` imports) layer built on top of
`Tier1a.MutantCarveHelpers` for all computational disproof `*Carve.lean` modules and inline-carve
carriers:
1. O(1)-unit-guarded alias maps (`aliasUnit`, `aliasByUnits`) and the `alias_same%` elaborator.
2. Auto-discharged fast code / `.rodata` transfers (`codeAtom_xfer`, `roData_xfer`,
   `roData_reloc_xfer`, `rodata_reloc_sym64`, `mutantLoaded_to_plus_fast`).
3. Shared `SpqrExtRoCtx`, `CliNonProtocolLoaded`, `ProtocolCoreSubCtxs`, and `WritableInit`
   projection helpers and tactics (`prove_mutant_loaded_plus`, `prove_cli_nonProtocol_loaded`,
   `prove_cli_nonProtocol_loaded_with_hrm`, `prove_cli_writable`, `prove_protocol_core_sub_ctxs`).
4. `declare_mutant_carve` command macro emitting standard static-carve + rebind + placement +
   TLS + writable boilerplate in one line.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Common.CarveKit

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (
  SepProp SepPersistent Entails memPool ptsToU64
)
open AtomSep.ObjLink (
  AtomId CodeAtom LinkPlacement ObjDataAtom
  CodeAtomLoaded RODataAtomLoaded
  checkRODataRelocs relocSiteAt roDataAtomLoaded_extract_abs64
)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memsetAtom
)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom init_cpu_features_constructor_isra_0Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookWritableInit)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreNoTryFromCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolPrimaryMergedRoCtx ProtocolFmtPrimaryRoCtx
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx cliHrmLoadedCtx_to_mainCore cliHrmLoadedCtx_to_fmtHelpers
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliCoreLoaded LibsignalCliExtraLoaded LibsignalCliFullPlacement
  LibsignalCliStaticWritable MuslRustWritableInit LibsignalCliRustStdWritable
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasCanonId aliasWithExtra rebindPlWith dup_entails
  roData_of_merged_pl roData_of_reloc_match codeAtomRelocsMatchFast
  codeAtomLoaded_transfer_fast CliParsePrimaryCtx cliParseLoaded_of_primary
  LibsignalCliExtraPrimaryCtx cliExtraLoaded_of_primary cliAllLoaded_of_parts
  dataRelocsMatch bssData_eq_of_merged
)

/-! ## 1. O(1)-Unit-Guarded Alias Maps -/

/-- Fast single-unit alias map: handles `Runtime`/`PanicHook → RustStd`/`MuslRust` via `aliasCanonId`
plus `(cleanId, canonId)` pairs belonging to `unit`. -/
@[expose] def aliasUnit (unit : String) (pairs : List (AtomId × AtomId)) (id : AtomId) :
    Option AtomId :=
  if id.unit == unit then
    match pairs.find? (fun p => p.1.unit == id.unit && p.1.idx == id.idx) with
    | some p => some p.2
    | none => aliasCanonId id
  else
    aliasCanonId id

/-- Fast multi-unit alias map grouped by `(unit, pairs)` with `aliasCanonId` fallback. -/
@[expose] def aliasByUnits (groups : List (String × List (AtomId × AtomId))) (id : AtomId) :
    Option AtomId :=
  let fromGroup :=
    match groups.find? (fun g => g.1 == id.unit) with
    | some (_, pairs) =>
      match pairs.find? (fun p => p.1.unit == id.unit && p.1.idx == id.idx) with
      | some p => some p.2
      | none => none
    | none => none
  match fromGroup with
  | some dst => some dst
  | none => aliasCanonId id

/-! ## 2. Auto-Discharged Fast Code & `.rodata` Transfer Helpers -/

/-- Extract a single `.abs64` symbol pointer slot from an `RODataAtomLoaded` vtable atom. -/
theorem rodata_reloc_sym64 (pl : LinkPlacement) (vtAtom : ObjDataAtom)
    (off : Nat) (sym : String)
    (hok : checkRODataRelocs vtAtom = true := by decide)
    (hrel : relocSiteAt vtAtom.relocs off =
      some { offset := off, kind := .abs64, target := .sym sym false, addend := 0 } := by rfl) :
    RODataAtomLoaded vtAtom pl ⊢
      ptsToU64 (pl.atomAddr vtAtom.id + BitVec.ofNat 64 off) .discarded (pl.symAddr sym) := by
  have h := roDataAtomLoaded_extract_abs64 vtAtom pl off (.sym sym false) 0 hok hrel
  simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using h

/-- Transfer `CodeAtomLoaded primary pl` to `secondary` via linear-time `codeAtomRelocsMatchFast`. -/
theorem codeAtom_xfer {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (primary : CodeAtom) {secondary : CodeAtom}
    (hprim : ctx ⊢ CodeAtomLoaded primary pl := by extract_loaded_ctx)
    (hm : codeAtomRelocsMatchFast secondary primary pl = true := by exact Eq.refl true) :
    ctx ⊢ CodeAtomLoaded secondary pl :=
  Entails.trans hprim (codeAtomLoaded_transfer_fast hm)

/-- Transfer zero-reloc `RODataAtomLoaded primary pl` to linker-merged `secondary`. -/
theorem roData_xfer {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary pl := by extract_loaded_ctx)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl)
    (hal : (pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary pl :=
  roData_of_merged_pl pl primary secondary hprim haddr hsz hbs hr1 hr2 hal

/-- Transfer relocated `RODataAtomLoaded primary pl` to `secondary` via `dataRelocsMatch`. -/
theorem roData_reloc_xfer {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary pl := by extract_loaded_ctx)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hrel : dataRelocsMatch primary secondary pl = true := by decide)
    (hal : (pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary pl :=
  roData_of_reloc_match pl primary secondary hprim haddr hsz hbs hrel hal

/-- Fast `O(R)` derivation of `MutantLoadedPlus pl base` from `base`. -/
theorem mutantLoaded_to_plus_fast {pl : LinkPlacement} {base : SepProp} [SepPersistent base]
    (h1 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl)
    (h2 : base ⊢ RODataAtomLoaded
      VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl)
    (h3 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl)
    (h4 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl)
    (h5 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl)
    (h6 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl)
    (h7 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl)
    (h8 : base ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.bcmpAtom pl)
    (h9 : base ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memcmpAtom pl)
    (h10 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (h11 : base ⊢ CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_cas8_acq_relAtom pl)
    (h12 : base ⊢ CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_ldadd8_relAtom pl)
    (h13 : base ⊢ CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_ldadd8_relaxAtom pl)
    (h14 : base ⊢ CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_ldadd4_relAtom pl)
    (h15 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl)
    (h16 : base ⊢ RODataAtomLoaded
      VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl)
    (h17 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl)
    (h18 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl)
    (h19 : base ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.closeAtom pl)
    (h20 : base ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.aio_closeAtom pl)
    (h21 : base ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.getenvAtom pl)
    (h22 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom pl)
    (h23 : base ⊢ RODataAtomLoaded
      VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom pl)
    (h24 : base ⊢ RODataAtomLoaded
      VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom pl)
    (hm1 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom
      VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl = true := by
      exact Eq.refl true)
    (ha2 : pl.atomAddr
      LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id =
      pl.atomAddr
      VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id := by decide)
    (hal2 : (pl.atomAddr
      LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id).toNat %
      LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.align.max 1 = 0 := by
      decide)
    (hm3 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom
      VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl = true := by
      exact Eq.refl true)
    (hm4 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom
      VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl = true := by
      exact Eq.refl true)
    (hm5 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom
      VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl = true := by
      exact Eq.refl true)
    (hm6 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
      VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl = true := by
      exact Eq.refl true)
    (hm7 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom
      VerifiedLibraries.RustStd.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl = true := by
      exact Eq.refl true)
    (hm8 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.bcmpAtom
      VerifiedLibraries.MuslRust.bcmpAtom pl = true := by
      exact Eq.refl true)
    (hm9 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.memcmpAtom
      VerifiedLibraries.MuslRust.memcmpAtom pl = true := by
      exact Eq.refl true)
    (hm10 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom
      VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl = true := by
      exact Eq.refl true)
    (hm11 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.aarch64_cas8_acq_relAtom
      VerifiedLibraries.RustStd.aarch64_cas8_acq_relAtom pl = true := by
      exact Eq.refl true)
    (hm12 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.aarch64_ldadd8_relAtom
      VerifiedLibraries.RustStd.aarch64_ldadd8_relAtom pl = true := by
      exact Eq.refl true)
    (hm13 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.aarch64_ldadd8_relaxAtom
      VerifiedLibraries.RustStd.aarch64_ldadd8_relaxAtom pl = true := by
      exact Eq.refl true)
    (hm14 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.PanicHook.aarch64_ldadd4_relAtom
      VerifiedLibraries.RustStd.aarch64_ldadd4_relAtom pl = true := by
      exact Eq.refl true)
    (hm15 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom
      VerifiedLibraries.RustStd.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl = true := by
      exact Eq.refl true)
    (ha16 : pl.atomAddr
      LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id =
      pl.atomAddr
      VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id := by decide)
    (hrel16 : dataRelocsMatch
      VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom
      LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl = true := by
      decide)
    (hal16 : (pl.atomAddr
      LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.id).toNat %
      LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom.align.max 1 = 0 := by
      decide)
    (hm17 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom
      VerifiedLibraries.RustStd.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl = true := by
      exact Eq.refl true)
    (hm18 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom
      VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl = true := by
      exact Eq.refl true)
    (hm19 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.closeAtom
      VerifiedLibraries.MuslRust.closeAtom pl = true := by
      exact Eq.refl true)
    (hm20 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.Runtime.aio_closeAtom
      VerifiedLibraries.MuslRust.aio_closeAtom pl = true := by
      exact Eq.refl true)
    (hm21 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.PanicHook.getenvAtom
      VerifiedLibraries.MuslRust.getenvAtom pl = true := by
      exact Eq.refl true)
    (hm22 : codeAtomRelocsMatchFast
      LibsignalBinary.Generated.PanicHook.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom
      VerifiedLibraries.RustStd.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom pl = true := by
      exact Eq.refl true)
    (ha23 : pl.atomAddr
      LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id =
      pl.atomAddr
      VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id := by decide)
    (hrel23 : dataRelocsMatch
      VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom
      LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom pl = true := by
      decide)
    (hal23 : (pl.atomAddr
      LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.id).toNat %
      LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom.align.max 1 = 0 := by
      decide)
    (ha24 : pl.atomAddr
      LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom.id =
      pl.atomAddr
      VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom.id := by decide)
    (hrel24 : dataRelocsMatch
      VerifiedLibraries.RustStd.std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom
      LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom pl = true := by
      decide)
    (hal24 : (pl.atomAddr
      LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom.id).toNat %
      LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom.align.max 1 = 0 := by
      decide) :
    base ⊢ MutantLoadedPlus pl base := by
  unfold MutantLoadedPlus
  exact dup_entails Entails.rfl
    (dup_entails (Entails.trans h1 (codeAtomLoaded_transfer_fast hm1))
    (dup_entails (roData_of_merged_pl pl _ _ h2 ha2 (by decide +kernel) (by decide +kernel) rfl rfl hal2)
    (dup_entails (Entails.trans h3 (codeAtomLoaded_transfer_fast hm3))
    (dup_entails (Entails.trans h4 (codeAtomLoaded_transfer_fast hm4))
    (dup_entails (Entails.trans h5 (codeAtomLoaded_transfer_fast hm5))
    (dup_entails (Entails.trans h6 (codeAtomLoaded_transfer_fast hm6))
    (dup_entails (Entails.trans h7 (codeAtomLoaded_transfer_fast hm7))
    (dup_entails (Entails.trans h8 (codeAtomLoaded_transfer_fast hm8))
    (dup_entails (Entails.trans h9 (codeAtomLoaded_transfer_fast hm9))
    (dup_entails (Entails.trans h10 (codeAtomLoaded_transfer_fast hm10))
    (dup_entails (Entails.trans h11 (codeAtomLoaded_transfer_fast hm11))
    (dup_entails (Entails.trans h12 (codeAtomLoaded_transfer_fast hm12))
    (dup_entails (Entails.trans h13 (codeAtomLoaded_transfer_fast hm13))
    (dup_entails (Entails.trans h14 (codeAtomLoaded_transfer_fast hm14))
    (dup_entails (Entails.trans h15 (codeAtomLoaded_transfer_fast hm15))
    (dup_entails (roData_of_reloc_match pl _ _ h16 ha16 (by decide +kernel) (by decide +kernel) hrel16 hal16)
    (dup_entails (Entails.trans h17 (codeAtomLoaded_transfer_fast hm17))
    (dup_entails (Entails.trans h18 (codeAtomLoaded_transfer_fast hm18))
    (dup_entails (Entails.trans h19 (codeAtomLoaded_transfer_fast hm19))
    (dup_entails (Entails.trans h20 (codeAtomLoaded_transfer_fast hm20))
    (dup_entails (Entails.trans h21 (codeAtomLoaded_transfer_fast hm21))
    (dup_entails (Entails.trans h22 (codeAtomLoaded_transfer_fast hm22))
    (dup_entails (roData_of_reloc_match pl _ _ h23 ha23 (by decide +kernel) (by decide +kernel) hrel23 hal23)
      (roData_of_reloc_match pl _ _ h24 ha24 (by decide +kernel) (by decide +kernel) hrel24 hal24))))))))))))))))))))))))

/-! ## 3. Shared Context Bundles & Projection Tactics -/

/-- Six primary sibling `.rodata` atoms covering all 14 cross-unit `SHF_MERGE` atoms of
`SpqrExtRoCtx`. -/
@[expose] def SpqrExtPrimaryRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst32_off0Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst32_off100Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off170Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off68Atom pl

/-- Decidable address/alignment check linking all 14 `SpqrExtRoCtx` atoms to `SpqrExtPrimaryRoCtx`. -/
@[expose] def spqrExtRoAddrsOk (pl : LinkPlacement) : Bool :=
  let chk (sec prim : ObjDataAtom) : Bool :=
    pl.atomAddr sec.id == pl.atomAddr prim.id &&
    (pl.atomAddr sec.id).toNat % sec.align.max 1 == 0
  let h20 := LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom
  chk LibsignalBinary.Generated.Spqr.cst32_off0Atom LibsignalBinary.Generated.Cli.cst32_off0Atom &&
  chk LibsignalBinary.Generated.Spqr.cst32_off40Atom
    LibsignalBinary.Generated.Protocol.cst32_off100Atom &&
  chk LibsignalBinary.Generated.Spqr.cst16_offb0Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off100Atom
    LibsignalBinary.Generated.Protocol.cst16_off170Atom &&
  chk LibsignalBinary.Generated.Spqr.cst8_off0Atom LibsignalBinary.Generated.Cli.cst8_off10Atom &&
  chk LibsignalBinary.Generated.Spqr.cst8_off48Atom LibsignalBinary.Generated.Cli.cst8_off68Atom &&
  chk LibsignalBinary.Generated.Spqr.cst16_off0Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off10Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off20Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off30Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off40Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off50Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off60Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off70Atom h20

/-- Discharge `SpqrExtRoCtx pl` from `SpqrExtPrimaryRoCtx pl` and `spqrExtRoAddrsOk pl = true`. -/
theorem spqrExtRoCtx_of_primary {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hprim : ctx ⊢ SpqrExtPrimaryRoCtx pl)
    (hok : spqrExtRoAddrsOk pl = true := by decide) :
    ctx ⊢ SpqrExtRoCtx pl := by
  have hp1 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Cli.cst32_off0Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  have hp2 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst32_off100Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  have hp3 : ctx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  have hp4 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off170Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  have hp5 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  have hp6 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off68Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  simp only [spqrExtRoAddrsOk, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  unfold SpqrExtRoCtx
  exact dup_entails (roData_of_merged_pl pl _ _ hp1 h1.1 (by decide) (by decide) rfl rfl h1.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp2 h2.1 (by decide) (by decide) rfl rfl h2.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp3 h3.1 (by decide) (by decide) rfl rfl h3.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp4 h4.1 (by decide) (by decide) rfl rfl h4.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp5 h5.1 (by decide) (by decide) rfl rfl h5.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp6 h6.1 (by decide) (by decide) rfl rfl h6.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp3 h7.1 (by decide) (by decide) rfl rfl h7.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp3 h8.1 (by decide) (by decide) rfl rfl h8.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp3 h9.1 (by decide) (by decide) rfl rfl h9.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp3 h10.1 (by decide) (by decide) rfl rfl h10.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp3 h11.1 (by decide) (by decide) rfl rfl h11.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp3 h12.1 (by decide) (by decide) rfl rfl h12.2)
    (dup_entails (roData_of_merged_pl pl _ _ hp3 h13.1 (by decide) (by decide) rfl rfl h13.2)
      (roData_of_merged_pl pl _ _ hp3 h14.1 (by decide) (by decide) rfl rfl h14.2)))))))))))))

/-- The 7 miscellaneous allocator/CPU-feature atoms inside `CliAllLoadedCtx`. -/
@[expose] def CliMiscLoadedCtx (pl : LinkPlacement) : SepProp :=
  MuslAllocDepsCtx pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  MallocngExtCodeCtx pl ∗
  CodeAtomLoaded init_have_lse_atomicsAtom pl ∗
  CodeAtomLoaded init_cpu_featuresAtom pl ∗
  CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl

/-- Assemble `CliAllLoadedCtx pl` from `CliHrmLoadedCtx` and its 5 sibling contexts. -/
theorem cliAllLoadedCtx_of_hrm {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hhrm : ctx ⊢ CliHrmLoadedCtx pl)
    (hparse : ctx ⊢ CliParseLoadedCtx pl)
    (hdrop : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hstores : ctx ⊢ CliStoresLoadedCtx pl)
    (hsend : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hmisc : ctx ⊢ CliMiscLoadedCtx pl) :
    ctx ⊢ CliAllLoadedCtx pl :=
  cliAllLoaded_of_parts (cliHrmLoadedCtx_to_mainCore hhrm) (cliHrmLoadedCtx_to_fmtHelpers hhrm)
    hparse hdrop hstores hsend hmisc

/-- Assemble `CliNonProtocolLoaded` from its 9 component projections. -/
theorem cliNonProtocolLoaded_of_parts {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {phdrVaddr tlsVaddr : BitVec 64} {phdrBytes ptTlsInit : List (BitVec 8)}
    (hcore : ctx ⊢ LibsignalCliCoreLoaded pl phdrVaddr tlsVaddr phdrBytes ptTlsInit)
    (hpanic : ctx ⊢ PanicHookLoadedCtx pl)
    (hcrypto : ctx ⊢ CryptoFullLoadedCtx pl)
    (hprotoRo : ctx ⊢ ProtocolExtRoCtx pl)
    (hspqr : ctx ⊢ SpqrFullLoadedCtx pl)
    (hspqrRo : ctx ⊢ SpqrExtRoCtx pl)
    (hwire : ctx ⊢ WireLoadedCtx pl)
    (hcliAll : ctx ⊢ CliAllLoadedCtx pl)
    (hextra : ctx ⊢ LibsignalCliExtraLoaded pl) :
    ctx ⊢ CliNonProtocolLoaded pl phdrVaddr tlsVaddr phdrBytes ptTlsInit := by
  unfold CliNonProtocolLoaded
  exact dup_entails hcore
    (dup_entails hpanic
      (dup_entails hcrypto
        (dup_entails hprotoRo
          (dup_entails hspqr
            (dup_entails hspqrRo
              (dup_entails hwire
                (dup_entails hcliAll hextra)))))))

/-- Assemble `ProtocolCoreSubCtxs pl ctx` from a rebound-plus context and its 8 component
projections. -/
theorem protocolCoreSubCtxs_of_parts {ctx ctxRebound ctxPlus : SepProp} {pl : LinkPlacement}
    (heq : ctx = ctxRebound)
    (hplus : ctxRebound ⊢ ctxPlus)
    (hcore : ctxPlus ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctxPlus ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctxPlus ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctxPlus ⊢ ProtocolSessionCoreCtx pl)
    (halloc : ctxPlus ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctxPlus ⊢ ProtocolRatchetCoreCtx pl)
    (hextra : ctxPlus ⊢ ProtocolExtraCtx pl)
    (hfmt : ctxPlus ⊢ ProtocolFmtPrimaryRoCtx pl) :
    ProtocolCoreSubCtxs pl ctx :=
  { core := heq ▸ Entails.trans hplus hcore
    crypto := heq ▸ Entails.trans hplus hcrypto
    codecsCore := heq ▸ Entails.trans hplus hcodecs
    session := heq ▸ Entails.trans hplus hsess
    allocDrop := heq ▸ Entails.trans hplus halloc
    ratchetCore := heq ▸ Entails.trans hplus hratchet
    extra := heq ▸ Entails.trans hplus hextra
    fmtPrimary := heq ▸ Entails.trans hplus hfmt }

/-- Discharge `base ⊢ MutantLoadedPlus pl base` via 24 `extract_loaded_ctx` lookups and fast `O(R)`
code transfers. -/
macro "prove_mutant_loaded_plus" : tactic =>
  `(tactic|
    exact mutantLoaded_to_plus_fast
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))

/-- Discharge `ctx ⊢ CliNonProtocolLoaded pl ...` from a loaded context covering all non-protocol
subsystems (`CliMainCoreLoadedCtx` + `CliHrmFmtHelpersCtx`, even when handshake/ratchet atoms are
mutated). -/
macro "prove_cli_nonProtocol_loaded " fullPl:ident : tactic =>
  `(tactic|
    exact cliNonProtocolLoaded_of_parts
      (by dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
            CliLoadedCtx, CryptoLoadedCtx]
          extract_loaded_ctx)
      (by extract_loaded_ctx)
      (by extract_loaded_ctx)
      (protocolExtRoCtx_of_siblings ($fullPl).protocolFull.ext
        (by extract_loaded_ctx)
        (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx))
      (by extract_loaded_ctx)
      (spqrExtRoCtx_of_primary (by extract_loaded_ctx))
      (by extract_loaded_ctx)
      (cliAllLoaded_of_parts
        (by extract_loaded_ctx)
        (by extract_loaded_ctx)
        (cliParseLoaded_of_primary (by extract_loaded_ctx)
          (roData_xfer LibsignalBinary.Generated.Cli.cst16_off20Atom))
        (by extract_loaded_ctx)
        (by extract_loaded_ctx)
        (by extract_loaded_ctx)
        (by extract_loaded_ctx))
      (cliExtraLoaded_of_primary (by extract_loaded_ctx)
        (roData_xfer LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom)))

/-- Discharge `ctx ⊢ CliNonProtocolLoaded pl ...` with explicit `CliHrmLoadedCtx` proof. -/
macro "prove_cli_nonProtocol_loaded_with_hrm " fullPl:ident hhrm:term : tactic =>
  `(tactic|
    exact cliNonProtocolLoaded_of_parts
      (by dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
            CliLoadedCtx, CryptoLoadedCtx]
          extract_loaded_ctx)
      (by extract_loaded_ctx)
      (by extract_loaded_ctx)
      (protocolExtRoCtx_of_siblings ($fullPl).protocolFull.ext
        (by extract_loaded_ctx)
        (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx))
      (by extract_loaded_ctx)
      (spqrExtRoCtx_of_primary (by extract_loaded_ctx))
      (by extract_loaded_ctx)
      (cliAllLoadedCtx_of_hrm
        $hhrm
        (cliParseLoaded_of_primary (by extract_loaded_ctx)
          (roData_xfer LibsignalBinary.Generated.Cli.cst16_off20Atom))
        (by extract_loaded_ctx)
        (by extract_loaded_ctx)
        (by extract_loaded_ctx)
        (by unfold CliMiscLoadedCtx; extract_loaded_ctx))
      (cliExtraLoaded_of_primary (by extract_loaded_ctx)
        (roData_xfer LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom)))

/-- Discharge `reboundWritableInit ⊢ LibsignalCliStaticWritable pl`. -/
macro "prove_cli_writable" : tactic =>
  `(tactic| (
    dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit, LibsignalCliRustStdWritable,
      PanicHookWritableInit, CryptoWritableInit, SpqrWritableInit, CliWritableInit]
    rw [bssData_eq_of_merged
      VerifiedLibraries.RustStd.std_fs_env_io_rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom
      LibsignalBinary.Generated.PanicHook.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom]
    · extract_writable_init
    · decide))

/-- Discharge `ProtocolCoreSubCtxs pl loadedCtx` from `loadedCtx = rebound` and `rebound ⊢ plus`. -/
macro "prove_protocol_core_sub_ctxs " heq:ident hplus:ident : tactic =>
  `(tactic|
    exact protocolCoreSubCtxs_of_parts $heq $hplus
      (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx))

/-- Discharge `ProtocolCoreSubCtxs pl ctx` directly when all 8 sub-contexts sit in `ctx`. -/
macro "prove_protocol_core_sub_ctxs_direct" : tactic =>
  `(tactic|
    exact
      { core := by extract_loaded_ctx
        crypto := by extract_loaded_ctx
        codecsCore := by extract_loaded_ctx
        session := by extract_loaded_ctx
        allocDrop := by extract_loaded_ctx
        ratchetCore := by extract_loaded_ctx
        extra := by extract_loaded_ctx
        fmtPrimary := by extract_loaded_ctx })

end BugInjection.Proofs.Computational.Common.CarveKit
end

/-! ## 4. Same-Name Alias List & Standard Mutant-Carve Command Macros -/

public meta section

namespace BugInjection.Proofs.Computational.Common.CarveKit

open Lean Elab Term Command

/-- Build `List (AtomId × AtomId)` pairing `srcNs.<name>` with `dstNs.<name>` for every `<name>`
in the list. Accepts either `*AtomId` constants or `*Atom` constants (projecting `.id`). -/
syntax (name := aliasSameTerm)
  "alias_same% " ident ppSpace ident ppSpace "[" ident,* "]" : term

@[term_elab aliasSameTerm]
def elabAliasSame : TermElab := fun stx expectedType? => do
  match stx with
  | `(alias_same% $srcNs:ident $dstNs:ident [$ids:ident,*]) =>
    let srcPrefix := srcNs.getId
    let dstPrefix := dstNs.getId
    let mut pairStxs : Array (TSyntax `term) := #[]
    for idStx in ids.getElems do
      let base := idStx.getId
      let srcId := mkIdentFrom idStx (srcPrefix ++ base)
      let dstId := mkIdentFrom idStx (dstPrefix ++ base)
      let sStr := base.toString
      if sStr.endsWith "AtomId" then
        pairStxs := pairStxs.push (← `(($srcId, $dstId)))
      else
        pairStxs := pairStxs.push (← `((($srcId).id, ($dstId).id)))
    let listStx ← `([$pairStxs,*])
    elabTerm listStx expectedType?
  | _ => throwUnsupportedSyntax

/-- Emit the standard static-carve + rebind + placement + TLS + writable declarations for a
mutant ELF under prefix `pfx`. Pass `private` for inline-carve disproof carriers. -/
syntax (name := declareMutantCarveCmd)
  "declare_mutant_carve " ("private ")? ident ppSpace ident ppSpace term : command

@[command_elab declareMutantCarveCmd]
def elabDeclareMutantCarve : CommandElab := fun stx => do
  let (isPriv, pfx, aliasId, entry) ← match stx with
    | `(declare_mutant_carve private $pfx:ident $aliasId:ident $entry:term) =>
      pure (true, pfx, aliasId, entry)
    | `(declare_mutant_carve $pfx:ident $aliasId:ident $entry:term) =>
      pure (false, pfx, aliasId, entry)
    | _ => throwUnsupportedSyntax
  let p := pfx.getId.toString
  let mk (s : String) : Ident := mkIdentFrom pfx (Name.mkSimple s)
  let mkBI (s : String) : Ident :=
    mkIdentFrom pfx (Name.mkStr3 "CryptoVerification" "BugInjection" s)
  let elfBytes := mkBI "mutantCliElfBytes"
  let emptyCfg := mkBI "mutantCliBinEmptyConfig"
  let carveCfg := mkBI "mutantCliBinCarveConfig"
  let binPl := mkBI "mutantCliBinPl"
  let tlsVaddr := mkBI "mutantCliBinTlsVaddr"
  let tlsIdx := mkBI "mutantCliBinTlsIdx"
  let phdrBytes := mkBI "mutantCliBinPhdrBytes"
  let ptTlsInit := mkBI "mutantCliBinPtTlsInitBytes"
  let hdr := mk (p ++ "Hdr")
  let hdrParse := mk (p ++ "Hdr_parse_ok")
  let hdrEq := mk (p ++ "Hdr_hdr_eq")
  let sliceOk := mk ("__" ++ p ++ "Hdr_slice_tree_0_ok")
  let sliceMatch := mk ("__" ++ p ++ "Hdr_slice_tree_0_match")
  let parseOk := mk (p ++ "_parse_ok")
  let loaded := mk (p ++ "LoadedCtx")
  let instLoaded := mk ("instSepPersistent_" ++ p ++ "LoadedCtx")
  let writable := mk (p ++ "WritableInit")
  let carveStatic := mk (p ++ "_carve_static")
  let pl := mk (p ++ "Pl")
  let rebLoaded := mk (p ++ "ReboundLoadedCtx")
  let loadedEq := mk (p ++ "LoadedCtx_eq")
  let instReb := mk ("instSepPersistent_" ++ p ++ "ReboundLoadedCtx")
  let rebWritable := mk (p ++ "ReboundWritableInit")
  let writableEq := mk (p ++ "WritableInit_eq")
  let fullPl := mk (p ++ "FullPlacement")
  let plCrypto := mk ("__" ++ p ++ "_pl_crypto")
  let plProto := mk ("__" ++ p ++ "_pl_proto")
  let plSpqr := mk ("__" ++ p ++ "_pl_spqr")
  let plCli := mk ("__" ++ p ++ "_pl_cli")
  let plKeygen := mk ("__" ++ p ++ "_pl_keygen")
  let tlsLayout := mk (p ++ "TlsLayout")
  let writableOk := mk (p ++ "_writable_ok")
  let baseCmds : Array (TSyntax `command) := #[
    ← `(set_option linter.style.nameCheck false in
        elab_static_carve $hdr from $elfBytes using $emptyCfg),
    ← `(set_option linter.style.nameCheck false in
        private theorem $sliceOk :
            AtomSep.Process.checkSliceTree $elfBytes
              (__static_carve_slice_tree% 0 $carveCfg) = true := by
          exact_refl_true),
    ← `(set_option linter.style.nameCheck false in
        private theorem $sliceMatch :
            AtomSep.Process.AllSlicesMatch $elfBytes
              (__static_carve_slice_tree% 0 $carveCfg) :=
          AtomSep.Process.checkSliceTree_sound $sliceOk)
  ]
  let mainCmds : Array (TSyntax `command) ←
    if isPriv then
      pure #[
        ← `(private theorem $parseOk :
                ∃ img : Arm64.Process.ElfImage,
                  Arm64.Process.ElfImage.parse $elfBytes = Except.ok img ∧
                  img.WellFormed = true ∧
                  img.entry = $entry ∧
                  img.phdrVaddr = 0x200040#64 ∧
                  img.phent = 56 ∧
                  img.phnum = 9 ∧
                  img.brkStart.toNat ≤ Arm64.Process.STACK_BASE_MIN :=
              $hdrParse),
        ← `(private def $loaded : AtomSep.SepProp :=
              __static_carve_prop% 0 $carveCfg),
        ← `(private instance $instLoaded:ident : AtomSep.SepPersistent $loaded :=
              __static_carve_prop% 1 $carveCfg),
        ← `(private def $writable : AtomSep.SepProp :=
              __static_carve_prop% 2 $carveCfg),
        ← `(private theorem $carveStatic {img : Arm64.Process.ElfImage}
                {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
                (hparse : Arm64.Process.ElfImage.parse $elfBytes = Except.ok img)
                (hload : Arm64.Process.ElfImage.loadState img inputs = Except.ok s0) :
                AtomSep.memPool s0.mem (fun a => decide (a.toNat < Arm64.Process.STACK_BASE_MIN)) ⊢
                  |==> ($loaded ∗ $writable) :=
              __static_carve_proof% $hdr $carveCfg $elfBytes $hdrEq
                img inputs s0 (s0.mem) hparse hload),
        ← `(private def $pl : AtomSep.ObjLink.LinkPlacement :=
              BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers.rebindPlWith
                $aliasId $binPl)
      ]
    else
      pure #[
        ← `(theorem $parseOk :
                ∃ img : Arm64.Process.ElfImage,
                  Arm64.Process.ElfImage.parse $elfBytes = Except.ok img ∧
                  img.WellFormed = true ∧
                  img.entry = $entry ∧
                  img.phdrVaddr = 0x200040#64 ∧
                  img.phent = 56 ∧
                  img.phnum = 9 ∧
                  img.brkStart.toNat ≤ Arm64.Process.STACK_BASE_MIN :=
              $hdrParse),
        ← `(@[expose] def $loaded : AtomSep.SepProp :=
              __static_carve_prop% 0 $carveCfg),
        ← `(instance $instLoaded:ident : AtomSep.SepPersistent $loaded :=
              __static_carve_prop% 1 $carveCfg),
        ← `(@[expose] def $writable : AtomSep.SepProp :=
              __static_carve_prop% 2 $carveCfg),
        ← `(theorem $carveStatic {img : Arm64.Process.ElfImage}
                {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
                (hparse : Arm64.Process.ElfImage.parse $elfBytes = Except.ok img)
                (hload : Arm64.Process.ElfImage.loadState img inputs = Except.ok s0) :
                AtomSep.memPool s0.mem (fun a => decide (a.toNat < Arm64.Process.STACK_BASE_MIN)) ⊢
                  |==> ($loaded ∗ $writable) :=
              __static_carve_proof% $hdr $carveCfg $elfBytes $hdrEq
                img inputs s0 (s0.mem) hparse hload),
        ← `(@[expose] def $pl : AtomSep.ObjLink.LinkPlacement :=
              BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers.rebindPlWith
                $aliasId $binPl)
      ]
  let rebindCmds : Array (TSyntax `command) := #[
    ← `(private def $rebLoaded : AtomSep.SepProp :=
          rebind_sep_prop% $aliasId $pl $loaded),
    ← `(private theorem $loadedEq : $loaded = $rebLoaded :=
          rebind_sep_eq% $aliasId $pl $loaded),
    ← `(private instance $instReb:ident : AtomSep.SepPersistent $rebLoaded :=
          $loadedEq ▸ $instLoaded),
    ← `(private def $rebWritable : AtomSep.SepProp :=
          rebind_sep_prop% $aliasId $pl $writable),
    ← `(private theorem $writableEq : $writable = $rebWritable :=
          rebind_sep_eq% $aliasId $pl $writable),
    ← `(private theorem $plCrypto :
            LibsignalBinary.Proofs.Crypto.BundleSpec.CryptoFullPlacement $pl := {}),
    ← `(private theorem $plProto :
            LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.ProtocolFullPlacement $pl := {}),
    ← `(private theorem $plSpqr :
            LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrFullPlacement $pl := {}),
    ← `(private theorem $plCli :
            LibsignalBinary.Proofs.Cli.Base.CliPlacement $pl ∧
            LibsignalBinary.Proofs.LinkBase.CliAllPlacement $pl ∧
            LibsignalBinary.Proofs.LinkBase.CliStoresTraitSymPlacement $pl :=
          ⟨{}, {}, {}⟩),
    ← `(private theorem $plKeygen :
            LibsignalBinary.Proofs.LinkBase.LibsignalCliExtraPlacement $pl ∧
            LibsignalBinary.Proofs.Cli.KeygenCryptoDefs.KeygenCryptoPlacement $pl ∧
            LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs.ProtocolKeygenPlacement $pl ∧
            LibsignalBinary.Proofs.Cli.KeygenPlacement.CliKeygenPlacement $pl :=
          ⟨{}, {}, {}, {}⟩)
  ]
  let tailCmds : Array (TSyntax `command) ←
    if isPriv then
      pure #[
        ← `(private theorem $fullPl :
                LibsignalBinary.Proofs.LinkBase.LibsignalCliFullPlacement $pl $entry :=
              { mallocng := by constructor <;> decide
                cryptoFull := $plCrypto
                protocolFull := $plProto
                spqrFull := $plSpqr
                cli := ($plCli).1
                cliAll := ($plCli).2.1
                cliStoresSyms := ($plCli).2.2
                extra := ($plKeygen).1
                keygenCrypto := ($plKeygen).2.1
                protocolKeygen := ($plKeygen).2.2.1
                cliKeygen := ($plKeygen).2.2.2 }),
        ← `(private theorem $tlsLayout :
                VerifiedLibraries.MuslRust.MuslRustTlsPhdrLayout 0x200040#64 9
                  $tlsVaddr $tlsIdx $phdrBytes $ptTlsInit :=
              {}),
        ← `(private theorem $writableOk :
                $writable ⊢ LibsignalBinary.Proofs.LinkBase.LibsignalCliStaticWritable $pl := by
              rw [$writableEq:ident]
              prove_cli_writable)
      ]
    else
      pure #[
        ← `(theorem $fullPl :
                LibsignalBinary.Proofs.LinkBase.LibsignalCliFullPlacement $pl $entry :=
              { mallocng := by constructor <;> decide
                cryptoFull := $plCrypto
                protocolFull := $plProto
                spqrFull := $plSpqr
                cli := ($plCli).1
                cliAll := ($plCli).2.1
                cliStoresSyms := ($plCli).2.2
                extra := ($plKeygen).1
                keygenCrypto := ($plKeygen).2.1
                protocolKeygen := ($plKeygen).2.2.1
                cliKeygen := ($plKeygen).2.2.2 }),
        ← `(theorem $tlsLayout :
                VerifiedLibraries.MuslRust.MuslRustTlsPhdrLayout 0x200040#64 9
                  $tlsVaddr $tlsIdx $phdrBytes $ptTlsInit :=
              {}),
        ← `(theorem $writableOk :
                $writable ⊢ LibsignalBinary.Proofs.LinkBase.LibsignalCliStaticWritable $pl := by
              rw [$writableEq:ident]
              prove_cli_writable)
      ]
  for cmd in baseCmds ++ mainCmds ++ rebindCmds ++ tailCmds do
    elabCommand cmd

/-- Pair `(dst, src)` for explicit transfer clauses. -/
declare_syntax_cat xferPair
syntax "(" ident "," ident ")" : xferPair

/-- Clauses for `declare_xfer_bundle`: same-name lists or explicit `(dst, src)` pair lists. -/
declare_syntax_cat xferClause
syntax "code_same " ident ppSpace ident ppSpace "[" ident,* "]" : xferClause
syntax "ro_same " ident ppSpace ident ppSpace "[" ident,* "]" : xferClause
syntax "ro_reloc_same " ident ppSpace ident ppSpace "[" ident,* "]" : xferClause
syntax "code_pairs " ident ppSpace ident ppSpace "[" xferPair,* "]" : xferClause
syntax "ro_pairs " ident ppSpace ident ppSpace "[" xferPair,* "]" : xferClause
syntax "ro_reloc_pairs " ident ppSpace ident ppSpace "[" xferPair,* "]" : xferClause

/-- Declare a chunked persistent transfer bundle `bundleName : SepProp`, its `SepPersistent`
instance, and `okName : ctx ⊢ bundleName` from compact lists of code / `.rodata` transfers. -/
syntax (name := declareXferBundleCmd)
  "declare_xfer_bundle " ident ppSpace ident ppSpace ident ppSpace ident ppSpace
    "where" xferClause+ : command

private def foldSepRight (xs : Array (TSyntax `term)) : CommandElabM (TSyntax `term) := do
  let mut acc := xs[xs.size - 1]!
  for i in [0 : xs.size - 1] do
    let cur := xs[xs.size - 2 - i]!
    acc ← `(AtomSep.sepConj $cur $acc)
  return acc

private def foldDupRight (xs : Array (TSyntax `term)) : CommandElabM (TSyntax `term) := do
  let mut acc := xs[xs.size - 1]!
  for i in [0 : xs.size - 1] do
    let cur := xs[xs.size - 2 - i]!
    acc ← `(BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers.dup_entails $cur $acc)
  return acc

private def emitCodeChunk (defId instId okId ctx pl : Ident)
    (items : Array (Ident × Ident)) : CommandElabM Unit := do
  let oName := okId.getId.toString
  let mut props : Array (TSyntax `term) := #[]
  let mut prfs : Array (TSyntax `term) := #[]
  for i in [0 : items.size] do
    let (dstId, srcId) := items[i]!
    let itemOk := mkIdentFrom okId (Name.mkSimple (oName ++ "_a" ++ toString i))
    let prop ← `(AtomSep.ObjLink.CodeAtomLoaded $dstId $pl)
    elabCommand (← `(command| private theorem $itemOk : AtomSep.Entails $ctx $prop :=
      BugInjection.Proofs.Computational.Common.CarveKit.codeAtom_xfer $srcId))
    props := props.push prop
    prfs := prfs.push itemOk
  let propTerm ← foldSepRight props
  let prfTerm ← foldDupRight prfs
  elabCommand (← `(command| private def $defId : AtomSep.SepProp := $propTerm))
  elabCommand (← `(command| private instance $instId:ident : AtomSep.SepPersistent $defId := by
    unfold $defId; infer_instance))
  elabCommand (← `(command| private theorem $okId : AtomSep.Entails $ctx $defId := by
    unfold $defId
    exact $prfTerm))

private def emitRoChunk (defId instId okId ctx pl : Ident)
    (items : Array (Nat × Ident × Ident)) : CommandElabM Unit := do
  let mut props : Array (TSyntax `term) := #[]
  let mut prfs : Array (TSyntax `term) := #[]
  for (kind, dstId, srcId) in items do
    props := props.push (← `(AtomSep.ObjLink.RODataAtomLoaded $dstId $pl))
    if kind == 1 then
      prfs := prfs.push (← `(BugInjection.Proofs.Computational.Common.CarveKit.roData_xfer $srcId))
    else
      prfs := prfs.push
        (← `(BugInjection.Proofs.Computational.Common.CarveKit.roData_reloc_xfer $srcId))
  let propTerm ← foldSepRight props
  let prfTerm ← foldDupRight prfs
  elabCommand (← `(command| private def $defId : AtomSep.SepProp := $propTerm))
  elabCommand (← `(command| private instance $instId:ident : AtomSep.SepPersistent $defId := by
    unfold $defId; infer_instance))
  elabCommand (← `(command| private theorem $okId : AtomSep.Entails $ctx $defId := by
    unfold $defId
    exact $prfTerm))

private def pushXferPairs (kind : Nat) (dstNs srcNs : Ident) (ps : Array (TSyntax `xferPair))
    (items : Array (Nat × Ident × Ident)) : CommandElabM (Array (Nat × Ident × Ident)) := do
  let mut acc := items
  for p in ps do
    match p with
    | `(xferPair| ($dStx:ident, $sStx:ident)) =>
      acc := acc.push (kind, mkIdentFrom dStx (dstNs.getId ++ dStx.getId),
        mkIdentFrom sStx (srcNs.getId ++ sStx.getId))
    | _ => throwUnsupportedSyntax
  return acc

@[command_elab declareXferBundleCmd]
def elabDeclareXferBundle : CommandElab := fun stx => do
  let `(declare_xfer_bundle $bundleId:ident $okId:ident $ctx:ident $pl:ident where
        $clauses:xferClause*) := stx
    | throwUnsupportedSyntax
  let mut items : Array (Nat × Ident × Ident) := #[]
  for cl in clauses do
    match cl with
    | `(xferClause| code_same $dstNs:ident $srcNs:ident [$ids:ident,*]) =>
      for idStx in ids.getElems do
        items := items.push (0, mkIdentFrom idStx (dstNs.getId ++ idStx.getId),
          mkIdentFrom idStx (srcNs.getId ++ idStx.getId))
    | `(xferClause| ro_same $dstNs:ident $srcNs:ident [$ids:ident,*]) =>
      for idStx in ids.getElems do
        items := items.push (1, mkIdentFrom idStx (dstNs.getId ++ idStx.getId),
          mkIdentFrom idStx (srcNs.getId ++ idStx.getId))
    | `(xferClause| ro_reloc_same $dstNs:ident $srcNs:ident [$ids:ident,*]) =>
      for idStx in ids.getElems do
        items := items.push (2, mkIdentFrom idStx (dstNs.getId ++ idStx.getId),
          mkIdentFrom idStx (srcNs.getId ++ idStx.getId))
    | `(xferClause| code_pairs $dstNs:ident $srcNs:ident [$ps:xferPair,*]) =>
      items ← pushXferPairs 0 dstNs srcNs ps.getElems items
    | `(xferClause| ro_pairs $dstNs:ident $srcNs:ident [$ps:xferPair,*]) =>
      items ← pushXferPairs 1 dstNs srcNs ps.getElems items
    | `(xferClause| ro_reloc_pairs $dstNs:ident $srcNs:ident [$ps:xferPair,*]) =>
      items ← pushXferPairs 2 dstNs srcNs ps.getElems items
    | _ => throwUnsupportedSyntax
  if items.isEmpty then
    throwError "declare_xfer_bundle requires at least one transfer item"
  let mut codeItems : Array (Ident × Ident) := #[]
  let mut roItems : Array (Nat × Ident × Ident) := #[]
  for (kind, d, s) in items do
    if kind == 0 then codeItems := codeItems.push (d, s)
    else roItems := roItems.push (kind, d, s)
  let bName := bundleId.getId.toString
  let oName := okId.getId.toString
  let mk (s : String) : Ident := mkIdentFrom bundleId (Name.mkSimple s)
  let mut cDefs : Array (TSyntax `term) := #[]
  let mut cOks : Array (TSyntax `term) := #[]
  let mut ci : Nat := 0
  let codeChunkSz := 16
  let numCode := (codeItems.size + codeChunkSz - 1) / codeChunkSz
  for k in [0 : numCode] do
    let lo := k * codeChunkSz
    let hi := min codeItems.size (lo + codeChunkSz)
    let cDef := mk (bName ++ "_c" ++ toString ci)
    let cInst := mk ("instSepPersistent_" ++ bName ++ "_c" ++ toString ci)
    let cOk := mk (oName ++ "_c" ++ toString ci)
    emitCodeChunk cDef cInst cOk ctx pl (codeItems.extract lo hi)
    cDefs := cDefs.push cDef
    cOks := cOks.push cOk
    ci := ci + 1
  let roChunkSz := 10
  let numRo := (roItems.size + roChunkSz - 1) / roChunkSz
  for k in [0 : numRo] do
    let lo := k * roChunkSz
    let hi := min roItems.size (lo + roChunkSz)
    let cDef := mk (bName ++ "_c" ++ toString ci)
    let cInst := mk ("instSepPersistent_" ++ bName ++ "_c" ++ toString ci)
    let cOk := mk (oName ++ "_c" ++ toString ci)
    emitRoChunk cDef cInst cOk ctx pl (roItems.extract lo hi)
    cDefs := cDefs.push cDef
    cOks := cOks.push cOk
    ci := ci + 1
  let topProp ← foldSepRight cDefs
  let topPrf ← foldDupRight cOks
  let topInst := mk ("instSepPersistent_" ++ bName)
  elabCommand (← `(command| private def $bundleId : AtomSep.SepProp := $topProp))
  elabCommand (← `(command| private instance $topInst:ident : AtomSep.SepPersistent $bundleId := by
    unfold $bundleId; infer_instance))
  elabCommand (← `(command| private theorem $okId : AtomSep.Entails $ctx $bundleId := by
    unfold $bundleId
    exact $topPrf))

end BugInjection.Proofs.Computational.Common.CarveKit
end

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.StaticTypes
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTables -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMul -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCompress
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMont
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEq

/-!
# Twisted Edwards (`Ed25519` / `XEdDSA`) & `sqrt_ratio_i` Contract Bundle (`Edwards`)

Consolidates static placement invariants (`EdwardsPlacement`), the persistent primary-atom code and
`.rodata` context (`EdwardsLoadedCtx` with `SepPersistent`), and all 22 `CodeAtom` `AbiCallOk`
contracts plus 2 `.rodata` basepoint tables (`EdwardsContracts` and `edwards_holds`) for
`LibsignalBinary`.

`EdwardsLoadedCtx` contains only primary entries present in `libsignalCliBinStaticConfig.entries`;
all six `SHF_MERGE` `.rodata.cst16` aliases (`1a0`, `1b0`, `1c0`, `1d0`, `1e0`, `9b0`) are derived
via `roDataAtomLoaded_of_eq_addr` from `cst16_off140Atom` and `cst16_off190Atom`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Edwards

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails ptsTo ptsToU64 pers_dup sepConj_mono
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  dataAtomRealizesBytes dataAtomRealizesSlice
)
open VerifiedLibraries.Common (EdPoint edBasepoint)
open VerifiedLibraries.MuslRust (
  MuslRustLeavesPlacement MuslRustLeavesCtx MuslRustLeavesCtx_allocDeps MuslAllocDepsCtx
  memcpyUninitSpec memcpy_uninit_sym_ok
)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
  rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom
  rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom
  rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
  rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom
  rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom
  rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
  rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
  rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom
  rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom
  rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom
  rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
  cst16_off140Atom cst16_off180Atom cst16_off190Atom cst16_off1a0Atom cst16_off1b0Atom
  cst16_off1c0Atom cst16_off1d0Atom cst16_off1e0Atom cst16_off9b0Atom cst32Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym fe51ToBytesSym
  Field51Placement Field51LoadedCtx subtleBlackBoxU8Spec subtleCtEq32Spec fe51ToBytesSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  subtle_black_box_u8_atom_ok subtle_ct_eq_32_atom_ok fe51_to_bytes_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (
  scalarAsRadix16Spec scalar_as_radix_16_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Proj51Point ProjNiels51 AffineNiels51 fe51SqrtRatioISpec decompressSpec
  edwardsCompressSpec edwardsToMontgomerySpec edwardsCtEqSpec edwardsMulBaseClampedSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec AffineNielsNafTable64 BasepointRadix16Table32
  decompressSym edwardsCompressSym edwardsToMontgomerySym edwardsNegSym edwardsCtEqSym
  projDoubleSym edAddProjNielsSym edSubProjNielsSym edAddAffineNielsSym edSubAffineNielsSym
  projLookupFromSym nafLookup5FromSym edwardsMulByPow2Sym edwardsBasepointTableMulBaseSym
  edwardsMulBaseClampedSym edwardsScalarMulBasepointTableSym edwardsMulScalarSym
  edwardsIsTorsionFreeSym edwardsVartimeDoubleScalarMulSym
  ed25519BasepointTableSym ed25519BasepointTableInnerSym
  decompressCallOffsets edwardsToMontgomeryCallOffsets edwardsCompressCallOffsets edwardsCtEqCallOffsets
  projDoubleSpec edAddProjNielsSpec edSubProjNielsSpec edAddAffineNielsSpec edSubAffineNielsSpec
  affineLookupSelectSpec projLookupSelectSpec projLookupFromSpec nafLookup5FromSpec
  edwardsNegSpec edwardsMulByPow2Spec edwardsBasepointTableMulBaseSpec
  edwardsScalarMulBasepointTableSpec edwardsMulScalarSpec edwardsIsTorsionFreeSpec
  edwardsVartimeDoubleScalarMulSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio (fe51_sqrt_ratio_i_ctx_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCompress (decompress_ctx_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMont (
  edwards_neg_ctx_ok edwards_to_montgomery_ctx_ok edwards_compress_ctx_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEq (edwards_ct_eq_ctx_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels (
  projDoubleCallOffsets edProjNielsCallOffsets edAffineNielsCallOffsets
  completedAsProjective_valid completedAsExtended_valid edAsProjNiels_valid
  proj_double_atom_ok ed_add_proj_niels_atom_ok ed_sub_proj_niels_atom_ok
  ed_add_affine_niels_atom_ok ed_sub_affine_niels_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTables (
  ed25519BasepointTableVal ed25519BasepointTable_bytes ed25519BasepointTable_valid
  ed25519OddBasepointTableVal ed25519OddBasepointTable_bytes ed25519OddBasepointTable_valid
  ed25519_basepoint_table_ptr_ptsTo affineSelectCallOffsets projSelectCallOffsets
  projLookupFromCallOffsets nafLookup5FromCallOffsets
  affine_lookup_select_atom_ok_of_bb proj_lookup_select_atom_ok_of_bb
  proj_lookup_from_atom_ok_ctx naf_lookup5_from_atom_ok_ctx
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMul (
  iterEdDouble_eq_edNatSmul iterEdDouble_eq_edSmul
  mulByPow2CallOffsets mulBaseCallOffsets mulScalarCallOffsets
  isTorsionFreeCallOffsets vartimeCallOffsets
  edwards_mul_by_pow_2_atom_ok edwards_basepoint_table_mul_base_atom_ok
  edwards_mul_base_clamped_atom_ok edwards_scalar_mul_basepoint_table_atom_ok
  edwards_mul_scalar_atom_ok edwards_is_torsion_free_atom_ok
  edwards_vartime_double_scalar_mul_atom_ok
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels (
  completedAsProjective_valid completedAsExtended_valid edAsProjNiels_valid
)
export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMul (
  iterEdDouble_eq_edNatSmul iterEdDouble_eq_edSmul
)

/-! ## 1. Static Placement Invariants (`EdwardsPlacement`) -/

/-- Optional static placement invariants for `EdwardsPoint::{ct_eq,is_torsion_free}` and their
transitive callees `LookupTable<ProjectiveNielsPoint>::{select,from}` / `EdwardsPoint::mul`
(omitted under `--gc-sections` when `PublicKey::is_canonical` is stripped). -/
structure EdwardsTorsionFreePlacement (pl : LinkPlacement) : Prop where
  sym_ct_eq : pl.symAddr edwardsCtEqSym =
    pl.atomAddr rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id := by
      decide
  sym_is_torsion_free : pl.symAddr edwardsIsTorsionFreeSym =
    pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id := by
      decide
  sym_proj_lookup_from : pl.symAddr projLookupFromSym =
    pl.atomAddr rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id := by
      decide
  sym_mul_scalar : pl.symAddr edwardsMulScalarSym =
    pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id := by
      decide
  ven_ed_ct_eq : ∀ off ∈ edwardsCtEqCallOffsets,
    pl.veneerAt rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom.id off = none := by
      decide
  ven_is_torsion_free : ∀ off ∈ isTorsionFreeCallOffsets,
    pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id off = none := by
      decide
  ven_proj_select : ∀ off ∈ projSelectCallOffsets,
    pl.veneerAt rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id off = none := by
      decide
  ven_proj_lookup_from : ∀ off ∈ projLookupFromCallOffsets,
    pl.veneerAt rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id off = none := by
      decide
  ven_mul_scalar : ∀ off ∈ mulScalarCallOffsets,
    pl.veneerAt rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none := by
      decide
  cst16_1d0_eq : pl.atomAddr cst16_off1d0Atom.id = pl.atomAddr cst16_off190Atom.id := by decide
  cst16_1e0_eq : pl.atomAddr cst16_off1e0Atom.id = pl.atomAddr cst16_off140Atom.id := by decide

/-- Static symbol-to-atom, veneer-absence, and `SHF_MERGE` `.rodata.cst16` co-location invariants
for `FieldElement51::sqrt_ratio_i` and all Twisted Edwards primitives (excluding
`EdwardsTorsionFreePlacement`). -/
structure EdwardsPlacement (pl : LinkPlacement) : Prop where
  field51 : Field51Placement pl := by exact {}
  sym_decompress : pl.symAddr decompressSym =
    pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id := by
      decide
  sym_compress : pl.symAddr edwardsCompressSym =
    pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id := by
      decide
  sym_to_montgomery : pl.symAddr edwardsToMontgomerySym =
    pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id := by
      decide
  sym_neg : pl.symAddr edwardsNegSym =
    pl.atomAddr rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom.id := by
      decide
  sym_proj_double : pl.symAddr projDoubleSym =
    pl.atomAddr rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id := by
      decide
  sym_add_proj_niels : pl.symAddr edAddProjNielsSym =
    pl.atomAddr rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id := by
      decide
  sym_sub_proj_niels : pl.symAddr edSubProjNielsSym =
    pl.atomAddr rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id := by
      decide
  sym_add_affine_niels : pl.symAddr edAddAffineNielsSym =
    pl.atomAddr rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom.id := by
      decide
  sym_sub_affine_niels : pl.symAddr edSubAffineNielsSym =
    pl.atomAddr rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom.id := by
      decide
  sym_naf_lookup5_from : pl.symAddr nafLookup5FromSym =
    pl.atomAddr rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id := by
      decide
  sym_mul_by_pow_2 : pl.symAddr edwardsMulByPow2Sym =
    pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id := by
      decide
  sym_mul_base : pl.symAddr edwardsBasepointTableMulBaseSym =
    pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id := by
      decide
  sym_mul_base_clamped : pl.symAddr edwardsMulBaseClampedSym =
    pl.atomAddr rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id := by
      decide
  sym_scalar_mul_bp_table : pl.symAddr edwardsScalarMulBasepointTableSym =
    pl.atomAddr rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom.id := by
      decide
  sym_vartime_dsmb : pl.symAddr edwardsVartimeDoubleScalarMulSym =
    pl.atomAddr rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom.id := by
      decide
  sym_bp_table : pl.symAddr ed25519BasepointTableSym =
    pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom.id := by
      decide
  sym_bp_table_inner : pl.symAddr ed25519BasepointTableInnerSym =
    pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id := by
      decide
  ven_decompress : ∀ off ∈ decompressCallOffsets,
    pl.veneerAt rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id off = none := by
      decide
  ven_to_montgomery : ∀ off ∈ edwardsToMontgomeryCallOffsets,
    pl.veneerAt rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id off = none := by
      decide
  ven_compress : ∀ off ∈ edwardsCompressCallOffsets,
    pl.veneerAt rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id off = none := by
      decide
  ven_proj_double : ∀ off ∈ projDoubleCallOffsets,
    pl.veneerAt rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id off = none := by
      decide
  ven_add_proj_niels : ∀ off ∈ edProjNielsCallOffsets,
    pl.veneerAt rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id off = none := by
      decide
  ven_sub_proj_niels : ∀ off ∈ edProjNielsCallOffsets,
    pl.veneerAt rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id off = none := by
      decide
  ven_add_affine_niels : ∀ off ∈ edAffineNielsCallOffsets,
    pl.veneerAt rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom.id off = none := by
      decide
  ven_sub_affine_niels : ∀ off ∈ edAffineNielsCallOffsets,
    pl.veneerAt rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom.id off = none := by
      decide
  ven_affine_select : ∀ off ∈ affineSelectCallOffsets,
    pl.veneerAt rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id off = none := by
      decide
  ven_naf_lookup5_from : ∀ off ∈ nafLookup5FromCallOffsets,
    pl.veneerAt rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id off = none := by
      decide
  ven_mul_by_pow_2 : ∀ off ∈ mulByPow2CallOffsets,
    pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide
  ven_mul_base : ∀ off ∈ mulBaseCallOffsets,
    pl.veneerAt rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id off = none := by
      decide
  ven_mul_base_clamped :
    pl.veneerAt rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id 0x28 = none := by
      decide
  ven_scalar_mul_bp_table :
    pl.veneerAt rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom.id 0x0c = none := by
      decide
  ven_vartime_dsmb : ∀ off ∈ vartimeCallOffsets,
    pl.veneerAt rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom.id off = none := by
      decide
  cst16_1a0_eq : pl.atomAddr cst16_off1a0Atom.id = pl.atomAddr cst16_off140Atom.id := by decide
  cst16_1b0_eq : pl.atomAddr cst16_off1b0Atom.id = pl.atomAddr cst16_off190Atom.id := by decide
  cst16_1c0_eq : pl.atomAddr cst16_off1c0Atom.id = pl.atomAddr cst16_off140Atom.id := by decide
  cst16_9b0_eq : pl.atomAddr cst16_off9b0Atom.id = pl.atomAddr cst16_off140Atom.id := by decide

/-! ## 2. Persistent Loaded Context (`EdwardsLoadedCtx`) & `SHF_MERGE` Helpers -/

/-- Persistent loaded code context for `EdwardsPoint::{ct_eq,is_torsion_free}` and their
transitive callees `LookupTable<ProjectiveNielsPoint>::{select,from}` / `EdwardsPoint::mul`
(factored out of `EdwardsLoadedCtx` for mutants where `--gc-sections` strips
`PublicKey::is_canonical`). -/
@[expose] def EdwardsTorsionFreeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom pl ∗
  CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom pl ∗
  CodeAtomLoaded rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom pl ∗
  CodeAtomLoaded rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom pl ∗
  CodeAtomLoaded rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl ∗
  RODataAtomLoaded cst32Atom pl

instance instSepPersistentEdwardsTorsionFreeCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsTorsionFreeCtx pl) := by unfold EdwardsTorsionFreeCtx; infer_instance

@[expose] def EdwardsDecompSubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom pl ∗
  CodeAtomLoaded rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom pl ∗
  CodeAtomLoaded rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom pl ∗
  CodeAtomLoaded rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom pl ∗
  RODataAtomLoaded cst16_off180Atom pl ∗
  RODataAtomLoaded cst16_off190Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl

instance instSepPersistentEdwardsDecompSubCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsDecompSubCtx pl) := by unfold EdwardsDecompSubCtx; infer_instance

@[expose] def EdwardsModelsSubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom pl ∗
  CodeAtomLoaded rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom pl ∗
  CodeAtomLoaded rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom pl ∗
  CodeAtomLoaded rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom pl ∗
  CodeAtomLoaded rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom pl

instance instSepPersistentEdwardsModelsSubCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsModelsSubCtx pl) := by unfold EdwardsModelsSubCtx; infer_instance

@[expose] def EdwardsTablesSubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom pl ∗
  CodeAtomLoaded rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom pl ∗
  RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLEAtom pl ∗
  RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl

instance instSepPersistentEdwardsTablesSubCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsTablesSubCtx pl) := by unfold EdwardsTablesSubCtx; infer_instance

@[expose] def EdwardsMulSubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl ∗
  CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl ∗
  CodeAtomLoaded rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom pl ∗
  CodeAtomLoaded rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom pl ∗
  CodeAtomLoaded rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom pl ∗
  CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl

instance instSepPersistentEdwardsMulSubCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsMulSubCtx pl) := by unfold EdwardsMulSubCtx; infer_instance

/-- Persistent loaded code and `.rodata` context for all `SqrtRatio` and Twisted Edwards primitives
(using only primary atoms present in `libsignalCliBinStaticConfig.entries`). -/
@[expose] def EdwardsLoadedCtx (pl : LinkPlacement) : SepProp :=
  Field51LoadedCtx pl ∗ EdwardsDecompSubCtx pl ∗ EdwardsModelsSubCtx pl ∗
  EdwardsTablesSubCtx pl ∗ EdwardsMulSubCtx pl

instance instSepPersistentEdwardsLoadedCtx (pl : LinkPlacement) :
    SepPersistent (EdwardsLoadedCtx pl) := by unfold EdwardsLoadedCtx; infer_instance

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, _, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, hrel]
    split
    · rfl
    · split
      · split <;> simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]
      · simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

/-- Transfer `RODataAtomLoaded` across identical relocation-free `.rodata` atoms co-located by
`SHF_MERGE`. -/
theorem roDataAtomLoaded_of_eq_addr {primary secondary : ObjDataAtom} {pl : LinkPlacement}
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id)
    (halign : secondary.align = primary.align := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl) (hr2 : secondary.relocs = [] := by rfl) :
    RODataAtomLoaded primary pl ⊢ RODataAtomLoaded secondary pl := by
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, halign, hsz, hbs]; dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr pl (pl.atomAddr primary.id) hsz (hr2.trans hr1.symm)]
    exact hreal
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary pl s = true⌝ ∗
      ptsTo (pl.atomAddr secondary.id) .discarded s) slice)

/-- Convenience adapter deriving `memcpyUninitSpec` from `MuslRustLeavesPlacement` +
`MuslRustLeavesCtx`. -/
theorem edwards_memcpy_of_leaves {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hmusl : MuslRustLeavesPlacement pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx
    (Entails.trans hleaves (Entails.trans (MuslRustLeavesCtx_allocDeps pl)
      (by unfold MuslAllocDepsCtx; sep_cancel)))
    (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy)

/-! ## 3. Bundled `SqrtRatio` & Twisted Edwards Contracts (`EdwardsContracts`) -/

/-- Complete `0-sorry` contract bundle for `FieldElement51::sqrt_ratio_i`, `curve_models`,
window lookup tables, `.rodata` basepoint tables, and all `EdwardsPoint` operations. -/
structure EdwardsContracts (pl : LinkPlacement) : Prop where
  placement : EdwardsPlacement pl
  basepoint_table_valid : BasepointRadix16Table32 ed25519BasepointTableVal
  odd_basepoint_table_valid : AffineNielsNafTable64 ed25519OddBasepointTableVal edBasepoint
  basepoint_table_ptr_ok : ∀ {ctx : SepProp}, (ctx ⊢ EdwardsLoadedCtx pl) →
    (ctx ⊢ ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded
      (pl.symAddr ed25519BasepointTableInnerSym))
  sqrt_ratio_i_atom_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v : Fe51),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id)
      ctx (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v)
  decompress_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (yBytes : List (BitVec 8)),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr decompressSym) ctx (decompressSpec outPtr inPtr dqIn yBytes)
  compress_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edwardsCompressSpec outPtr selfPtr dqSelf pt P)
  to_montgomery_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsToMontgomerySym) ctx
      (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P)
  to_montgomery_atom_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
      ctx (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P)
  neg_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx (edwardsNegSpec outPtr selfPtr dqSelf pt P)
  ct_eq_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint),
    EdwardsTorsionFreePlacement pl →
    (ctx ⊢ EdwardsLoadedCtx pl) → (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsCtEqSym) ctx
      (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q)
  proj_double_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (pt : Proj51Point) (P : EdPoint),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec outPtr inPtr dqIn pt P)
  add_proj_niels_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx
      (edAddProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
  sub_proj_niels_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edSubProjNielsSym) ctx
      (edSubProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
  add_affine_niels_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx
      (edAddAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
  sub_affine_niels_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edSubAffineNielsSym) ctx
      (edSubAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
  affine_lookup_select_atom_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac)
    (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
      ctx (affineLookupSelectSpec outPtr tablePtr dqTab ns P d)
  proj_lookup_select_atom_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac)
    (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8),
    EdwardsTorsionFreePlacement pl →
    (ctx ⊢ EdwardsLoadedCtx pl) → (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
      ctx (projLookupSelectSpec outPtr tablePtr dqTab ns P d)
  proj_lookup_from_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint),
    EdwardsTorsionFreePlacement pl →
    (ctx ⊢ EdwardsLoadedCtx pl) → (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    (∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) →
    AbiCallOk onExit (pl.symAddr projLookupFromSym) ctx
      (projLookupFromSpec outPtr selfPtr dqSelf pt P)
  naf_lookup5_from_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    (∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) →
    AbiCallOk onExit (pl.symAddr nafLookup5FromSym) ctx
      (nafLookup5FromSpec outPtr selfPtr dqSelf pt P)
  mul_by_pow_2_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint) (k : Nat),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsMulByPow2Sym) ctx
      (edwardsMulByPow2Spec outPtr selfPtr dqSelf pt P k)
  basepoint_table_mul_base_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac) (sBytes : List (BitVec 8)),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsBasepointTableMulBaseSym) ctx
      (edwardsBasepointTableMulBaseSpec
        (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
        outPtr scalarPtr dqScalar sBytes)
  mul_base_clamped_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (bs : List (BitVec 8)), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsMulBaseClampedSym) ctx
      (edwardsMulBaseClampedSpec outPtr scalarPtr bs)
  mul_base_clamped_atom_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (bs : List (BitVec 8)), (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id)
      ctx (edwardsMulBaseClampedSpec outPtr scalarPtr bs)
  scalar_mul_basepoint_table_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac) (sBytes : List (BitVec 8)),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsScalarMulBasepointTableSym) ctx
      (edwardsScalarMulBasepointTableSpec
        (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
        outPtr scalarPtr dqScalar sBytes)
  mul_scalar_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes : List (BitVec 8)),
    EdwardsTorsionFreePlacement pl →
    (ctx ⊢ EdwardsLoadedCtx pl) → (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    (∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) →
    AbiCallOk onExit (pl.symAddr edwardsMulScalarSym) ctx
      (edwardsMulScalarSpec outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes)
  is_torsion_free_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint),
    EdwardsTorsionFreePlacement pl →
    (ctx ⊢ EdwardsLoadedCtx pl) → (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    (∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) →
    AbiCallOk onExit (pl.symAddr edwardsIsTorsionFreeSym) ctx
      (edwardsIsTorsionFreeSpec selfPtr dqSelf pt P)
  vartime_double_scalar_mul_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr aPtr ptPtr bPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (aBytes : List (BitVec 8)) (pt : Ed51Point) (P : EdPoint) (bBytes : List (BitVec 8)),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    (∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) →
    AbiCallOk onExit (pl.symAddr edwardsVartimeDoubleScalarMulSym) ctx
      (edwardsVartimeDoubleScalarMulSpec outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes)
  scalar_as_radix_16_atom_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (bs : List (BitVec 8)),
    (ctx ⊢ EdwardsLoadedCtx pl) →
    AbiCallOk onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom.id)
      ctx (scalarAsRadix16Spec outPtr selfPtr dqSelf bs)

/-! ## 4. Top-Level Assembly Theorem (`edwards_holds`) -/

private theorem abi_rw_sym {onExit : ProcessOutcome → Prop} {a b : BitVec 64} {ctx : SepProp} {spec}
    (h : a = b) (hok : AbiCallOk onExit b ctx spec) : AbiCallOk onExit a ctx spec := h ▸ hok

private theorem sep_dup2 {ctx A B : SepProp} [SepPersistent ctx] (hA : ctx ⊢ A) (hB : ctx ⊢ B) :
    ctx ⊢ A ∗ B := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

private theorem sep_dup3 {ctx A B C : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) (hC : ctx ⊢ C) : ctx ⊢ A ∗ B ∗ C :=
  sep_dup2 hA (sep_dup2 hB hC)

local macro "ed_ent " h:term:arg c:ident : term =>
  `(Entails.trans $h (by unfold $c; sep_cancel))

private theorem pF51 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ EdwardsLoadedCtx pl) :
    ctx ⊢ Field51LoadedCtx pl := ed_ent h EdwardsLoadedCtx
private theorem pDC {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ EdwardsLoadedCtx pl) :
    ctx ⊢ EdwardsDecompSubCtx pl := ed_ent h EdwardsLoadedCtx
private theorem pMD {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ EdwardsLoadedCtx pl) :
    ctx ⊢ EdwardsModelsSubCtx pl := ed_ent h EdwardsLoadedCtx
private theorem pTB {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ EdwardsLoadedCtx pl) :
    ctx ⊢ EdwardsTablesSubCtx pl := ed_ent h EdwardsLoadedCtx
private theorem pML {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ EdwardsLoadedCtx pl) :
    ctx ⊢ EdwardsMulSubCtx pl := ed_ent h EdwardsLoadedCtx

local macro "eF51 " h:term:arg : term => `(ed_ent (pF51 $h) Field51LoadedCtx)
local macro "eDC " h:term:arg : term => `(ed_ent (pDC $h) EdwardsDecompSubCtx)
local macro "eMD " h:term:arg : term => `(ed_ent (pMD $h) EdwardsModelsSubCtx)
local macro "eTB " h:term:arg : term => `(ed_ent (pTB $h) EdwardsTablesSubCtx)
local macro "eML " h:term:arg : term => `(ed_ent (pML $h) EdwardsMulSubCtx)
local macro "eTF " h:term:arg : term => `(ed_ent $h EdwardsTorsionFreeCtx)

/-- Discharges all `SqrtRatio` and Twisted Edwards contracts (`EdwardsContracts pl`) from the three
Layer 1 `Field51` atom contracts (`fe51_mul_atom_ok`, `fe51_pow2k_atom_ok`, `fe51_pow22501_atom_ok`)
for `LibsignalBinary`. -/
theorem edwards_holds {pl : LinkPlacement} (hpl : EdwardsPlacement pl)
    (hMulAtom : ∀ {onExit : ProcessOutcome → Prop}
        (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51),
      AbiCallOk onExit
        (pl.atomAddr rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id)
        (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
        (fe51MulSpec outPtr ptrA ptrB dqA dqB a b))
    (hPow2kAtom : ∀ {onExit : ProcessOutcome → Prop}
        (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat),
      AbiCallOk onExit
        (pl.atomAddr rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id)
        (CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow2kSpec outPtr inPtr dqIn fe k))
    (hPow22501Atom : ∀ {onExit : ProcessOutcome → Prop}
        (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51),
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
          CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
          CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
        (fe51Pow22501Spec outPtr inPtr dqIn fe)) :
    EdwardsContracts pl := by
  let hmul {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d pA pB dA dB a b :=
    abi_rw_sym hpl.field51.sym_mul (AbiCallOk.mono_ctx (eF51 hctx) (hMulAtom (onExit := onExit) d pA pB dA dB a b))
  let hpow2k {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d s dI fe k :=
    abi_rw_sym hpl.field51.sym_pow2k (AbiCallOk.mono_ctx (eF51 hctx) (hPow2kAtom (onExit := onExit) d s dI fe k))
  let hpow22501 {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d s dI fe :=
    AbiCallOk.mono_ctx (eF51 hctx) (hPow22501Atom (onExit := onExit) d s dI fe)
  let htoBytes {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d s dI fe :=
    abi_rw_sym hpl.field51.sym_to_bytes (AbiCallOk.mono_ctx (eF51 hctx) (fe51_to_bytes_atom_ok onExit pl d s dI fe))
  let hbb {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) :=
    abi_rw_sym hpl.field51.sym_black_box (AbiCallOk.mono_ctx (eF51 hctx) (subtle_black_box_u8_atom_ok onExit pl))
  let hctEq32 {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) pA pB dA dB bsA bsB :=
    AbiCallOk.mono_ctx (eF51 hctx)
      (subtle_ct_eq_32_atom_ok onExit pl pA pB dA dB bsA bsB hpl.field51.ven_ct_eq hpl.field51.sym_black_box)
  let hcst140 {ctx} (hctx : ctx ⊢ EdwardsLoadedCtx pl) : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl := eF51 hctx
  let hcst190 {ctx} (hctx : ctx ⊢ EdwardsLoadedCtx pl) : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl := eDC hctx
  let hsqrt {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d uP vP dU dV u v :=
    fe51_sqrt_ratio_i_ctx_ok (onExit := onExit) d uP vP dU dV u v (eF51 hctx) (eF51 hctx) (hcst140 hctx)
      hpl.field51.ven_sqrt_ratio_i (hmul hctx) (hpow2k hctx) (hpow22501 hctx)
      (htoBytes hctx) (hctEq32 hctx) (hbb hctx)
  let hdouble {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d s dI pt P :=
    abi_rw_sym hpl.sym_proj_double <| AbiCallOk.mono_ctx (sep_dup2 (eMD hctx) Entails.rfl)
      (proj_double_atom_ok onExit pl d s dI pt P (hpow2k hctx) hpl.ven_proj_double)
  let haddProj {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d s o dS dO pt n P Q :=
    abi_rw_sym hpl.sym_add_proj_niels <| AbiCallOk.mono_ctx (sep_dup2 (eMD hctx) Entails.rfl)
      (ed_add_proj_niels_atom_ok onExit pl d s o dS dO pt n P Q (hmul hctx) hpl.ven_add_proj_niels)
  let hsubProj {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d s o dS dO pt n P Q :=
    abi_rw_sym hpl.sym_sub_proj_niels <| AbiCallOk.mono_ctx (sep_dup2 (eMD hctx) Entails.rfl)
      (ed_sub_proj_niels_atom_ok onExit pl d s o dS dO pt n P Q (hmul hctx) hpl.ven_sub_proj_niels)
  let haddAff {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d s o dS dO pt n P Q :=
    abi_rw_sym hpl.sym_add_affine_niels <| AbiCallOk.mono_ctx (sep_dup2 (eMD hctx) Entails.rfl)
      (ed_add_affine_niels_atom_ok onExit pl d s o dS dO pt n P Q (hmul hctx) hpl.ven_add_affine_niels)
  let hsubAff {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d s o dS dO pt n P Q :=
    abi_rw_sym hpl.sym_sub_affine_niels <| AbiCallOk.mono_ctx (sep_dup2 (eMD hctx) Entails.rfl)
      (ed_sub_affine_niels_atom_ok onExit pl d s o dS dO pt n P Q (hmul hctx) hpl.ven_sub_affine_niels)
  let haffSel {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d t dT ns P dg :=
    AbiCallOk.mono_ctx
      (sep_dup2 (eTB hctx) (sep_dup3 (Entails.trans (hcst190 hctx) (roDataAtomLoaded_of_eq_addr hpl.cst16_1b0_eq))
        (Entails.trans (hcst140 hctx) (roDataAtomLoaded_of_eq_addr hpl.cst16_1c0_eq)) Entails.rfl))
      (affine_lookup_select_atom_ok_of_bb onExit pl d t dT ns P dg (hbb hctx) hpl.ven_affine_select)
  let hprojSel {onExit} {ctx} [SepPersistent ctx] (hplTf : EdwardsTorsionFreePlacement pl)
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) (hctxTf : ctx ⊢ EdwardsTorsionFreeCtx pl) d t dT ns P dg :=
    AbiCallOk.mono_ctx
      (sep_dup2 (eTF hctxTf) (sep_dup3 (Entails.trans (hcst190 hctx) (roDataAtomLoaded_of_eq_addr hplTf.cst16_1d0_eq))
        (Entails.trans (hcst140 hctx) (roDataAtomLoaded_of_eq_addr hplTf.cst16_1e0_eq)) Entails.rfl))
      (proj_lookup_select_atom_ok_of_bb onExit pl d t dT ns P dg (hbb hctx) hplTf.ven_proj_select)
  let hprojFrom {onExit} {ctx} [SepPersistent ctx] (hplTf : EdwardsTorsionFreePlacement pl)
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) (hctxTf : ctx ⊢ EdwardsTorsionFreeCtx pl) hmemcpy d s dS pt P :=
    abi_rw_sym hplTf.sym_proj_lookup_from <|
      proj_lookup_from_atom_ok_ctx (onExit := onExit) d s dS pt P (eTF hctxTf) (eTB hctx)
        (hmul hctx) (haddProj hctx) hmemcpy hplTf.ven_proj_lookup_from
  let hnaf5From {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) hmemcpy d s dS pt P :=
    abi_rw_sym hpl.sym_naf_lookup5_from <|
      naf_lookup5_from_atom_ok_ctx (onExit := onExit) d s dS pt P (eTB hctx) (eTB hctx)
        (hmul hctx) (hdouble hctx) (haddProj hctx) hmemcpy hpl.ven_naf_lookup5_from
  let hctEqEd {onExit} {ctx} [SepPersistent ctx] (hplTf : EdwardsTorsionFreePlacement pl)
      (hctx : ctx ⊢ EdwardsLoadedCtx pl) (hctxTf : ctx ⊢ EdwardsTorsionFreeCtx pl) pA pB dA dB ptA ptB P Q :=
    abi_rw_sym hplTf.sym_ct_eq <|
      edwards_ct_eq_ctx_ok (onExit := onExit) pA pB dA dB ptA ptB P Q (eTF hctxTf)
        hplTf.ven_ed_ct_eq (hmul hctx) (hctEq32 hctx) (hbb hctx)
  let htoMont {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d s dS pt P :=
    edwards_to_montgomery_ctx_ok (onExit := onExit) d s dS pt P (eDC hctx)
      hpl.ven_to_montgomery (hpow22501 hctx) (hpow2k hctx) (hmul hctx)
  let hmulBaseClamped {onExit} {ctx} [SepPersistent ctx] (hctx : ctx ⊢ EdwardsLoadedCtx pl) d s bs :=
    edwards_mul_base_clamped_atom_ok (onExit := onExit) d s bs
      (eML hctx) (eML hctx) (eML hctx) (eML hctx) (eTB hctx) (eML hctx)
      ⟨_, ed25519BasepointTable_bytes, ed25519BasepointTable_valid⟩ hpl.ven_mul_base_clamped hpl.ven_mul_base hpl.ven_mul_by_pow_2
      hpl.sym_bp_table_inner hpl.sym_mul_base hpl.sym_mul_by_pow_2
      (haffSel hctx) (haddAff hctx) (hdouble hctx) (hmul hctx)
  exact {
    placement := hpl
    basepoint_table_valid := ed25519BasepointTable_valid
    odd_basepoint_table_valid := ed25519OddBasepointTable_valid
    basepoint_table_ptr_ok := fun hctx => by
      rw [hpl.sym_bp_table]; exact Entails.trans (eTB hctx) (ed25519_basepoint_table_ptr_ptsTo pl)
    sqrt_ratio_i_atom_ok := fun d u v dU dV x y h => hsqrt h d u v dU dV x y
    decompress_ok := fun d s dI bs h => abi_rw_sym hpl.sym_decompress <|
      decompress_ctx_ok d s dI bs (eDC h) (eDC h) (eDC h) (hcst190 h)
        (Entails.trans (hcst140 h) (roDataAtomLoaded_of_eq_addr hpl.cst16_1a0_eq))
        hpl.ven_decompress (hpow2k h) (hmul h) (hsqrt h) (hbb h)
    compress_ok := fun d s dS pt P h => abi_rw_sym hpl.sym_compress <|
      edwards_compress_ctx_ok d s dS pt P (eDC h) hpl.ven_compress (hpow22501 h) (hpow2k h) (hmul h) (hbb h)
    to_montgomery_ok := fun d s dS pt P h => abi_rw_sym hpl.sym_to_montgomery (htoMont h d s dS pt P)
    to_montgomery_atom_ok := fun d s dS pt P h => htoMont h d s dS pt P
    neg_ok := fun d s dS pt P h => abi_rw_sym hpl.sym_neg <|
      edwards_neg_ctx_ok d s dS pt P (eDC h)
        (Entails.trans (hcst140 h) (roDataAtomLoaded_of_eq_addr hpl.cst16_9b0_eq))
    ct_eq_ok := fun pA pB dA dB ptA ptB P Q hplTf h hTf => hctEqEd hplTf h hTf pA pB dA dB ptA ptB P Q
    proj_double_ok := fun d s dI pt P h => hdouble h d s dI pt P
    add_proj_niels_ok := fun d s o dS dO pt n P Q h => haddProj h d s o dS dO pt n P Q
    sub_proj_niels_ok := fun d s o dS dO pt n P Q h => hsubProj h d s o dS dO pt n P Q
    add_affine_niels_ok := fun d s o dS dO pt n P Q h => haddAff h d s o dS dO pt n P Q
    sub_affine_niels_ok := fun d s o dS dO pt n P Q h => hsubAff h d s o dS dO pt n P Q
    affine_lookup_select_atom_ok := fun d t dT ns P dg h => haffSel h d t dT ns P dg
    proj_lookup_select_atom_ok := fun d t dT ns P dg hplTf h hTf => hprojSel hplTf h hTf d t dT ns P dg
    proj_lookup_from_ok := fun d s dS pt P hplTf h hTf hm => hprojFrom hplTf h hTf hm d s dS pt P
    naf_lookup5_from_ok := fun d s dS pt P h hm => hnaf5From h hm d s dS pt P
    mul_by_pow_2_ok := fun d s dS pt P k h => abi_rw_sym hpl.sym_mul_by_pow_2 <|
      edwards_mul_by_pow_2_atom_ok d s dS pt P k (eML h) hpl.ven_mul_by_pow_2 (hdouble h) (hmul h)
    basepoint_table_mul_base_ok := fun d s dS bs h => abi_rw_sym hpl.sym_mul_base <|
      edwards_basepoint_table_mul_base_atom_ok d s dS bs
        (eML h) (eML h) (eML h) (eTB h) (eML h) ⟨_, ed25519BasepointTable_bytes, ed25519BasepointTable_valid⟩ hpl.ven_mul_base hpl.ven_mul_by_pow_2
        hpl.sym_mul_by_pow_2 (haffSel h) (haddAff h) (hdouble h) (hmul h)
    mul_base_clamped_ok := fun d s bs h => abi_rw_sym hpl.sym_mul_base_clamped (hmulBaseClamped h d s bs)
    mul_base_clamped_atom_ok := fun d s bs h => hmulBaseClamped h d s bs
    scalar_mul_basepoint_table_ok := fun d s dS bs h => abi_rw_sym hpl.sym_scalar_mul_bp_table <|
      edwards_scalar_mul_basepoint_table_atom_ok d s dS bs
        (eML h) (eML h) (eML h) (eML h) (eTB h) (eML h) ⟨_, ed25519BasepointTable_bytes, ed25519BasepointTable_valid⟩ hpl.ven_scalar_mul_bp_table
        hpl.ven_mul_base hpl.ven_mul_by_pow_2 hpl.sym_mul_base hpl.sym_mul_by_pow_2
        (haffSel h) (haddAff h) (hdouble h) (hmul h)
    mul_scalar_ok := fun d ptP sP dP dS pt P bs hplTf h hTf hm => abi_rw_sym hplTf.sym_mul_scalar <|
      edwards_mul_scalar_atom_ok d ptP sP dP dS pt P bs (eTF hTf) (eML h) (eML h) hplTf.ven_mul_scalar
        (hprojFrom hplTf h hTf hm) (hprojSel hplTf h hTf) (haddProj h) (hdouble h) (hmul h)
    is_torsion_free_ok := fun s dS pt P hplTf h hTf hm => abi_rw_sym hplTf.sym_is_torsion_free <|
      edwards_is_torsion_free_atom_ok s dS pt P (eTF hTf) (eTF hTf) (eML h) (eTF hTf) (eML h)
        hplTf.ven_is_torsion_free hplTf.ven_mul_scalar hplTf.sym_mul_scalar
        (hctEqEd hplTf h hTf) (hprojFrom hplTf h hTf hm) (hprojSel hplTf h hTf)
        (haddProj h) (hdouble h) (hmul h)
    vartime_double_scalar_mul_ok := fun d aP ptP bP dA dP dB aB pt P bB h hm => abi_rw_sym hpl.sym_vartime_dsmb <|
      edwards_vartime_double_scalar_mul_atom_ok d aP ptP bP dA dP dB aB pt P bB
        (eML h) (eTB h) (eML h) ⟨_, ed25519OddBasepointTable_bytes, ed25519OddBasepointTable_valid⟩ hpl.ven_vartime_dsmb
        (hnaf5From h hm) (hdouble h) (hmul h) (hpow2k h)
        (haddProj h) (hsubProj h) (haddAff h) (hsubAff h)
    scalar_as_radix_16_atom_ok := fun {onExit} {_} [_] d s dS bs h =>
      AbiCallOk.mono_ctx (eML h) (scalar_as_radix_16_atom_ok onExit pl d s dS bs)
  }

end LibsignalBinary.Proofs.Crypto.Curve25519.Edwards

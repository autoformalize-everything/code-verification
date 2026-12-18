/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# Shared SPQR v1.6.0 `Chain` Placement, Context, & Representation Helpers (`ChainDefs`)

Defines the shared `SpqrChainPlacement` and `SpqrChainCodeCtx` bundles, `.rodata` constant
identities, parameterized sibling contracts (`hkdf_to_slice` and `[&[u8]]::concat`), and
`EpochSecretOwn` / `SendKeyResultOwn` / `VecDequeChainEpochWithCapOwn` representation predicates
for the SPQR v1.6.0 symmetric chain proofs in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainDefs

open Arm64
open AtomSep (
  AbiSpec SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists_elim sepConj_mono sepConj_assoc
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  dataAtomRealizesSlice_bounds roDataAtomLoaded_noRelocs
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open CryptoGames.HMAC (ShaState toBEBytes sha256With hmacWith)
open CryptoGames.HKDF (hkdfBlocks hkdfExpand)
open CryptoVerification.LibsignalSpqrV1 (
  EpochSecret Error ChainEpoch ChainEpochPB
  spqrHkdfWith chainNextInfo chainStartInfo chainAddEpochInfo
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrVecDequeChainEpochGrowSym spqrChainIntoPbSym spqrChainFromPbSym
  spqrChainFromVnSym spqrChainAddEpochSym spqrChainSendKeySym
  SpqrByteVecOwn ChainEpochSliceOwn ChainEpochPBSliceOwn VecDequeChainEpochOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom)
open LibsignalBinary.Proofs.Spqr.RawVec (
  growOneChainEpochAtom SpqrRawVecPlacement SpqrRawVecCodeCtx
)
open LibsignalBinary.Generated.Spqr (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueSNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochEBFAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueSNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5chain5EpochEBJAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5ChainEEB12Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs9vWyNfiRYgx_4spqr5chain5ChainEBEAtom
  rNvMs3_NtNtCshlmZ2E5RoO1_5alloc11collections9vec_dequeINtB5_8VecDequeNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochE4growB19Atom
  rNvMs5_NtCs9vWyNfiRYgx_4spqr5chainNtB5_19ChainEpochDirection17next_key_internalAtom
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain7into_pbAtom
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain7from_pbAtom
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain3newAtom
  rNvCs9vWyNfiRYgx_4spqr30chain_from_version_negotiationAtom
  rNvCs9vWyNfiRYgx_4spqr10chain_fromAtom
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain9add_epochAtom
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain8send_keyAtom
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain8recv_keyAtom
  rNvNtCs9vWyNfiRYgx_4spqr3kdf13hkdf_to_sliceAtom
  rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs9vWyNfiRYgx_4spqrAtom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_161Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_167Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_175Atom
  cst16_offf0Atom
  cst16_off100Atom
  cst16_off110Atom
  cst32_off0Atom
)

/-! ## 1. Code & `.rodata` Atom Abbreviations -/

abbrev dropSliceChainEpochAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueSNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochEBFAtom

abbrev dropSliceEpochPbAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueSNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5chain5EpochEBJAtom

abbrev dropOptChainPbAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet5ChainEEB12Atom

abbrev dropChainAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs9vWyNfiRYgx_4spqr5chain5ChainEBEAtom

abbrev vecDequeChainEpochGrowAtom :=
  rNvMs3_NtNtCshlmZ2E5RoO1_5alloc11collections9vec_dequeINtB5_8VecDequeNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochE4growB19Atom

abbrev nextKeyInternalAtom :=
  rNvMs5_NtCs9vWyNfiRYgx_4spqr5chainNtB5_19ChainEpochDirection17next_key_internalAtom

abbrev chainIntoPbAtom :=
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain7into_pbAtom

abbrev chainFromPbAtom :=
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain7from_pbAtom
#derive_code_word_tree chainFromPbAtom

abbrev chainNewAtom :=
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain3newAtom

abbrev chainFromVnAtom :=
  rNvCs9vWyNfiRYgx_4spqr30chain_from_version_negotiationAtom

abbrev chainFromAtom :=
  rNvCs9vWyNfiRYgx_4spqr10chain_fromAtom

abbrev chainAddEpochAtom :=
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain9add_epochAtom

abbrev chainSendKeyAtom :=
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain8send_keyAtom
#derive_code_word_tree chainSendKeyAtom

abbrev chainRecvKeyAtom :=
  rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain8recv_keyAtom
#derive_code_word_tree chainRecvKeyAtom

abbrev hkdfToSliceAtom :=
  rNvNtCs9vWyNfiRYgx_4spqr3kdf13hkdf_to_sliceAtom

abbrev sliceConcatAtom :=
  rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs9vWyNfiRYgx_4spqrAtom

abbrev chainNextInfoAtom := lanon_ee2a7c9dd87421076c4efda6f1cccc03_161Atom
abbrev chainStartInfoAtom := lanon_ee2a7c9dd87421076c4efda6f1cccc03_167Atom
abbrev chainAddEpochInfoAtom := lanon_ee2a7c9dd87421076c4efda6f1cccc03_175Atom
abbrev cst16Offf0Atom := cst16_offf0Atom
abbrev cst16Off100Atom := cst16_off100Atom
abbrev cst16Off110Atom := cst16_off110Atom
abbrev cst32Off0Atom := cst32_off0Atom

/-! ## 2. `SpqrChainPlacement` & `SpqrChainCodeCtx` -/

/-- Placement hypotheses for all `spqr::chain` and `chain_from*` functions, exported symbols,
veneers, and intra-`Spqr` `SHF_MERGE` `.rodata` aliases. Every field defaults by `decide` / `{}`. -/
structure SpqrChainPlacement (pl : LinkPlacement) : Prop where
  rawVec : SpqrRawVecPlacement pl := by exact {}
  sym_vec_deque_grow :
    pl.symAddr spqrVecDequeChainEpochGrowSym = pl.atomAddr vecDequeChainEpochGrowAtom.id := by decide
  sym_chain_into_pb :
    pl.symAddr spqrChainIntoPbSym = pl.atomAddr chainIntoPbAtom.id := by decide
  sym_chain_from_pb :
    pl.symAddr spqrChainFromPbSym = pl.atomAddr chainFromPbAtom.id := by decide
  sym_chain_from_vn :
    pl.symAddr spqrChainFromVnSym = pl.atomAddr chainFromVnAtom.id := by decide
  sym_chain_add_epoch :
    pl.symAddr spqrChainAddEpochSym = pl.atomAddr chainAddEpochAtom.id := by decide
  sym_chain_send_key :
    pl.symAddr spqrChainSendKeySym = pl.atomAddr chainSendKeyAtom.id := by decide
  alias_cst16_110_f0 :
    pl.atomAddr cst16Off110Atom.id = pl.atomAddr cst16Offf0Atom.id := by decide
  ven_drop_slice_ce_dealloc1 : pl.veneerAt dropSliceChainEpochAtom.id 0x38 = none := by decide
  ven_drop_slice_ce_dealloc2 : pl.veneerAt dropSliceChainEpochAtom.id 0x4c = none := by decide
  ven_drop_slice_ce_dealloc3 : pl.veneerAt dropSliceChainEpochAtom.id 0x60 = none := by decide
  ven_drop_slice_ce_dealloc4 : pl.veneerAt dropSliceChainEpochAtom.id 0x74 = none := by decide
  ven_drop_slice_epb_dealloc1 : pl.veneerAt dropSliceEpochPbAtom.id 0x40 = none := by decide
  ven_drop_slice_epb_dealloc2 : pl.veneerAt dropSliceEpochPbAtom.id 0x54 = none := by decide
  ven_drop_slice_epb_dealloc3 : pl.veneerAt dropSliceEpochPbAtom.id 0x70 = none := by decide
  ven_drop_slice_epb_dealloc4 : pl.veneerAt dropSliceEpochPbAtom.id 0x84 = none := by decide
  ven_drop_opt_cpb_slice : pl.veneerAt dropOptChainPbAtom.id 0x28 = none := by decide
  ven_drop_opt_cpb_dealloc1 : pl.veneerAt dropOptChainPbAtom.id 0x40 = none := by decide
  ven_drop_opt_cpb_dealloc2 : pl.veneerAt dropOptChainPbAtom.id 0x60 = none := by decide
  ven_drop_chain_slice1 : pl.veneerAt dropChainAtom.id 0x68 = none := by decide
  ven_drop_chain_slice2 : pl.veneerAt dropChainAtom.id 0x74 = none := by decide
  ven_drop_chain_dealloc1 : pl.veneerAt dropChainAtom.id 0x8c = none := by decide
  ven_drop_chain_dealloc2 : pl.veneerAt dropChainAtom.id 0xac = none := by decide
  ven_vd_grow_one : pl.veneerAt vecDequeChainEpochGrowAtom.id 0x14 = none := by decide
  ven_vd_memcpy : pl.veneerAt vecDequeChainEpochGrowAtom.id 0x64 = none := by decide
  ven_vd_memmove : pl.veneerAt vecDequeChainEpochGrowAtom.id 0x84 = none := by decide
  ven_nki_concat : pl.veneerAt nextKeyInternalAtom.id 0x78 = none := by decide
  ven_nki_hkdf : pl.veneerAt nextKeyInternalAtom.id 0xa0 = none := by decide
  ven_nki_dealloc : pl.veneerAt nextKeyInternalAtom.id 0xb4 = none := by decide
  ven_into_pb_shim : pl.veneerAt chainIntoPbAtom.id 0x78 = none := by decide
  ven_into_pb_alloc : pl.veneerAt chainIntoPbAtom.id 0x88 = none := by decide
  ven_into_pb_drop1 : pl.veneerAt chainIntoPbAtom.id 0x348 = none := by decide
  ven_into_pb_drop2 : pl.veneerAt chainIntoPbAtom.id 0x354 = none := by decide
  ven_into_pb_dealloc : pl.veneerAt chainIntoPbAtom.id 0x370 = none := by decide
  ven_from_pb_drop_epb1 : pl.veneerAt chainFromPbAtom.id 0x138 = none := by decide
  ven_from_pb_drop_epb2 : pl.veneerAt chainFromPbAtom.id 0x344 = none := by decide
  ven_from_pb_drop_ce1 : pl.veneerAt chainFromPbAtom.id 0x3ac = none := by decide
  ven_from_pb_drop_ce2 : pl.veneerAt chainFromPbAtom.id 0x3b8 = none := by decide
  ven_from_pb_drop_ce3 : pl.veneerAt chainFromPbAtom.id 0x448 = none := by decide
  ven_from_pb_drop_ce4 : pl.veneerAt chainFromPbAtom.id 0x454 = none := by decide
  ven_from_pb_dealloc_154 : pl.veneerAt chainFromPbAtom.id 0x154 = none := by decide
  ven_from_pb_dealloc_190 : pl.veneerAt chainFromPbAtom.id 0x190 = none := by decide
  ven_from_pb_dealloc_1b0 : pl.veneerAt chainFromPbAtom.id 0x1b0 = none := by decide
  ven_from_pb_dealloc_1dc : pl.veneerAt chainFromPbAtom.id 0x1dc = none := by decide
  ven_from_pb_dealloc_1fc : pl.veneerAt chainFromPbAtom.id 0x1fc = none := by decide
  ven_from_pb_dealloc_244 : pl.veneerAt chainFromPbAtom.id 0x244 = none := by decide
  ven_from_pb_dealloc_268 : pl.veneerAt chainFromPbAtom.id 0x268 = none := by decide
  ven_from_pb_dealloc_298 : pl.veneerAt chainFromPbAtom.id 0x298 = none := by decide
  ven_from_pb_dealloc_2b8 : pl.veneerAt chainFromPbAtom.id 0x2b8 = none := by decide
  ven_from_pb_dealloc_2d4 : pl.veneerAt chainFromPbAtom.id 0x2d4 = none := by decide
  ven_from_pb_dealloc_2f0 : pl.veneerAt chainFromPbAtom.id 0x2f0 = none := by decide
  ven_from_pb_dealloc_3d0 : pl.veneerAt chainFromPbAtom.id 0x3d0 = none := by decide
  ven_from_pb_dealloc_410 : pl.veneerAt chainFromPbAtom.id 0x410 = none := by decide
  ven_from_pb_dealloc_46c : pl.veneerAt chainFromPbAtom.id 0x46c = none := by decide
  ven_new_hkdf : pl.veneerAt chainNewAtom.id 0x68 = none := by decide
  ven_new_shim1 : pl.veneerAt chainNewAtom.id 0x78 = none := by decide
  ven_new_alloc1 : pl.veneerAt chainNewAtom.id 0x84 = none := by decide
  ven_new_shim2 : pl.veneerAt chainNewAtom.id 0x90 = none := by decide
  ven_new_alloc2 : pl.veneerAt chainNewAtom.id 0x9c = none := by decide
  ven_new_shim3 : pl.veneerAt chainNewAtom.id 0xc4 = none := by decide
  ven_new_alloc3 : pl.veneerAt chainNewAtom.id 0xd0 = none := by decide
  ven_new_shim4 : pl.veneerAt chainNewAtom.id 0xdc = none := by decide
  ven_new_alloc4 : pl.veneerAt chainNewAtom.id 0xe8 = none := by decide
  ven_new_grow : pl.veneerAt chainNewAtom.id 0x108 = none := by decide
  ven_new_shim5 : pl.veneerAt chainNewAtom.id 0x160 = none := by decide
  ven_new_alloc5 : pl.veneerAt chainNewAtom.id 0x16c = none := by decide
  ven_from_vn_new : pl.veneerAt chainFromVnAtom.id 0x44 = none := by decide
  ven_chain_from_pb : pl.veneerAt chainFromAtom.id 0x28 = none := by decide
  ven_chain_from_new : pl.veneerAt chainFromAtom.id 0x12c = none := by decide
  ven_add_hkdf : pl.veneerAt chainAddEpochAtom.id 0x78 = none := by decide
  ven_add_shim1 : pl.veneerAt chainAddEpochAtom.id 0x80 = none := by decide
  ven_add_alloc1 : pl.veneerAt chainAddEpochAtom.id 0x8c = none := by decide
  ven_add_dealloc1 : pl.veneerAt chainAddEpochAtom.id 0xb0 = none := by decide
  ven_add_shim2 : pl.veneerAt chainAddEpochAtom.id 0xc4 = none := by decide
  ven_add_alloc2 : pl.veneerAt chainAddEpochAtom.id 0xd0 = none := by decide
  ven_add_shim3 : pl.veneerAt chainAddEpochAtom.id 0xdc = none := by decide
  ven_add_alloc3 : pl.veneerAt chainAddEpochAtom.id 0xe8 = none := by decide
  ven_add_shim4 : pl.veneerAt chainAddEpochAtom.id 0x110 = none := by decide
  ven_add_alloc4 : pl.veneerAt chainAddEpochAtom.id 0x11c = none := by decide
  ven_add_shim5 : pl.veneerAt chainAddEpochAtom.id 0x128 = none := by decide
  ven_add_alloc5 : pl.veneerAt chainAddEpochAtom.id 0x134 = none := by decide
  ven_add_dealloc2 : pl.veneerAt chainAddEpochAtom.id 0x1d8 = none := by decide
  ven_add_grow : pl.veneerAt chainAddEpochAtom.id 0x204 = none := by decide
  ven_send_dealloc1 : pl.veneerAt chainSendKeyAtom.id 0xf4 = none := by decide
  ven_send_dealloc2 : pl.veneerAt chainSendKeyAtom.id 0x108 = none := by decide
  ven_send_dealloc3 : pl.veneerAt chainSendKeyAtom.id 0x11c = none := by decide
  ven_send_dealloc4 : pl.veneerAt chainSendKeyAtom.id 0x130 = none := by decide
  ven_send_nki : pl.veneerAt chainSendKeyAtom.id 0x1b0 = none := by decide
  ven_send_shim : pl.veneerAt chainSendKeyAtom.id 0x1c0 = none := by decide
  ven_send_alloc : pl.veneerAt chainSendKeyAtom.id 0x1cc = none := by decide
  ven_recv_nki1 : pl.veneerAt chainRecvKeyAtom.id 0x1d8 = none := by decide
  ven_recv_reserve1 : pl.veneerAt chainRecvKeyAtom.id 0x23c = none := by decide
  ven_recv_reserve2 : pl.veneerAt chainRecvKeyAtom.id 0x258 = none := by decide
  ven_recv_nki2 : pl.veneerAt chainRecvKeyAtom.id 0x2a0 = none := by decide
  ven_recv_shim1 : pl.veneerAt chainRecvKeyAtom.id 0x2a4 = none := by decide
  ven_recv_alloc1 : pl.veneerAt chainRecvKeyAtom.id 0x2b0 = none := by decide
  ven_recv_shim2 : pl.veneerAt chainRecvKeyAtom.id 0x328 = none := by decide
  ven_recv_alloc2 : pl.veneerAt chainRecvKeyAtom.id 0x334 = none := by decide

/-- Persistent code and direct `Spqr` `.rodata` context for the symmetric chain subsystem
(containing only atoms directly present in `libsignalCliBinStaticConfig`). -/
@[expose] def SpqrChainCodeCtx (pl : LinkPlacement) : SepProp :=
  SpqrRawVecCodeCtx pl ∗
  CodeAtomLoaded spqrDoReserveAtom pl ∗
  CodeAtomLoaded growOneChainEpochAtom pl ∗
  CodeAtomLoaded dropSliceChainEpochAtom pl ∗
  CodeAtomLoaded dropSliceEpochPbAtom pl ∗
  CodeAtomLoaded dropOptChainPbAtom pl ∗
  CodeAtomLoaded dropChainAtom pl ∗
  CodeAtomLoaded vecDequeChainEpochGrowAtom pl ∗
  CodeAtomLoaded nextKeyInternalAtom pl ∗
  CodeAtomLoaded chainIntoPbAtom pl ∗
  CodeAtomLoaded chainFromPbAtom pl ∗
  CodeAtomLoaded chainNewAtom pl ∗
  CodeAtomLoaded chainFromVnAtom pl ∗
  CodeAtomLoaded chainFromAtom pl ∗
  CodeAtomLoaded chainAddEpochAtom pl ∗
  CodeAtomLoaded chainSendKeyAtom pl ∗
  CodeAtomLoaded chainRecvKeyAtom pl ∗
  RODataAtomLoaded chainNextInfoAtom pl ∗
  RODataAtomLoaded chainStartInfoAtom pl ∗
  RODataAtomLoaded chainAddEpochInfoAtom pl ∗
  RODataAtomLoaded cst16Offf0Atom pl

instance instSepPersistentSpqrChainCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrChainCodeCtx pl) := by
  unfold SpqrChainCodeCtx
  infer_instance

/-! ## 3. `.rodata` Byte & Address-Bound Lemmas -/

/-- Extract persistent `ptsTo` bytes and 48-bit address bounds from a relocation-free
`RODataAtomLoaded`. -/
theorem roDataAtomLoaded_ptsTo_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
  refine sepConj_mono ?_ (roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen))
  unfold RODataAtomLoaded
  apply sepExists_elim
  intro slice
  apply pure_sepConj_elim_left
  intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  exact Entails.trans (by sep_cancel : ptsTo (pl.atomAddr atom.id) .discarded slice ⊢ emp)
    (by
      have hp := pure_sepConj_intro_left hb.2 (Entails.rfl (P := emp))
      simpa using hp)

theorem chainNextInfoAtom_bytes : chainNextInfoAtom.bytes = chainNextInfo := by decide
theorem chainStartInfoAtom_bytes : chainStartInfoAtom.bytes = chainStartInfo := by decide
theorem chainAddEpochInfoAtom_bytes : chainAddEpochInfoAtom.bytes = chainAddEpochInfo := by decide
theorem cst32Off0Atom_bytes : cst32Off0Atom.bytes = List.replicate 32 0#8 := by decide
theorem cst16Off100Atom_bytes :
    cst16Off100Atom.bytes = leBytes64 0#64 ++ leBytes64 32#64 := by decide
theorem cst16Offf0Atom_bytes :
    cst16Offf0Atom.bytes = leBytes64 32#64 ++ leBytes64 72#64 := by decide
theorem cst16Off100Atom_bytes128 :
    cst16Off100Atom.bytes = leBytes128 0x0000000000000020_0000000000000000#128 := by decide
theorem cst16Offf0Atom_bytes128 :
    cst16Offf0Atom.bytes = leBytes128 0x0000000000000048_0000000000000020#128 := by decide

/-! ## 4. Pure `spqrHkdfWith`, `toBEBytes`, & `REV32` Byte Lemmas -/

theorem length_toBEBytes (n : Nat) {w : Nat} (x : BitVec w) :
    (toBEBytes n x).length = n := by
  simp [toBEBytes]

private theorem length_flatMap_toBEBytes4 :
    ∀ ws : List (BitVec 32), (ws.flatMap (toBEBytes 4)).length = 4 * ws.length
  | [] => rfl
  | w :: ws => by
    simp only [List.flatMap_cons, List.length_append, length_toBEBytes,
      length_flatMap_toBEBytes4 ws, List.length_cons]
    omega

private theorem length_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (m : List (BitVec 8)) :
    (sha256With F m).length = 32 := by
  unfold sha256With
  rw [length_flatMap_toBEBytes4, List.Vector.toList_length]

private theorem length_hmacWith (F : ShaState → List (BitVec 8) → ShaState)
    (k m : List (BitVec 8)) :
    (hmacWith F k m).length = 32 := by
  unfold hmacWith
  exact length_sha256With F _

private theorem length_hkdfBlocks_flatten (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) :
    ∀ n : Nat, ((hkdfBlocks F prk info n).flatten).length = 32 * n
  | 0 => rfl
  | n + 1 => by
    have hh := length_hmacWith F prk
      (((hkdfBlocks F prk info n).getLastD []) ++ info ++ [BitVec.ofNat 8 (n + 1)])
    simp only [hkdfBlocks, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append, length_hkdfBlocks_flatten F prk info n]
    omega

theorem spqrHkdfWith_length (F : ShaState → List (BitVec 8) → ShaState)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) :
    (spqrHkdfWith F salt ikm info okmLen).length = okmLen := by
  unfold spqrHkdfWith hkdfExpand
  rw [List.length_take, length_hkdfBlocks_flatten]
  omega

/-- Scalar `REV w_d, w_n` followed by 32-bit little-endian store produces `toBEBytes 4`. -/
theorem leBytes32_rev32_64_eq_toBEBytes4 (v : BitVec 64) :
    leBytes32 ((rev32_64 v).truncate 32) = toBEBytes 4 (v.truncate 32) := by
  have hb : ∀ k : Nat, k < 4 →
      ((rev32_64 v).truncate 32).extractLsb' (8 * k) 8 =
        (v.truncate 32).extractLsb' (8 * (3 - k)) 8 := by
    intro k hk
    apply BitVec.eq_of_getElem_eq
    intro i hi
    dsimp only [BitVec.truncate, rev32_64]
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · simp [show i < 32 by omega, show 24 + i < 32 by omega, show i < 8 by omega]
    · simp [show 8 + i < 32 by omega, show 16 + i < 32 by omega,
        show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega, show i < 8 by omega]
    · simp [show 8 * 2 + i < 32 by omega, show 8 * (3 - 2) + i < 32 by omega,
        show ¬(8 * 2 + i < 8) by omega, show ¬(8 * 2 + i - 8 < 8) by omega,
        show 8 * 2 + i - 8 - 8 = i by omega, show i < 8 by omega]
    · simp [show 8 * 3 + i < 32 by omega,
        show ¬(8 * 3 + i < 8) by omega, show ¬(8 * 3 + i - 8 < 8) by omega,
        show ¬(8 * 3 + i - 8 - 8 < 8) by omega, show 8 * 3 + i - 8 - 8 - 8 = i by omega,
        show i < 8 by omega, show i < 32 by omega]
  dsimp only [leBytes32, toBEBytes]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero]
  refine congrArg₂ List.cons (hb 0 (by omega)) ?_
  refine congrArg₂ List.cons (hb 1 (by omega)) ?_
  refine congrArg₂ List.cons (hb 2 (by omega)) ?_
  exact congrArg₂ List.cons (hb 3 (by omega)) rfl

/-! ## 5. Allocation Cost Helpers & Parameterized Sibling Contracts -/

/-- Physical heap cost of allocating `req` bytes only when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocPhysCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocPhysCost req

/-- Slot heap cost of allocating `req` bytes only when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocSlotsCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocSlotsCost req

/-- Parameterized AAPCS64 contract for `spqr::kdf::hkdf_to_slice` (`hkdfToSliceAtom`):
`hkdf_to_slice(salt @ x0..x1, ikm @ x2..x3, info @ x4..x5, okm @ x6..x7)` writes
`spqrHkdfWith F salt ikm info okmLen` into `outPtr` when `okmLen ≤ 8160`. -/
@[expose] def hkdfToSliceCallSpec (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (dqSalt dqIkm dqInfo : Dfrac)
    (saltPtr ikmPtr infoPtr outPtr : BitVec 64)
    (salt ikm info : List (BitVec 8)) (okmLen hkdfStackNeed : Nat) : AbiSpec where
  stackNeed := hkdfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = saltPtr ∧ rb.x1 = BitVec.ofNat 64 salt.length ∧
      rb.x2 = ikmPtr ∧ rb.x3 = BitVec.ofNat 64 ikm.length ∧
      rb.x4 = infoPtr ∧ rb.x5 = BitVec.ofNat 64 info.length ∧
      rb.x6 = outPtr ∧ rb.x7 = BitVec.ofNat 64 okmLen ∧
      okmLen ≤ 8160 ∧
      salt.length < 2 ^ 60 ∧ ikm.length < 2 ^ 60 ∧ info.length < 2 ^ 60 ∧
      saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧
      ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧
      infoPtr.toNat + info.length ≤ 2 ^ 64 ∧
      outPtr.toNat + okmLen ≤ 2 ^ 64⌝ ∗
    shaInv ∗
    ptsTo saltPtr dqSalt salt ∗
    ptsTo ikmPtr dqIkm ikm ∗
    ptsTo infoPtr dqInfo info ∗
    ptsToUninit outPtr okmLen
  post := fun _ _ =>
    shaInv ∗
    ptsTo saltPtr dqSalt salt ∗
    ptsTo ikmPtr dqIkm ikm ∗
    ptsTo infoPtr dqInfo info ∗
    ptsTo outPtr .full (spqrHkdfWith F salt ikm info okmLen)

#derive_abi_frames hkdfToSliceCallSpec

/-- Parameterized AAPCS64 contract for `<[&[u8]]>::concat` (`sliceConcatAtom`) on a 2-element
slice `[bs0, bs1]`: `concat(outVecPtr @ x0, slicesPtr @ x1, 2 @ x2)` writes
`SpqrByteVecOwn block outVecPtr .full (bs0 ++ bs1)`. -/
@[expose] def sliceConcat2CallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
    (bs0 bs1 : List (BitVec 8)) (physAvail slotsAvail concatStackNeed : Nat) : AbiSpec where
  stackNeed := concatStackNeed
  pre := fun rb =>
    let tot := bs0.length + bs1.length
    let costP := optAllocPhysCost tot
    let costS := optAllocSlotsCost tot
    ⌜rb.x0 = outVecPtr ∧ rb.x1 = slicesPtr ∧ rb.x2 = 2#64 ∧
      outVecPtr ≠ 0#64 ∧ outVecPtr.toNat % 8 = 0 ∧ outVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      slicesPtr ≠ 0#64 ∧ slicesPtr.toNat % 8 = 0 ∧ slicesPtr.toNat + 32 ≤ 2 ^ 64 ∧
      tot ≤ MAX_MALLOC_REQ ∧
      p0.toNat + bs0.length ≤ 2 ^ 64 ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧
      costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit outVecPtr 24 ∗
    ptsToU64 slicesPtr .full p0 ∗
    ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
    ptsToU64 (slicesPtr + 16#64) .full p1 ∗
    ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 bs1.length) ∗
    ptsTo p0 dq0 bs0 ∗
    ptsTo p1 dq1 bs1 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let tot := bs0.length + bs1.length
    let costP := optAllocPhysCost tot
    let costS := optAllocSlotsCost tot
    SpqrByteVecOwn block outVecPtr .full (bs0 ++ bs1) ∗
    ptsToU64 slicesPtr .full p0 ∗
    ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
    ptsToU64 (slicesPtr + 16#64) .full p1 ∗
    ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 bs1.length) ∗
    ptsTo p0 dq0 bs0 ∗
    ptsTo p1 dq1 bs1 ∗
    heap (physAvail - costP) (slotsAvail - costS)

#derive_abi_frames sliceConcat2CallSpec

/-! ## 6. `EpochSecretOwn`, `SendKeyResultOwn`, & `VecDequeChainEpochWithCapOwn` -/

/-- `spqr::EpochSecret` (`0x20 = 32` B at `ptr`, align `8`:
`secret: Vec<u8>` at `+0x00`, `epoch: u64` at `+0x18`). -/
@[expose] def EpochSecretOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (es : EpochSecret) : SepProp :=
  ⌜ptr.toNat + 0x20 ≤ 2 ^ 64⌝ ∗
  SpqrByteVecOwn block ptr dq es.secret ∗
  ptsToU64 (ptr + 0x18#64) dq es.epoch

/-- `Result<(u32, Vec<u8>), spqr::Error>` (`0x28 = 40` B at `sretPtr`, align `8`). -/
@[expose] def SendKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except Error (BitVec 32 × List (BitVec 8))) : SepProp :=
  match res with
  | .ok (idx, bs) =>
    ∃ₛ pad : List (BitVec 8),
      ⌜sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
      ptsToU64 sretPtr dq 0#64 ∗
      ptsToU32 (sretPtr + 8#64) dq idx ∗
      ptsTo (sretPtr + 0x0c#64) dq pad ∗
      SpqrByteVecOwn block (sretPtr + 0x10#64) dq bs
  | .error err =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ tail.length = 8⌝ ∗
      ptsToU64 sretPtr dq 1#64 ∗
      SpqrErrorOwn (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x20#64) dq tail

/-- `VecDeque<ChainEpoch>` with explicit capacity `cap` exposed (refining `VecDequeChainEpochOwn`). -/
@[expose] def VecDequeChainEpochWithCapOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (links : List ChainEpoch) : SepProp :=
  ∃ₛ head : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
      links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
      (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 0x10#64) dq (BitVec.ofNat 64 head) ∗
    ptsToU64 (hdrPtr + 0x18#64) dq (BitVec.ofNat 64 links.length) ∗
    (if cap = 0 then emp
     else
       (if head + links.length ≤ cap then
          ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) dq links ∗
          (if dq = .full then
             ptsToUninit bufPtr (head * 112) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + links.length) * 112))
               ((cap - (head + links.length)) * 112) ∗
             block bufPtr (cap * 112)
           else emp)
        else
          let firstLen := cap - head
          let wrapLen := links.length - firstLen
          ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) dq
            (links.take firstLen) ∗
          ChainEpochSliceOwn block bufPtr dq (links.drop firstLen) ∗
          (if dq = .full then
             ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
             block bufPtr (cap * 112)
           else emp)))

theorem vecDequeChainEpochOwn_eq_exists_cap (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (links : List ChainEpoch) :
    VecDequeChainEpochOwn block hdrPtr dq links =
      (∃ₛ cap : Nat, VecDequeChainEpochWithCapOwn block hdrPtr dq cap links) := rfl

/-! ## 7. Pointer Offset & Slice Append Lemmas -/

theorem add_ofNat_bound {ptr : BitVec 64} {n1 n2 : Nat}
    (hbnd : ptr.toNat + (n1 + n2) ≤ 2 ^ 64) :
    (ptr + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
  by_cases hn2 : n2 = 0
  · subst hn2; have := (ptr + BitVec.ofNat 64 n1).isLt; omega
  · have hn1_lt : n1 < 2 ^ 64 := by omega
    have hsum_lt : ptr.toNat + n1 < 2 ^ 64 := by omega
    have hmod1 : (BitVec.ofNat 64 n1).toNat = n1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1_lt]
    have hadd : (ptr + BitVec.ofNat 64 n1).toNat = ptr.toNat + n1 := by
      rw [BitVec.toNat_add, hmod1, Nat.mod_eq_of_lt hsum_lt]
    omega

theorem addr_add_nat_add (ptr : BitVec 64) (a b : Nat) :
    ptr + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ptr + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem chainEpochSliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (xs ys : List ChainEpoch) (basePtr : BitVec 64),
      ChainEpochSliceOwn block basePtr dq (xs ++ ys) =
        (ChainEpochSliceOwn block basePtr dq xs ∗
          ChainEpochSliceOwn block (basePtr + BitVec.ofNat 64 (xs.length * 112)) dq ys)
  | [], ys, basePtr => by
    simp [ChainEpochSliceOwn]
  | x :: xs, ys, basePtr => by
    simp only [List.cons_append, ChainEpochSliceOwn, List.length_cons]
    rw [chainEpochSliceOwn_append block dq xs ys (basePtr + 0x70#64)]
    have haddr :
        basePtr + 0x70#64 + BitVec.ofNat 64 (xs.length * 112) =
          basePtr + BitVec.ofNat 64 ((xs.length + 1) * 112) := by
      rw [show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl,
        addr_add_nat_add, show 112 + xs.length * 112 = (xs.length + 1) * 112 by omega]
    rw [haddr, ← sepConj_assoc]

theorem chainEpochPBSliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (xs ys : List ChainEpochPB) (basePtr : BitVec 64),
      ChainEpochPBSliceOwn block basePtr dq (xs ++ ys) =
        (ChainEpochPBSliceOwn block basePtr dq xs ∗
          ChainEpochPBSliceOwn block (basePtr + BitVec.ofNat 64 (xs.length * 112)) dq ys)
  | [], ys, basePtr => by
    simp [ChainEpochPBSliceOwn]
  | x :: xs, ys, basePtr => by
    simp only [List.cons_append, ChainEpochPBSliceOwn, List.length_cons]
    rw [chainEpochPBSliceOwn_append block dq xs ys (basePtr + 0x70#64)]
    have haddr :
        basePtr + 0x70#64 + BitVec.ofNat 64 (xs.length * 112) =
          basePtr + BitVec.ofNat 64 ((xs.length + 1) * 112) := by
      rw [show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl,
        addr_add_nat_add, show 112 + xs.length * 112 = (xs.length + 1) * 112 by omega]
    rw [haddr, ← sepConj_assoc]

end LibsignalBinary.Proofs.Spqr.ChainDefs

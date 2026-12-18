/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Polynomial Shared Definitions & Pure Lemmas (`LibsignalBinary.Proofs.Spqr.PolyBase`)

Provides shared code/ROData atom aliases, external allocator/memory dependency bundle
`SpqrPolyExtDeps`, niche-encoded `Result` ownership predicates for `PolyEncoder` and `PolyDecoder`,
`SortedSet<Pt>` strict-sortedness invariants and midpoint binary-search equivalence, and
little-endian/big-endian (`REV16`) byte-slice lemmas for `LibsignalBinary.Proofs.Spqr.Poly*`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim
  bupd_mono bupd_frame_r bupd_frame_l ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  ptsTo_append ptsTo_nil
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.MuslRust (memsetUninitSpec memcpyUninitSpec memmoveInBufSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt SortedSetPt Poly Point EncoderState PolyEncoder ProtoPolynomialEncoder
  PolyDecoder ProtoPolynomialDecoder PolynomialError EncodingError
  u16ToBeBytes u16FromBeBytes
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface reclaim_vec_prefix_gen)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrFlatVecOwn SpqrByteVecOwn SpqrOptByteVecOwn
  SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length
  PolyOwn PointOwn PolySliceOwn PointSliceOwn
  PolyEncoderOwn ProtoPolyEncoderOwn
  SortedSetPtOwn SortedSetSliceOwn PolyDecoderOwn ProtoPolyDecoderOwn ChunkOwn
  spqrPolyEncoderNextChunkSym spqrPolyEncoderEncodeBytesSym
  spqrPolyDecoderDecodedMsgSym spqrPolyDecoderAddChunkSym
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrFinishGrowAtom)
open LibsignalBinary.Proofs.Spqr.RawVec (
  SpqrRawVecPlacement SpqrRawVecCodeCtx
  growOneGf16Sym growOnePtSym growOneGf16Atom growOnePtAtom
  rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
  grow_one_gf16_fresh_sym_ok grow_one_gf16_grow_sym_ok
  grow_one_pt_fresh_sym_ok grow_one_pt_grow_sym_ok
)
open LibsignalBinary.Generated.Spqr (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderEBGAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueAINtCs1dPkQXKE7Y9_10sorted_vec9SortedSetNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtEj10_EB1kAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtom
  rNvMsh_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_4Poly10compute_atAtom
  rNvMsh_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_4Poly28lagrange_interpolate_prepareAtom
  rNvMsh_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_4Poly29lagrange_interpolate_completeAtom
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7from_pbAtom
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7from_pbAtom
  rNvXsl_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoderNtB7_7Encoder12encode_bytesAtom
  rNvXsl_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoderNtB7_7Encoder10next_chunkAtom
  rNvXso_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoderNtB7_7Decoder9add_chunkAtom
  rNvXso_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoderNtB7_7Decoder15decoded_messageAtom
)

/-! ## 1. Code Atom Abbreviations -/

abbrev dropGluePoly16Atom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtom
abbrev dropGluePolyEncoderAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderEBGAtom
abbrev dropGlueSortedSet16Atom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueAINtCs1dPkQXKE7Y9_10sorted_vec9SortedSetNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtEj10_EB1kAtom
abbrev dropGlueProtoPolyEncoderAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtom

abbrev polyComputeAtAtom :=
  rNvMsh_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_4Poly10compute_atAtom
abbrev polyLagrangePrepAtom :=
  rNvMsh_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_4Poly28lagrange_interpolate_prepareAtom
#derive_code_word_tree polyLagrangePrepAtom
abbrev polyLagrangeCompAtom :=
  rNvMsh_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_4Poly29lagrange_interpolate_completeAtom
#derive_code_word_tree polyLagrangeCompAtom

abbrev polyEncoderIntoPbAtom :=
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom
abbrev polyEncoderFromPbAtom :=
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7from_pbAtom
abbrev polyDecoderIntoPbAtom :=
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom
abbrev polyDecoderFromPbAtom :=
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7from_pbAtom

abbrev polyEncoderEncodeBytesAtom :=
  rNvXsl_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoderNtB7_7Encoder12encode_bytesAtom
abbrev polyEncoderNextChunkAtom :=
  rNvXsl_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoderNtB7_7Encoder10next_chunkAtom
abbrev polyDecoderAddChunkAtom :=
  rNvXso_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoderNtB7_7Decoder9add_chunkAtom
#derive_code_word_tree polyDecoderAddChunkAtom
abbrev polyDecoderDecodedMsgAtom :=
  rNvXso_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoderNtB7_7Decoder15decoded_messageAtom

/-! ## 2. External Allocator & Memory Dependency Bundle (`SpqrPolyExtDeps`) -/

/-- External Rust allocator shim and libc memory contracts parameterized across `Poly*` proofs. -/
structure SpqrPolyExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (allocStackNeed deallocStackNeed reallocStackNeed : Nat) : Prop where
  shim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  alloc_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)
  dealloc_ok : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail deallocStackNeed)
  realloc_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail reallocStackNeed)
  memset_ok : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec
  memcpy_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  memmove_ok : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)

/-- Canonical `AllocIface` extracted from `SpqrPolyExtDeps` (`rfl`-aligned with `MallocngIface`). -/
@[expose] def SpqrPolyExtDeps.toAllocIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {allocSN deallocSN reallocSN : Nat}
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AllocIface onExit pl ctx :=
  AllocIface.ofMallocng m allocSN reallocSN deallocSN
    hdeps.alloc_ok hdeps.realloc_ok hdeps.dealloc_ok

theorem SpqrPolyExtDeps.grow_one_gf16_fresh_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {allocSN deallocSN reallocSN : Nat}
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hraw : SpqrRawVecPlacement pl) (hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 2 physAvail slotsAvail allocSN) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneGf16Atom pl :=
    Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl :=
    Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel)
  exact grow_one_gf16_fresh_sym_ok m selfPtr oldPtr physAvail slotsAvail allocSN
    hraw.sym_grow_gf16 hcode hcode_fg hraw.ven_grow_gf16_fg hraw.ven_fg_shim hraw.ven_fg_alloc
    hdeps.shim_ok (hdeps.alloc_ok physAvail slotsAvail)

theorem SpqrPolyExtDeps.grow_one_gf16_grow_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {allocSN deallocSN reallocSN : Nat}
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hraw : SpqrRawVecPlacement pl) (hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 2 oldCap bs physAvail slotsAvail
        reallocSN) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneGf16Atom pl :=
    Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl :=
    Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel)
  exact grow_one_gf16_grow_sym_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail reallocSN
    hraw.sym_grow_gf16 hcode hcode_fg hraw.ven_grow_gf16_fg hraw.ven_fg_realloc
    (fun oldReq => hdeps.realloc_ok oldPtr bs oldReq physAvail slotsAvail)

theorem SpqrPolyExtDeps.grow_one_pt_fresh_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {allocSN deallocSN reallocSN : Nat}
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hraw : SpqrRawVecPlacement pl) (hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 4 physAvail slotsAvail allocSN) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOnePtAtom pl :=
    Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl :=
    Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel)
  exact grow_one_pt_fresh_sym_ok m selfPtr oldPtr physAvail slotsAvail allocSN
    hraw.sym_grow_pt hcode hcode_fg hraw.ven_grow_pt_fg hraw.ven_fg_shim hraw.ven_fg_alloc
    hdeps.shim_ok (hdeps.alloc_ok physAvail slotsAvail)

theorem SpqrPolyExtDeps.grow_one_pt_grow_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {allocSN deallocSN reallocSN : Nat}
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hraw : SpqrRawVecPlacement pl) (hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 4 oldCap bs physAvail slotsAvail
        reallocSN) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOnePtAtom pl :=
    Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl :=
    Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel)
  exact grow_one_pt_grow_sym_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail reallocSN
    hraw.sym_grow_pt hcode hcode_fg hraw.ven_grow_pt_fg hraw.ven_fg_realloc
    (fun oldReq => hdeps.realloc_ok oldPtr bs oldReq physAvail slotsAvail)

/-! ## 3. `SortedSet<Pt>` Strict Sortedness & Niche `Result` Ownership Predicates -/

/-- Strict ascending `x`-order invariant maintained by Rust's `sorted_vec::SortedSet<Pt>`. -/
@[expose] def SortedSetPtWf (s : SortedSetPt) : Prop :=
  List.Pairwise (fun a b => a.x.value.toNat < b.x.value.toNat) s.vec

/-- Strict ascending `x`-order invariant across all 16 `SortedSet<Pt>` buckets of `PolyDecoder`. -/
@[expose] def PolyDecoderWf (dec : PolyDecoder) : Prop :=
  ∀ s ∈ dec.pts, SortedSetPtWf s

/-- Rust `u8` discriminant of `spqr::encoding::polynomial::PolynomialError`. -/
@[expose] def polyErrorByte : PolynomialError → BitVec 8
  | .messageLengthEven => 0#8
  | .messageLengthTooLong => 1#8
  | .serializationInvalid => 2#8

/-- Niche-encoded `Err(err)` layout of `Result<PolyEncoder, PolynomialError>` /
`Result<PolyEncoder, EncodingError>` (`0x190 = 400` B at `ptr`: `[ptr] = 2#64`,
`[ptr + 8] = polyErrorByte err`). -/
@[expose] def PolyEncoderErrOwn (ptr : BitVec 64) (err : PolynomialError) : SepProp :=
  ⌜ptr.toNat + 0x190 ≤ 2 ^ 64⌝ ∗
  ptsToU64 ptr .full 2#64 ∗
  ptsToU8 (ptr + 8#64) .full (polyErrorByte err) ∗
  ptsToUninit (ptr + 9#64) (0x190 - 9)

/-- Ownership of `Result<PolyEncoder, PolynomialError>` (`0x190` B at `ptr`). -/
@[expose] def PolyEncoderResOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (res : Except PolynomialError PolyEncoder) : SepProp :=
  match res with
  | .ok enc => PolyEncoderOwn block ptr .full enc
  | .error err => PolyEncoderErrOwn ptr err

/-- Ownership of `Result<PolyEncoder, EncodingError>` (`0x190` B at `ptr`) as returned by
`<PolyEncoder as Encoder>::encode_bytes`. -/
@[expose] def PolyEncoderEncodeResOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (res : Except EncodingError PolyEncoder) : SepProp :=
  match res with
  | .ok enc => PolyEncoderOwn block ptr .full enc
  | .error (.polynomialError err) => PolyEncoderErrOwn ptr err
  | .error _ => ⌜False⌝

/-- Niche-encoded `Err(err)` layout of `Result<PolyDecoder, PolynomialError>` (`0x190 = 400` B at
`ptr`: `[ptr] = vecNoneNicheWord`, `[ptr + 8] = polyErrorByte err`). -/
@[expose] def PolyDecoderErrOwn (ptr : BitVec 64) (err : PolynomialError) : SepProp :=
  ⌜ptr.toNat + 0x190 ≤ 2 ^ 64⌝ ∗
  ptsToU64 ptr .full vecNoneNicheWord ∗
  ptsToU8 (ptr + 8#64) .full (polyErrorByte err) ∗
  ptsToUninit (ptr + 9#64) (0x190 - 9)

/-- Ownership of `Result<PolyDecoder, PolynomialError>` (`0x190` B at `ptr`). -/
@[expose] def PolyDecoderResOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (res : Except PolynomialError PolyDecoder) : SepProp :=
  match res with
  | .ok dec => PolyDecoderOwn block ptr .full dec ∗ ⌜PolyDecoderWf dec⌝
  | .error err => PolyDecoderErrOwn ptr err

/-! ## 4. Pure Midpoint Binary Search & `SortedSetPt` Lemmas -/

/-- Exact pure model of Rust's `slice::binary_search_by` midpoint bisection loop:
`while size > 1 { half = size / 2; mid = base + half; size -= half; base = if v[mid].x > t then base else mid }`. -/
@[expose] def hwBisectLoop (vec : List Pt) (targetX : BitVec 16) (base size : Nat) : Nat :=
  if _h : 1 < size then
    let half := size / 2
    let mid := base + half
    let size' := size - half
    let midX := (vec.getD mid default).x.value
    let base' := if targetX.toNat < midX.toNat then base else mid
    hwBisectLoop vec targetX base' size'
  else
    base
termination_by size
decreasing_by omega

private theorem pt_cmp_lt_iff {a b : Pt} :
    Pt.cmp a b = .lt ↔ a.x.value.toNat < b.x.value.toNat := by
  unfold Pt.cmp; exact compare_lt_iff_lt

private theorem pt_cmp_eq_iff {a b : Pt} :
    Pt.cmp a b = .eq ↔ a.x.value = b.x.value := by
  unfold Pt.cmp
  rw [compare_eq_iff_eq]
  exact ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩

private theorem pt_cmp_gt_iff {a b : Pt} :
    Pt.cmp a b = .gt ↔ b.x.value.toNat < a.x.value.toNat := by
  unfold Pt.cmp; exact compare_gt_iff_gt

theorem pairwise_lt_getElem {vec : List Pt}
    (hwf : List.Pairwise (fun a b => a.x.value.toNat < b.x.value.toNat) vec)
    {i j : Nat} (hij : i < j) (hj : j < vec.length) :
    (vec[i]'(Nat.lt_trans hij hj)).x.value.toNat < (vec[j]'hj).x.value.toNat := by
  induction vec generalizing i j with
  | nil => simp at hj
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hwf
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < tl.length := by simp at hj; omega
        exact hwf.1 (tl[j']'hj') (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih hwf.2 (by omega) (by simp at hj; omega)

private theorem binarySearchAux_of_bounds (target : Pt) (idx : Nat) (xs : List Pt)
    (b : Nat) (hb : b < xs.length)
    (hlo : ∀ k (hk : k < b), (xs[k]'(Nat.lt_trans hk hb)).x.value.toNat < target.x.value.toNat)
    (hhi : ∀ k, b < k → (hk : k < xs.length) → target.x.value.toNat < (xs[k]'hk).x.value.toNat) :
    SortedSetPt.binarySearchAux target idx xs =
      if (xs[b]'hb).x.value = target.x.value then
        .ok (idx + b)
      else if (xs[b]'hb).x.value.toNat < target.x.value.toNat then
        .error (idx + b + 1)
      else
        .error (idx + b) := by
  induction xs generalizing idx b with
  | nil => simp at hb
  | cons pt rest ih =>
    unfold SortedSetPt.binarySearchAux
    cases b with
    | zero =>
      by_cases hlt : pt.x.value.toNat < target.x.value.toNat
      · have hne : pt.x.value ≠ target.x.value := by intro heq; rw [heq] at hlt; omega
        rw [pt_cmp_lt_iff.mpr hlt]
        simp only [List.getElem_cons_zero, hne, ↓reduceIte, hlt, Nat.add_zero]
        cases rest with
        | nil => rfl
        | cons pt1 rest1 =>
          unfold SortedSetPt.binarySearchAux
          have h1 : target.x.value.toNat < pt1.x.value.toNat := hhi 1 (by omega) (by simp)
          rw [pt_cmp_gt_iff.mpr h1]
      · by_cases heq : pt.x.value = target.x.value
        · rw [pt_cmp_eq_iff.mpr heq]
          simp [List.getElem_cons_zero, heq]
        · have hne_nat : pt.x.value.toNat ≠ target.x.value.toNat :=
            fun hn => heq (BitVec.eq_of_toNat_eq hn)
          have hgt : target.x.value.toNat < pt.x.value.toNat := by omega
          rw [pt_cmp_gt_iff.mpr hgt]
          simp [List.getElem_cons_zero, heq, hlt]
    | succ b' =>
      have hb' : b' < rest.length := by simp at hb; omega
      have h0 : pt.x.value.toNat < target.x.value.toNat := hlo 0 (by omega)
      rw [pt_cmp_lt_iff.mpr h0]
      have hrec := ih (idx + 1) b' hb'
        (fun k hk => hlo (k + 1) (by omega))
        (fun k hk1 hk2 => hhi (k + 1) (by omega) (by simp; omega))
      rw [hrec]
      simp only [List.getElem_cons_succ, show idx + 1 + b' = idx + (b' + 1) by omega]

private theorem hwBisectLoop_inv {vec : List Pt}
    (hwf : List.Pairwise (fun a b => a.x.value.toNat < b.x.value.toNat) vec)
    (targetX : BitVec 16) (base size : Nat)
    (hsz : 1 ≤ size) (hbnd : base + size ≤ vec.length)
    (hlo : base = 0 ∨ (vec.getD base default).x.value.toNat ≤ targetX.toNat)
    (hhi : ∀ k, base + size ≤ k → (hk : k < vec.length) →
      targetX.toNat < (vec[k]'hk).x.value.toNat) :
    let b := hwBisectLoop vec targetX base size
    b < vec.length ∧
      (b = 0 ∨ (vec.getD b default).x.value.toNat ≤ targetX.toNat) ∧
      (∀ k, b + 1 ≤ k → (hk : k < vec.length) → targetX.toNat < (vec[k]'hk).x.value.toNat) := by
  induction size using Nat.strongRecOn generalizing base with
  | ind size ih =>
    unfold hwBisectLoop
    by_cases h1 : 1 < size
    · simp only [h1, ↓reduceDIte]
      set half := size / 2
      set mid := base + half
      set size' := size - half
      have hhalf_pos : 1 ≤ half := by omega
      have hsz'_pos : 1 ≤ size' := by omega
      have hsz'_lt : size' < size := by omega
      have hmid_lt : mid < vec.length := by omega
      have hgetD : vec.getD mid default = vec[mid]'hmid_lt := by
        simp [List.getD, List.getElem?_eq_getElem hmid_lt]
      by_cases hgt : targetX.toNat < (vec.getD mid default).x.value.toNat
      · simp only [hgt, ↓reduceIte]
        apply ih size' hsz'_lt base hsz'_pos (by omega) hlo
        intro k hk hklt
        have hgt' : targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat := by rwa [← hgetD]
        have hmid_le_k : mid ≤ k := by omega
        rcases Nat.eq_or_lt_of_le hmid_le_k with rfl | hmk
        · exact hgt'
        · exact Nat.lt_trans hgt' (pairwise_lt_getElem hwf hmk hklt)
      · simp only [hgt, ↓reduceIte]
        apply ih size' hsz'_lt mid hsz'_pos (by omega) (Or.inr (by omega))
        intro k hk hklt
        exact hhi k (by omega) hklt
    · simp only [h1, ↓reduceDIte]
      have hsz1 : size = 1 := by omega
      subst hsz1
      exact ⟨by omega, hlo, hhi⟩

/-- Hardware midpoint bisection agrees identically with `SortedSetPt.binarySearch` on any
strictly sorted `SortedSetPt`. -/
theorem hwBinarySearch_eq_spec {s : SortedSetPt} (hwf : SortedSetPtWf s)
    (hne : 1 ≤ s.vec.length) (target : Pt) :
    let b := hwBisectLoop s.vec target.x.value 0 s.vec.length
    ∃ hb : b < s.vec.length,
      s.binarySearch target =
        if (s.vec[b]'hb).x.value = target.x.value then
          .ok b
        else if (s.vec[b]'hb).x.value.toNat < target.x.value.toNat then
          .error (b + 1)
        else
          .error b := by
  obtain ⟨hb, hlo, hhi⟩ := hwBisectLoop_inv hwf target.x.value 0 s.vec.length hne
    (by omega) (Or.inl rfl) (fun k hk hklt => by omega)
  refine ⟨hb, ?_⟩
  have hgetD_b : s.vec.getD (hwBisectLoop s.vec target.x.value 0 s.vec.length) default =
      s.vec[hwBisectLoop s.vec target.x.value 0 s.vec.length]'hb := by
    simp [List.getD, List.getElem?_eq_getElem hb]
  have hlo' : ∀ k (hk : k < hwBisectLoop s.vec target.x.value 0 s.vec.length),
      (s.vec[k]'(Nat.lt_trans hk hb)).x.value.toNat < target.x.value.toNat := by
    intro k hk
    rcases hlo with h0 | hle
    · omega
    · rw [hgetD_b] at hle
      exact Nat.lt_of_lt_of_le (pairwise_lt_getElem hwf hk hb) hle
  have haux := binarySearchAux_of_bounds target 0 s.vec
    (hwBisectLoop s.vec target.x.value 0 s.vec.length) hb hlo' (fun k hk1 hk2 => hhi k hk1 hk2)
  simpa [SortedSetPt.binarySearch] using haux

private theorem binarySearchAux_ok_bounds {target : Pt} {idx : Nat} {xs : List Pt} {res : Nat}
    (h : SortedSetPt.binarySearchAux target idx xs = .ok res) :
    ∃ k : Nat, ∃ hk : k < xs.length, res = idx + k ∧ (xs[k]'hk).x.value = target.x.value := by
  induction xs generalizing idx with
  | nil => simp [SortedSetPt.binarySearchAux] at h
  | cons pt rest ih =>
    unfold SortedSetPt.binarySearchAux at h
    cases hcmp : Pt.cmp pt target with
    | lt =>
      rw [hcmp] at h
      obtain ⟨k, hk, rfl, heq⟩ := ih h
      exact ⟨k + 1, Nat.succ_lt_succ hk, by omega, heq⟩
    | eq =>
      rw [hcmp] at h
      cases h
      exact ⟨0, Nat.zero_lt_succ _, by omega, pt_cmp_eq_iff.mp hcmp⟩
    | gt =>
      rw [hcmp] at h; cases h

private theorem binarySearchAux_err_bounds {target : Pt} {idx : Nat} {xs : List Pt} {ins : Nat}
    (hwf : List.Pairwise (fun a b => a.x.value.toNat < b.x.value.toNat) xs)
    (h : SortedSetPt.binarySearchAux target idx xs = .error ins) :
    ∃ k : Nat, k ≤ xs.length ∧ ins = idx + k ∧
      (∀ p ∈ xs.take k, p.x.value.toNat < target.x.value.toNat) ∧
      (∀ p ∈ xs.drop k, target.x.value.toNat < p.x.value.toNat) := by
  induction xs generalizing idx with
  | nil =>
    simp only [SortedSetPt.binarySearchAux, Except.error.injEq] at h
    exact ⟨0, Nat.le_refl _, h.symm, by simp, by simp⟩
  | cons pt rest ih =>
    rw [List.pairwise_cons] at hwf
    unfold SortedSetPt.binarySearchAux at h
    cases hcmp : Pt.cmp pt target with
    | lt =>
      rw [hcmp] at h
      have hlt := pt_cmp_lt_iff.mp hcmp
      obtain ⟨k, hk, rfl, htake, hdrop⟩ := ih hwf.2 h
      refine ⟨k + 1, Nat.succ_le_succ hk, by omega, ?_, hdrop⟩
      intro p hp
      simp only [List.take_succ_cons, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hlt
      · exact htake p hp'
    | eq =>
      rw [hcmp] at h; cases h
    | gt =>
      rw [hcmp] at h
      simp only [Except.error.injEq] at h
      have hgt := pt_cmp_gt_iff.mp hcmp
      refine ⟨0, Nat.zero_le _, by omega, by simp, ?_⟩
      intro p hp
      simp only [List.drop_zero, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hgt
      · exact Nat.lt_trans hgt (hwf.1 p hp')

private theorem pairwise_set_same_x {xs : List Pt}
    (hwf : List.Pairwise (fun a b => a.x.value.toNat < b.x.value.toNat) xs)
    {k : Nat} (hk : k < xs.length) {pt : Pt} (hx : (xs[k]'hk).x.value = pt.x.value) :
    List.Pairwise (fun a b => a.x.value.toNat < b.x.value.toNat) (xs.set k pt) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hwf
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hx
      simp only [List.set_cons_zero, List.pairwise_cons, ← hx]
      exact hwf
    | succ k' =>
      have hk' : k' < tl.length := by simp at hk; omega
      simp only [List.set_cons_succ, List.pairwise_cons]
      refine ⟨?_, ih hwf.2 hk' hx⟩
      intro b hb
      rcases List.mem_or_eq_of_mem_set hb with hmem | rfl
      · exact hwf.1 b hmem
      · have hmem' : tl[k']'hk' ∈ tl := List.getElem_mem hk'
        have hlt := hwf.1 _ hmem'
        simp only [List.getElem_cons_succ] at hx
        simpa [hx] using hlt

private theorem pairwise_insert_sorted {xs : List Pt}
    (hwf : List.Pairwise (fun a b => a.x.value.toNat < b.x.value.toNat) xs)
    {k : Nat} {pt : Pt}
    (htake : ∀ p ∈ xs.take k, p.x.value.toNat < pt.x.value.toNat)
    (hdrop : ∀ p ∈ xs.drop k, pt.x.value.toNat < p.x.value.toNat) :
    List.Pairwise (fun a b => a.x.value.toNat < b.x.value.toNat)
      (xs.take k ++ pt :: xs.drop k) := by
  have hsplit : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  rw [hsplit, List.pairwise_append] at hwf
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨hwf.1, ⟨hdrop, hwf.2.1⟩, ?_⟩
  intro a ha b hb
  simp only [List.mem_cons] at hb
  rcases hb with rfl | hb'
  · exact htake a ha
  · exact Nat.lt_trans (htake a ha) (hdrop b hb')

theorem SortedSetPtWf.replace {s : SortedSetPt} (hwf : SortedSetPtWf s) (pt : Pt) :
    SortedSetPtWf (s.replace pt).1 := by
  unfold SortedSetPt.replace SortedSetPtWf
  cases hbs : s.binarySearch pt with
  | ok idx =>
    dsimp only
    obtain ⟨k, hk, hidx, hx⟩ := binarySearchAux_ok_bounds hbs
    rw [Nat.zero_add] at hidx; subst hidx
    exact pairwise_set_same_x hwf hk hx
  | error ins =>
    dsimp only
    obtain ⟨k, _, hins, htake, hdrop⟩ := binarySearchAux_err_bounds hwf hbs
    rw [Nat.zero_add] at hins; subst hins
    exact pairwise_insert_sorted hwf htake hdrop

/-- `SortedSetPt.push` preserves strict ascending `x`-order (`SortedSetPtWf`). -/
theorem SortedSetPtWf.push {s : SortedSetPt} (hwf : SortedSetPtWf s) (pt : Pt) :
    SortedSetPtWf (s.push pt).1 := by
  unfold SortedSetPt.push
  cases hlast : s.vec.getLast? with
  | none =>
    simp [SortedSetPtWf]
  | some last =>
    dsimp only
    have hne : s.vec ≠ [] := fun hnil => by simp [hnil] at hlast
    have hlast_eq : s.vec.getLast hne = last := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact Option.some.inj hlast
    have hinit : s.vec = s.vec.dropLast ++ [last] := by
      rw [← hlast_eq]; exact (List.dropLast_append_getLast hne).symm
    cases hcmp : Pt.cmp pt last with
    | gt =>
      dsimp only
      unfold SortedSetPtWf
      have hwf' : List.Pairwise (fun a b => a.x.value.toNat < b.x.value.toNat) s.vec := hwf
      rw [hinit, List.pairwise_append] at hwf'
      rw [List.pairwise_append]
      refine ⟨hwf, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb; subst b
      have hgt := pt_cmp_gt_iff.mp hcmp
      rw [hinit] at ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha' | rfl
      · exact Nat.lt_trans (hwf'.2.2 a ha' last (List.mem_singleton_self _)) hgt
      · exact hgt
    | eq =>
      dsimp only
      unfold SortedSetPtWf
      have hx := pt_cmp_eq_iff.mp hcmp
      have hwf' : List.Pairwise (fun a b => a.x.value.toNat < b.x.value.toNat) s.vec := hwf
      rw [hinit, List.pairwise_append] at hwf'
      rw [List.pairwise_append]
      refine ⟨hwf'.1, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb; subst b
      have hlt := hwf'.2.2 a ha last (List.mem_singleton_self _)
      simpa [hx] using hlt
    | lt =>
      dsimp only
      exact SortedSetPtWf.replace hwf pt

/-! ## 5. `REV16` Big-Endian / Little-Endian & Byte-List Lemmas -/

/-- `REV16` on a 16-bit LE-loaded halfword `[b0, b1]` produces `u16FromBeBytes b0 b1`. -/
theorem rev16_le16_eq_u16FromBeBytes (b0 b1 : BitVec 8) (hi : BitVec 48) :
    (Arm64.rev16_64 (hi ++ b1 ++ b0)).truncate 16 = u16FromBeBytes b0 b1 := by
  have hb0 : ((hi ++ b1 ++ b0).extractLsb' 0 8) = b0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
    simp only [hi8, decide_true, Bool.true_and, ↓reduceIte]
  have hb1 : ((hi ++ b1 ++ b0).extractLsb' 8 8) = b1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hnot : ¬ (8 + i < 8) := by omega
    simp only [hi8, hnot, ↓reduceIte, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp only [hi8, show 8 + i - 8 = i by omega, ↓reduceIte]
  unfold Arm64.rev16_64 u16FromBeBytes
  rw [hb0, hb1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi16
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi16, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append]
  by_cases hi8 : i < 8
  · simp only [hi8, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
  · simp only [hi8, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_of_ge b1 i (by omega), Bool.or_false, show i - 8 < 16 by omega, decide_true]
    rw [BitVec.getLsbD_append]
    simp only [show i - 8 < 8 by omega, ↓reduceIte]

/-- Storing `REV16(w)` as a 16-bit LE halfword emits `u16ToBeBytes (w.truncate 16)`. -/
theorem leBytes16_rev16_eq_u16ToBeBytes (v : BitVec 64) :
    leBytes16 ((Arm64.rev16_64 v).truncate 16) = u16ToBeBytes (v.truncate 16) := by
  unfold leBytes16 u16ToBeBytes Arm64.rev16_64
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add]
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hi8, show i < 16 by omega, show 8 + i < 16 by omega, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp only [hi8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb']
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      hi8, show 8 + i < 16 by omega, show i < 16 by omega, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    have hnot : ¬ (8 + i < 8) := by omega
    simp only [hnot, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    simp only [hi8, show 8 + i - 8 = i by omega, ↓reduceIte,
      BitVec.getLsbD_extractLsb', Nat.zero_add, decide_true, Bool.true_and]

@[simp] theorem gf16ListLeBytes_nil : gf16ListLeBytes [] = [] := rfl

@[simp] theorem gf16ListLeBytes_cons (g : GF16) (gs : List GF16) :
    gf16ListLeBytes (g :: gs) = leBytes16 g.value ++ gf16ListLeBytes gs := rfl

theorem gf16ListLeBytes_append (xs ys : List GF16) :
    gf16ListLeBytes (xs ++ ys) = gf16ListLeBytes xs ++ gf16ListLeBytes ys := by
  unfold gf16ListLeBytes
  exact List.flatMap_append

theorem gf16ListLeBytes_replicate_zero :
    ∀ n : Nat, gf16ListLeBytes (List.replicate n GF16.ZERO) = List.replicate (2 * n) 0#8
  | 0 => rfl
  | n + 1 => by
    have hz : leBytes16 GF16.ZERO.value = [0#8, 0#8] := by decide
    simp only [List.replicate_succ, gf16ListLeBytes_cons, hz, gf16ListLeBytes_replicate_zero n,
      Nat.mul_succ]
    rfl

@[simp] theorem ptListLeBytes_nil : ptListLeBytes [] = [] := rfl

@[simp] theorem ptListLeBytes_cons (p : Pt) (ps : List Pt) :
    ptListLeBytes (p :: ps) = leBytes16 p.x.value ++ leBytes16 p.y.value ++ ptListLeBytes ps := rfl

theorem ptListLeBytes_append (xs ys : List Pt) :
    ptListLeBytes (xs ++ ys) = ptListLeBytes xs ++ ptListLeBytes ys := by
  unfold ptListLeBytes
  exact List.flatMap_append

/-! ## 6. Reclaiming `SpqrFlatVecOwn` & `SpqrByteVecOwn` Heap Buffers -/

/-- Block-polymorphic version of `reclaim_flatVec_buf`. -/
theorem reclaim_flatVec_buf_gen (block : BitVec 64 → Nat → SepProp)
    {bufPtr : BitVec 64} {elemBytes : List (BitVec 8)}
    {cap len elemSize : Nat} (helem : elemBytes.length = len * elemSize)
    (hle : len ≤ cap) (hbnd : cap * elemSize < 2 ^ 63) :
    (ptsTo bufPtr .full elemBytes ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (len * elemSize)) ((cap - len) * elemSize) ∗
        block bufPtr (cap * elemSize))) ⊢
      |==> (ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize)) := by
  have hrec := reclaim_vec_prefix_gen block (ptr := bufPtr) (bs := elemBytes) (req := cap * elemSize)
    (by rw [helem]; exact Nat.mul_le_mul_right elemSize hle) (by omega)
  rw [helem, ← Nat.sub_mul] at hrec
  simpa [sepConj_assoc] using hrec

/-- Block-polymorphic version of `reclaim_byteVec_buf`. -/
theorem reclaim_byteVec_buf_gen (block : BitVec 64 → Nat → SepProp)
    {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    {cap : Nat} (hle : bs.length ≤ cap) (hbnd : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block bufPtr cap)) ⊢
      |==> (ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  simpa [sepConj_assoc] using
    reclaim_vec_prefix_gen block (ptr := bufPtr) (bs := bs) (req := cap) hle (by omega)

/-- Reclaim a positive-capacity `SpqrFlatVecOwn` buffer (`dq = .full`) into `ptsToUninit` + `block`
ready for `freeBlockBudgetSpec`. -/
theorem reclaim_flatVec_buf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bufPtr : BitVec 64} {elemBytes : List (BitVec 8)}
    {cap len elemSize : Nat} (helem : elemBytes.length = len * elemSize)
    (hle : len ≤ cap) (hbnd : cap * elemSize < 2 ^ 63) :
    (ptsTo bufPtr .full elemBytes ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (len * elemSize)) ((cap - len) * elemSize) ∗
        m.Block bufPtr (cap * elemSize))) ⊢
      |==> (ptsToUninit bufPtr (cap * elemSize) ∗ m.Block bufPtr (cap * elemSize)) :=
  reclaim_flatVec_buf_gen m.Block helem hle hbnd

/-- Reclaim a positive-capacity `SpqrByteVecOwn` buffer (`dq = .full`) into `ptsToUninit` + `block`. -/
theorem reclaim_byteVec_buf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    {cap : Nat} (hle : bs.length ≤ cap) (hbnd : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        m.Block bufPtr cap)) ⊢
      |==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) :=
  reclaim_byteVec_buf_gen m.Block hle hbnd

end LibsignalBinary.Proofs.Spqr.PolyBase
